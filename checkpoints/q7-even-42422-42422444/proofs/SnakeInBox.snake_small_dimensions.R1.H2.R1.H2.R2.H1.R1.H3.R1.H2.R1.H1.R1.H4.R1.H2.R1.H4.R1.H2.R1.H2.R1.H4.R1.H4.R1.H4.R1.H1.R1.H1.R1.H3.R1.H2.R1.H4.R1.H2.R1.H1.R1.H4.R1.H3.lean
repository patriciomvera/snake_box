import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s26477 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828889097732140) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 112158642618444) (lf 15100813469) (lf 15100813469)) (node (lf 13758980293) (lf 5903633718300100444168) (lf 13758980293) (lf 13758980293)) (lf 3244351)) (node (node (lf 614411) (lf 8265096207105371308084) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1130493675550572552) (lf 26941055131661) (lf 26941055131661)) (node (lf 1126020867820241098) (lf 7010429357724455305228) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3539327)) (node (node (lf 10403094675) (lf 100064014827574) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1130507970141470742) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69826438291535) (lf 891813891221798932) (lf 69826438291535) (lf 69826438291535)) (lf 117654589980683)) (node (node (lf 8043492070650799079562) (lf 918839885556187200) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115624272032) (lf 1130507971483648042) (lf 106115624272032) (lf 106115624272032)) (node (lf 3326217) (lf 891800691847594016) (lf 3326217) (lf 3326217)) (lf 864776897073512476))) (node (node (node (lf 1335429) (lf 1008900881645305900) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 116556689129556) (lf 1351717) (lf 1351717)) (node (lf 1695943) (lf 720650710391455752) (lf 1695943) (lf 1695943)) (lf 3490121)) (node (node (lf 112711552966797) (lf 98963160858676) (lf 112711552966797) (lf 112711552966797)) (node (lf 103365704188044) (lf 1103463281961631756) (lf 103365704188044) (lf 103365704188044)) (node (lf 8523620443) (lf 6051252709085342334988) (lf 8523620443) (lf 8523620443)) (lf 954857688062918700)) (node (node (lf 117110136283283) (lf 7114129466) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526455) (lf 1103490770692259866) (lf 12953526455) (lf 12953526455)) (node (lf 2056419) (lf 7231844335302459260950) (lf 2056419) (lf 2056419)) (lf 7114375175)) (node (node (lf 86322065875085) (lf 105561572802624) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 134703329247300) (lf 55530505183301) (lf 55530505183301)) (node (lf 3211543) (lf 882806693175001126) (lf 3211543) (lf 3211543)) (lf 954848890963263516))) (node (node (node (lf 2483134469) (lf 819754095341912116) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1008926171352268890) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698602707) (lf 7453232278088559411208) (lf 14698602707) (lf 14698602707)) (lf 3277151)) (node (node (lf 1302673) (lf 864791188845625398) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 1130507969470382092) (lf 35737416622125) (lf 35737416622125)) (node (lf 6913040483) (lf 7305793435686459179020) (lf 6913040483) (lf 6913040483)) (lf 98962757812231)) (node (node (lf 14429708439) (lf 117654858416186) (lf 14429708439) (lf 14429708439)) (node (lf 12685058205) (lf 1130514567882424352) (lf 12685058205) (lf 12685058205)) (node (lf 16577650871) (lf 909828289865531414) (lf 16577650871) (lf 16577650871)) (lf 7084360458003596869660)) (node (node (lf 2214846487) (lf 117655797940296) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 138001863524420) (lf 56630151028807) (lf 56630151028807)) (node (lf 3178785) (lf 909835988728627270) (lf 3178785) (lf 3178785)) (lf 85770363502620))) (node (node (node (lf 188423) (lf 864790091615698996) (lf 188423) (lf 188423)) (node (lf 101166211170440) (lf 8456552548) (lf 101166211170440) (lf 101166211170440)) (node (lf 5839151127) (lf 7231979435594699227144) (lf 5839151127) (lf 5839151127)) (lf 3473779)) (node (node (lf 3288473613) (lf 954863185017077814) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1130507970007253012) (lf 12148170899) (lf 12148170899)) (node (lf 7181459531) (lf 720657311621971988) (lf 7181459531) (lf 7181459531)) (lf 105560230330375)) (node (node (lf 1515669) (lf 7114375226) (lf 1515669) (lf 1515669)) (node (lf 105565935550638) (lf 137999716040740) (lf 105565935550638) (lf 105565935550638)) (node (lf 3195139) (lf 909828290133966874) (lf 3195139) (lf 3195139)) (lf 819740901202378780)) (node (node (lf 1318945) (lf 954875279644983372) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 7231754255613330292744) (lf 58829979639883) (lf 58829979639883)) (lf 3211569) (lf 94564711350316)))) (node (node (node (node (lf 286727) (lf 954857687458938924) (lf 286727) (lf 286727)) (node (lf 8265006124671624773776) (lf 981901273710936148) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14832738501) (lf 675614714117668872) (lf 14832738501) (lf 14832738501)) (lf 3408193)) (node (node (lf 1663115) (lf 963869283015376948) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 134699301601288) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101305051) (lf 666609718046916620) (lf 15101305051) (lf 15101305051)) (lf 123154362793995)) (node (node (lf 12013756563) (lf 963875879145439290) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1130512368188047382) (lf 101717107859607) (lf 101717107859607)) (node (lf 974899) (lf 882786898207604756) (lf 974899) (lf 974899)) (lf 119856096428122)) (node (node (lf 1286173) (lf 954868682575216704) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 138000118693930) (lf 5033730115) (lf 5033730115)) (node (lf 3260685) (lf 101165808074784) (lf 3260685) (lf 3260685)) (lf 918820090991411228))) (node (node (node (lf 1597575) (lf 94566053871660) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 981902374564741206) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1843405) (lf 7305631303900850290696) (lf 1843405) (lf 1843405)) (lf 3260747)) (node (node (lf 7527046286980976582794) (lf 98964503085108) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 1130488178260787212) (lf 4228259887) (lf 4228259887)) (node (lf 8523620383) (lf 7231844329804901122060) (lf 8523620383) (lf 8523620383)) (lf 981879282806915079)) (node (node (lf 14295408773) (lf 981896874993221690) (lf 14295408773) (lf 14295408773)) (node (lf 1515701) (lf 1103472079396962336) (lf 1515701) (lf 1515701)) (node (lf 1728691) (lf 7231862349700968775702) (lf 1728691) (lf 1728691)) (lf 8456585223)) (node (node (lf 103914654638221) (lf 105561572966464) (lf 103914654638221) (lf 103914654638221)) (node (lf 97926090784102505085681668) (lf 134703731900490) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 3326231) (lf 7453376409769309945894) (lf 3326231) (lf 3326231)) (lf 8265123215508996046876))) (node (node (node (lf 4630814725) (lf 98960878813236) (lf 4630814725) (lf 4630814725)) (node (lf 12282355879) (lf 119853881802842) (lf 12282355879) (lf 12282355879)) (node (lf 14698569875) (lf 7453250292487068925960) (lf 14698569875) (lf 14698569875)) (lf 3514795)) (node (node (lf 1433739) (lf 864791191127326774) (lf 1433739) (lf 1433739)) (node (lf 1369121227842879504) (lf 137998105427980) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15235301538) (lf 7231799298206673846292) (lf 15235301538) (lf 15235301538)) (lf 98964502642695)) (node (node (lf 10134659209) (lf 119853613269050) (lf 10134659209) (lf 10134659209)) (node (lf 35738356244535) (lf 1103475378200330276) (lf 35738356244535) (lf 35738356244535)) (node (lf 3080313) (lf 882787997719232534) (lf 3080313) (lf 3080313)) (lf 8264952078723155656732)) (node (node (lf 4228112411) (lf 119855223881800) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 138001997742150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3309861) (lf 85770363666460))) (node (node (node (lf 1237127) (lf 981883680853655604) (lf 1237127) (lf 1237127)) (node (lf 58827831894059) (lf 8456585318) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430036119) (lf 7305793433487435923464) (lf 14430036119) (lf 14430036119)) (lf 3408249)) (node (node (lf 9731940489) (lf 8265123229802647207990) (lf 9731940489) (lf 9731940489)) (node (lf 169328347856932) (lf 134700107415572) (lf 169328347856932) (lf 169328347856932)) (node (lf 61030076604459) (lf 7231871355800711905300) (lf 61030076604459) (lf 61030076604459)) (lf 117653516124167)) (node (node (lf 1269787) (lf 918839882200711232) (lf 1269787) (lf 1269787)) (node (lf 105015575691422) (lf 134702523793446) (lf 105015575691422) (lf 105015575691422)) (node (lf 3285391) (lf 738678303040503840) (lf 3285391) (lf 3285391)) (lf 85766739279900)) (node (node (lf 53328528777233) (lf 8265123241897275113548) (lf 53328528777233) (lf 53328528777233)) (node (lf 99740291233317385855918090) (lf 5682263782215928414216) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3375413) (lf 7822284272944942678060)))) (node (node (node (node (lf 548875) (lf 963864886713696300) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1008922871475208276) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 7453160220494521352200) (lf 1695823) (lf 1695823)) (lf 3195205)) (node (node (lf 81000833945388945089052676) (lf 981883681927544884) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 1130507969201946632) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101305045) (lf 675616913140924428) (lf 15101305045) (lf 15101305045)) (lf 981870486713761799)) (node (node (lf 29139004465171) (lf 105561169854522) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 1130491477735243802) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1666396739890462770) (lf 828747003898052630) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 6845923339)) (node (node (lf 18143888187405) (lf 981890278997311552) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 134703328297008) (lf 13624729795) (lf 13624729795)) (node (lf 3244303) (lf 7305658340891777351716) (lf 3244303) (lf 3244303)) (lf 85769021095964))) (node (node (node (lf 1597603) (lf 94566053920812) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 117654590095446) (lf 12148121765) (lf 12148121765)) (node (lf 1728595) (lf 738665108900970504) (lf 1728595) (lf 1728595)) (lf 3391829)) (node (node (lf 647185) (lf 954863182198292534) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 1130493675819008012) (lf 7449468971) (lf 7449468971)) (node (lf 8523538463) (lf 828753600296828940) (lf 8523538463) (lf 8523538463)) (lf 94567328956460)) (node (node (lf 7822230220957683957892) (lf 981901273039798330) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629418) (lf 134700912214048) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8523817079) (lf 7305658333195195957270) (lf 8523817079) (lf 8523817079)) (lf 8043555121041219354652)) (node (node (lf 6936696433977169445004) (lf 112158642372680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 954875284410613892) (lf 1130511271360757822) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 3277083) (lf 909828291207708714) (lf 3277083) (lf 3277083)) (lf 981870488727535644))) (node (node (node (lf 11074117765) (lf 98962757861428) (lf 11074117765) (lf 11074117765)) (node (lf 1368229) (lf 123152148234336) (lf 1368229) (lf 1368229)) (node (lf 186922681647124) (lf 891787497708060680) (lf 186922681647124) (lf 186922681647124)) (lf 3162479)) (node (node (lf 1695879) (lf 100062269603894) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 1130491477332590612) (lf 3959857203) (lf 3959857203)) (node (lf 1603336999258325028) (lf 693635709696950292) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 105557411708939)) (node (node (lf 1319063) (lf 123152013983802) (lf 1319063) (lf 1319063)) (node (lf 69823350956079) (lf 134702523777060) (lf 69823350956079) (lf 69823350956079)) (node (lf 2007261) (lf 7305631313796454940698) (lf 2007261) (lf 2007261)) (lf 810733702887145500)) (node (node (lf 516127) (lf 7114358856) (lf 516127) (lf 516127)) (node (lf 117661570228358) (lf 5534653800828964536328) (lf 117661570228358) (lf 117661570228358)) (lf 3260711) (lf 819749694074175532))) (node (node (node (lf 1188959098322862084) (lf 7822338320538517733428) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884532267569981440010) (lf 1103463281693196296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1843415) (lf 5534689831825006821388) (lf 1843415) (lf 1843415)) (lf 3506553)) (node (node (lf 1319057) (lf 1008906378800791606) (lf 1319057) (lf 1319057)) (node (lf 103916265447573) (lf 1130491477466808342) (lf 103916265447573) (lf 103916265447573)) (node (lf 827469) (lf 765693303735009300) (lf 827469) (lf 827469)) (lf 954875280248963148)) (node (node (lf 50031738707987) (lf 1008911876090298432) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028256) (lf 1103490771497566246) (lf 175926223028256) (lf 175926223028256)) (node (lf 3514795) (lf 7305649331493499338784) (lf 3514795) (lf 3514795)) (lf 1008892084880883740)) (node (node (lf 10625756950164884652048) (lf 1008918473831350348) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 927853687049044106) (lf 6272559592575707807752) (lf 927853687049044106) (lf 927853687049044106)) (lf 3522869) (lf 864785693569187884)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879284820557868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 116555346903124) (lf 11476983971) (lf 11476983971)) (node (lf 647239) (lf 7305604282303086018568) (lf 647239) (lf 647239)) (lf 3260743)) (node (node (lf 112711552868493) (lf 1008905279691817012) (lf 112711552868493) (lf 112711552868493)) (node (lf 103365704237220) (lf 1103492968507588616) (lf 103365704237220) (lf 103365704237220)) (node (lf 14832803997) (lf 7453160222693544607756) (lf 14832803997) (lf 14832803997)) (lf 85771235967004)) (node (node (lf 10182981046450943836164) (lf 117653516124218) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 137999044444186) (lf 106115288719541) (lf 106115288719541)) (node (lf 2007219) (lf 6125039690877872898070) (lf 2007219) (lf 2007219)) (lf 8053882887)) (node (node (lf 1279039888305586188) (lf 1008911876761583680) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1613893) (lf 138002265882672) (lf 1613893) (lf 1613893)) (node (lf 3178773) (lf 891802890870849572) (lf 3178773) (lf 3178773)) (lf 8043735265026314502172))) (node (node (node (lf 1409359877) (lf 7084369478396991160372) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 117655798104150) (lf 1368103) (lf 1368103)) (node (lf 5839151171) (lf 828753600028393480) (lf 5839151171) (lf 5839151171)) (lf 3359063)) (node (node (lf 647215) (lf 100062269489206) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 134699570036748) (lf 11745452199) (lf 11745452199)) (node (lf 23623114784) (lf 101164465389580) (lf 23623114784) (lf 23623114784)) (lf 94567328989228)) (node (node (lf 10256777044238822162438) (lf 116556286296122) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 1130507970812559392) (lf 12953559221) (lf 12953559221)) (node (lf 8523800679) (lf 882787994900496406) (lf 8523800679) (lf 8523800679)) (lf 774704904928591900)) (node (node (lf 8117414155484147122316) (lf 116556286296136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 1103490773510832196) (lf 1630279) (lf 1630279)) (node (lf 3391773) (lf 891820483057057840) (lf 3391773) (lf 3391773)) (lf 1008892086894460956))) (node (node (node (lf 13221798021) (lf 7527136372163099492404) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 123153356243040) (lf 12416491657) (lf 12416491657)) (node (lf 14295802005) (lf 882806691161735176) (lf 14295802005) (lf 14295802005)) (lf 3342703)) (node (node (lf 7600842271574581133446) (lf 918834386655871030) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840803) (lf 134700106907668) (lf 3959840803) (lf 3959840803)) (node (lf 13208400238163494748198) (lf 720657307461222420) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 7114014731)) (node (node (lf 10805747849) (lf 6845923386) (lf 10805747849) (lf 10805747849)) (node (lf 96114251522628260181950494) (lf 1130511269615927332) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8523735103) (lf 7305658335394219212826) (lf 8523735103) (lf 8523735103)) (lf 819740898920677404)) (node (node (lf 10671579287) (lf 8456585288) (lf 10671579287) (lf 10671579287)) (node (lf 180324806475784) (lf 6124949611188743929864) (lf 180324806475784) (lf 180324806475784)) (lf 3244331) (lf 819749698637578284))) (node (node (node (lf 1122437) (lf 918833286741590068) (lf 1122437) (lf 1122437)) (node (lf 94569476931722) (lf 1103466580228128776) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107586587) (lf 6124985642184786214924) (lf 6107586587) (lf 6107586587)) (lf 3416479)) (node (node (lf 5570207763) (lf 100064014663734) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 134700241125398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 61030076833871) (lf 882786895388868628) (lf 61030076833871) (lf 61030076833871)) (lf 116554944118791)) (node (node (lf 85232590957989897410068490) (lf 7896125303430559924288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 137999850258470) (lf 106115691389089) (lf 106115691389089)) (node (lf 3211529) (lf 7305658338692754096160) (lf 3211529) (lf 3211529)) (lf 85770363158556)) (node (node (lf 12953329823) (lf 112158642569292) (lf 12953329823) (lf 12953329823)) (node (lf 1679437) (lf 7305577260705321746440) (lf 1679437) (lf 1679437)) (lf 3359035) (lf 94564711465004))))) (node (node (node (node (node (lf 155653) (lf 918828890037256236) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 963886875604074580) (lf 123708011454621) (lf 123708011454621)) (node (lf 14832738507) (lf 6051207670890045292552) (lf 14832738507) (lf 14832738507)) (lf 3277119)) (node (node (lf 1155211) (lf 954862083760619572) (lf 1155211) (lf 1155211)) (node (lf 3288703019) (lf 1103473177297993736) (lf 3288703019) (lf 3288703019)) (node (lf 1126020867820241050) (lf 7231790286609372577804) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 112159246352395)) (node (node (lf 12013707411) (lf 105557948629050) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 1103489670912180246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13503516619794991923246) (lf 7305766418486741418004) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 117654858416135)) (node (node (lf 981871590655615114) (lf 954868680830386240) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115490054304) (lf 1130511270018580522) (lf 106115490054304) (lf 106115490054304)) (node (lf 3178765) (lf 855785095008075808) (lf 3178765) (lf 3178765)) (lf 864776897476165660))) (node (node (node (lf 1597573) (lf 1008900882987483180) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 116556689244244) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893198023) (lf 828750301493461000) (lf 13893198023) (lf 13893198023)) (lf 3162443)) (node (node (lf 6346382602072256233604) (lf 98964100382772) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1130484879725854732) (lf 1433647) (lf 1433647)) (node (lf 6510305311) (lf 6125039685380314759180) (lf 6510305311) (lf 6510305311)) (lf 954857688331354156)) (node (node (lf 12147990677) (lf 8456306746) (lf 12147990677) (lf 12147990677)) (node (lf 1515703) (lf 1130512368456482842) (lf 1515703) (lf 1515703)) (node (lf 2056403) (lf 7305631311597431685142) (lf 2056403) (lf 2056403)) (lf 7114375179)) (node (node (lf 103914386186389) (lf 105560230641728) (lf 103914386186389) (lf 103914386186389)) (node (lf 55531042054213) (lf 138001864130628) (lf 55531042054213) (lf 55531042054213)) (node (lf 3227927) (lf 891813892429758502) (lf 3227927) (lf 3227927)) (lf 954848891365916700))) (node (node (node (lf 4630618117) (lf 819754096281436212) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 119853881786458) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14430134467) (lf 765686706665242632) (lf 14430134467) (lf 14430134467)) (lf 3318163)) (node (node (lf 1433745) (lf 7822284278442500816950) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 1103490769752735756) (lf 35737416605713) (lf 35737416605713)) (node (lf 7181475939) (lf 6124994653782087483412) (lf 7181475939) (lf 7181475939)) (lf 98962757812235)) (node (node (lf 14429905047) (lf 117656200593466) (lf 14429905047) (lf 14429905047)) (node (lf 12684992669) (lf 134700912721952) (lf 12684992669) (lf 12684992669)) (node (lf 25233924214) (lf 101165136986134) (lf 25233924214) (lf 25233924214)) (lf 7527082315773431414812)) (node (node (lf 4228128799) (lf 117656200593480) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 1103492972668338246) (lf 56630687899719) (lf 56630687899719)) (node (lf 3211553) (lf 108864000081990) (lf 3211553) (lf 3211553)) (lf 85769021341724))) (node (node (node (lf 319495) (lf 864790092555223092) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8053932132) (lf 1400875) (lf 1400875)) (node (lf 5839052823) (lf 7305766411889671651336) (lf 5839052823) (lf 5839052823)) (lf 3539315)) (node (node (lf 2214731785) (lf 963870382527004726) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 1103489670777962516) (lf 12282388643) (lf 12282388643)) (node (lf 7181459499) (lf 6272640663966070390804) (lf 7181459499) (lf 7181459499)) (lf 105561169854471)) (node (node (lf 1319049) (lf 8053932090) (lf 1319049) (lf 1319049)) (node (lf 105565935550622) (lf 1130496976098770982) (lf 105565935550622) (lf 105565935550622)) (node (lf 3219847) (lf 7305793443383040573466) (lf 3219847) (lf 3219847)) (lf 819740902141902876)) (node (node (lf 53328528793629) (lf 963882477154910284) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979607107) (lf 7305541231908302716936) (lf 58829979607107) (lf 58829979607107)) (lf 3244337) (lf 94564845568044)))) (node (node (node (node (lf 548871) (lf 8043744281021662281772) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 981901274113589332) (lf 1335331) (lf 1335331)) (node (lf 13758931085) (lf 828744803935240200) (lf 13758931085) (lf 13758931085)) (lf 3440961)) (node (node (lf 1155085) (lf 963869283418030132) (lf 1155085) (lf 1155085)) (node (lf 3288703013) (lf 137997836484616) (lf 3288703013) (lf 3288703013)) (node (lf 14832853205) (lf 5903633720499123699724) (lf 14832853205) (lf 14832853205)) (lf 85765799510023)) (node (node (lf 14161240211) (lf 981890277923356730) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 1130514567211335702) (lf 105015642742935) (lf 105015642742935)) (node (lf 811091) (lf 7453376399873705295892) (lf 811091) (lf 811091)) (lf 119855828107354)) (node (node (lf 18143888236565) (lf 963875880085143616) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 16443179056) (lf 5033746499) (lf 5033746499)) (node (lf 3293453) (lf 7305793446681575456800) (lf 3293453) (lf 3293453)) (lf 981870486714122268))) (node (node (node (lf 1597579) (lf 94566456524844) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 981902374967394390) (lf 11611185315) (lf 11611185315)) (node (lf 1679505) (lf 7453205256490795139080) (lf 1679505) (lf 1679505)) (lf 3293515)) (node (node (lf 139275) (lf 98964503199796) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 1103469879031496716) (lf 7449485359) (lf 7449485359)) (node (lf 6107619407) (lf 7305631306099873546252) (lf 6107619407) (lf 6107619407)) (lf 981879286095626284)) (node (node (lf 14295670933) (lf 1008918473160097850) (lf 14295670933) (lf 14295670933)) (node (lf 1581241) (lf 1130493677161185312) (lf 1581241) (lf 1581241)) (node (lf 9224480056518695862450) (lf 7305649325995941199894) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8456585227)) (node (node (lf 121506840682637) (lf 112156897542216) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111747289283) (lf 138002266783818) (lf 117111747289283) (lf 117111747289283)) (node (lf 3162395) (lf 891803993067012134) (lf 3162395) (lf 3162395)) (lf 981870487385358364))) (node (node (node (lf 9463472261) (lf 918833285130829876) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 119855223980122) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1744981) (lf 101164196954120) (lf 1744981) (lf 1744981)) (lf 3391845)) (node (node (lf 1695883) (lf 864791192066850870) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 1130485979774369812) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6778806341) (lf 7305586274501646270484) (lf 6778806341) (lf 6778806341)) (lf 864791188308672523)) (node (node (lf 1237141) (lf 119853881704506) (lf 1237141) (lf 1237141)) (node (lf 35738356244527) (lf 1130496975964553252) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056411) (lf 6051252716781923729434) (lf 2056411) (lf 2056411)) (lf 810733701544968220)) (node (node (lf 253979) (lf 123152013983816) (lf 253979) (lf 253979)) (node (lf 118211393151171) (lf 134703731294282) (lf 118211393151171) (lf 118211393151171)) (lf 3162407) (lf 810742497637990444))) (node (node (node (lf 1368199) (lf 98962757976116) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 8456700010) (lf 58827831861283) (lf 58827831861283)) (node (lf 1108003719927611542) (lf 7453367386077380771848) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3424633)) (node (node (lf 10805715085) (lf 981884781036519478) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856916) (lf 137998642298900) (lf 169328347856916) (lf 169328347856916)) (node (lf 876645) (lf 7305658332095684329492) (lf 876645) (lf 876645)) (lf 117653516124171)) (node (node (lf 32437539397651) (lf 954868679756546112) (lf 32437539397651) (lf 32437539397651)) (node (lf 1581121) (lf 138001058676774) (lf 1581121) (lf 1581121)) (node (lf 3293443) (lf 828752502127362080) (lf 3293443) (lf 3293443)) (lf 918820090991296540)) (node (node (lf 53330676293661) (lf 981896875664425036) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291233317385788735498) (lf 5903624711100845686792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3391797) (lf 8043645201829859950636)))) (node (node (node (node (lf 286739) (lf 981879283478380588) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 1008922871877861460) (lf 3422871587) (lf 3422871587)) (node (lf 5302214727) (lf 675614718278418440) (lf 5302214727) (lf 5302214727)) (lf 3162439)) (node (node (lf 81000834017446539126980612) (lf 981883682867068980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 1103489669972656136) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101305037) (lf 828744804203675660) (lf 15101305037) (lf 15101305037)) (lf 85770967482396)) (node (node (lf 46732801122323) (lf 105561572507706) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 1130493676758532122) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023669) (lf 7231817313704694988822) (lf 2023669) (lf 2023669)) (lf 9328967780)) (node (node (lf 1279039888305635348) (lf 981890279936835648) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161600707) (lf 138001863180336) (lf 14161600707) (lf 14161600707)) (node (lf 3260687) (lf 828755800930730020) (lf 3260687) (lf 3260687)) (lf 85770363273244))) (node (node (node (lf 7158066364012550996100) (lf 94566456573996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 117654858530902) (lf 11611185285) (lf 11611185285)) (node (lf 5839167571) (lf 7010501413119470108680) (lf 5839167571) (lf 5839167571)) (lf 3424597)) (node (node (lf 253963) (lf 963870381587251254) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 1130494775330652172) (lf 4228243495) (lf 4228243495)) (node (lf 12913153246644708950046) (lf 7305658327697637818380) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 94565113888775)) (node (node (lf 1237015) (lf 1008922871206674490) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 137999447097376) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8121147495) (lf 828755799991205910) (lf 8121147495) (lf 8121147495)) (lf 8264916049926136627228)) (node (node (lf 8117288054694580748428) (lf 1008922871206674504) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 112163408068740) (lf 1130512370872401982) (lf 112163408068740) (lf 112163408068740)) (node (lf 3293467) (lf 7305766430581369323562) (lf 3293467) (lf 3293467)) (lf 981870489130188828))) (node (node (node (lf 13221601413) (lf 98963160514612) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 123152416669792) (lf 12416508041) (lf 12416508041)) (node (lf 1531270608053633044) (lf 909801896485978120) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244399)) (node (node (lf 1433759) (lf 100062672257078) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 1130493676355878932) (lf 3557187619) (lf 3557187619)) (node (lf 61029808136231) (lf 828747003763834900) (lf 61029808136231) (lf 61029808136231)) (lf 119856096297018)) (node (node (lf 12416376969) (lf 123152416636986) (lf 12416376969) (lf 12416376969)) (node (lf 69823216705591) (lf 138001058660388) (lf 69823216705591) (lf 69823216705591)) (node (lf 2007229) (lf 828752501724708890) (lf 2007229) (lf 2007229)) (lf 810733703289798684)) (node (node (lf 10805829787) (lf 8053882952) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 5682227753418909384712) (lf 40136939708425) (lf 40136939708425)) (lf 3309863) (lf 7084369473998944649260))) (node (node (node (lf 9740205138888510980100) (lf 7896125296833490157620) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 1130484879457419272) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843413) (lf 5682263784414951669772) (lf 1843413) (lf 1843413)) (lf 3539321)) (node (node (lf 1204243) (lf 1008906379203444790) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1130493676490096662) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 827437) (lf 828755799856988180) (lf 827437) (lf 827437)) (lf 112159246549068)) (node (node (lf 85231410240267290920763402) (lf 105559827742784) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926222913568) (lf 1130512369261789222) (lf 175926222913568) (lf 175926222913568)) (node (lf 3547567) (lf 747685502295261216) (lf 3547567) (lf 3547567)) (lf 85768618328092)) (node (node (lf 10625756967207516225552) (lf 1008918475173527628) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 981897982156300426) (lf 666607514862911496) (lf 981897982156300426) (lf 981897982156300426)) (lf 3359031) (lf 864785694911365164)))) (node (node (node (node (lf 1106053) (lf 981879285223211052) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 116556286427220) (lf 12013887651) (lf 12013887651)) (node (lf 7449731143) (lf 7453178234893030866952) (lf 7449731143) (lf 7449731143)) (lf 3293511)) (node (node (lf 95118293049477) (lf 1008905280631341108) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119165653132) (lf 1130514566271811592) (lf 95119165653132) (lf 95119165653132)) (node (lf 14832738461) (lf 675616917301673996) (lf 14832738461) (lf 14832738461)) (lf 819749699509993516)) (node (node (lf 12147925139) (lf 119852807815226) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 138001058578458) (lf 12416639157) (lf 12416639157)) (node (lf 2056439) (lf 720658406972850198) (lf 2056439) (lf 2056439)) (lf 8053882891)) (node (node (lf 88521223397525) (lf 1008911877701107776) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734143692867) (lf 16442572848) (lf 46734143692867) (lf 46734143692867)) (node (lf 3195157) (lf 828755801064947750) (lf 3195157) (lf 3195157)) (lf 8265096193911231774748))) (node (node (node (lf 2483101701) (lf 8043600170231632674868) (lf 2483101701) (lf 2483101701)) (node (lf 30239724199971) (lf 117656200757334) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698586323) (lf 7010510420318724866056) (lf 14698586323) (lf 14698586323)) (lf 3359067)) (node (node (lf 81605370723245044590002182) (lf 100062672142390) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 137998104920076) (lf 12819226795) (lf 12819226795)) (node (lf 1843421) (lf 891789696731316236) (lf 1843421) (lf 1843421)) (lf 94567329103916)) (node (node (lf 10256777044239291965446) (lf 116556688949306) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559213) (lf 1103489671583268896) (lf 12953559213) (lf 12953559213)) (node (lf 8523800663) (lf 891795194289455126) (lf 8523800663) (lf 8523800663)) (lf 774704906270769180)) (node (node (lf 8117414157133615890572) (lf 116556688949320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47833655337027) (lf 1103492972534120516) (lf 47833655337027) (lf 47833655337027)) (node (lf 3440925) (lf 909835981346619440) (lf 3440925) (lf 3440925)) (lf 85768752889884))) (node (node (node (lf 7231862348606289805445) (lf 7822284277342989189172) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515685) (lf 123153758896224) (lf 1515685) (lf 1515685)) (node (lf 9003002017000365523092) (lf 891813890416492552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3482023)) (node (node (lf 1187857) (lf 8265096208204882935862) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 137998641790996) (lf 3959840787) (lf 3959840787)) (node (lf 7449960547) (lf 828750302298767380) (lf 7449960547) (lf 7449960547)) (lf 9329000506)) (node (node (lf 12416458901) (lf 7114358842) (lf 12416458901) (lf 12416458901)) (node (lf 106115691372719) (lf 1103490771363348516) (lf 106115691372719) (lf 106115691372719)) (node (lf 1720444884563640382) (lf 828755800259641370) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 7822239228152575868956)) (node (node (lf 12819095707) (lf 954875277900152908) (lf 12819095707) (lf 12819095707)) (node (lf 180324806459400) (lf 6272523563778688778248) (lf 180324806459400) (lf 180324806459400)) (lf 3309867) (lf 864785690750566444))) (node (node (node (lf 106507) (lf 918833287144243252) (lf 106507) (lf 106507)) (node (lf 95668988559498) (lf 1130488177992351752) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107521051) (lf 6272559594774731063308) (lf 6107521051) (lf 6107521051)) (lf 3359103)) (node (node (lf 1812127763) (lf 100064014680118) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 137998776008726) (lf 1499191) (lf 1499191)) (node (lf 61030076833839) (lf 891794094777827348) (lf 61030076833839) (lf 61030076833839)) (lf 116557293060180)) (node (node (lf 120407060603027) (lf 8265060184905422045248) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624304824) (lf 134701583302698) (lf 106115624304824) (lf 106115624304824)) (node (lf 3227913) (lf 828755800662294560) (lf 3227913) (lf 3227913)) (lf 864776895194464284)) (node (node (lf 15100813471) (lf 112157300408396) (lf 15100813471) (lf 15100813471)) (node (lf 5167996997) (lf 7453151213295266594824) (lf 5167996997) (lf 5167996997)) (lf 3391803) (lf 94565114118188))))) (node (node (node (node (node (lf 286725) (lf 954857685714108460) (lf 286725) (lf 286725)) (node (lf 12953329809) (lf 963886876946251860) (lf 12953329809) (lf 12953329809)) (node (lf 13758980237) (lf 6124994647185017716744) (lf 13758980237) (lf 13758980237)) (lf 3350935)) (node (node (lf 1269899) (lf 954862084163272756) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1130494775062216712) (lf 24741897609229) (lf 24741897609229)) (node (lf 1126020867820175514) (lf 7305577262904345001996) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 116557292929035)) (node (node (lf 14161191059) (lf 918839882200645690) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 1130511268676403222) (lf 105015777091751) (lf 105015777091751)) (node (lf 13503584176538181550126) (lf 7305793440084505690132) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1008926172627337306)) (node (node (lf 981870491076804746) (lf 954868681233039424) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 1130512369530224682) (lf 1597507) (lf 1597507)) (node (lf 3195149) (lf 882806692772347936) (lf 3195149) (lf 3195149)) (lf 864776898415689756))) (node (node (node (lf 1204359) (lf 94564845912108) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 981902373222563926) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695949) (lf 7010483398720960593928) (lf 1695949) (lf 1695949)) (lf 3195211)) (node (node (lf 7526974222789667537028) (lf 98964503035956) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 1103464381473275916) (lf 3288719403) (lf 3288719403)) (node (lf 8523620439) (lf 720652909414711308) (lf 8523620439) (lf 8523620439)) (lf 963864887317676076)) (node (node (lf 14295474325) (lf 954875276826345530) (lf 14295474325) (lf 14295474325)) (node (lf 12953526453) (lf 1130514567479771162) (lf 12953526453) (lf 12953526453)) (node (lf 2056371) (lf 6125057705276382412822) (lf 2056371) (lf 2056371)) (lf 8053932043)) (node (node (lf 103914386186381) (lf 105561170198592) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530236715013) (lf 134703463465030) (lf 55530236715013) (lf 55530236715013)) (node (lf 3277079) (lf 909828290939273254) (lf 3277079) (lf 3277079)) (lf 963856088875843612))) (node (node (node (lf 2483200005) (lf 819754096684089396) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 119854821310554) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430134419) (lf 828755799051681800) (lf 14430134419) (lf 14430134419)) (lf 3342687)) (node (node (lf 1695889) (lf 8043645207327418089526) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 1130512367516958732) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7181492323) (lf 6272568606372032331796) (lf 7181492323) (lf 7181492323)) (lf 98965375451188)) (node (node (lf 118209782145171) (lf 1008926169741606970) (lf 118209782145171) (lf 118209782145171)) (node (lf 864795044384964764) (lf 137999447605280) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 25233924214) (lf 7305793441184017317910) (lf 25233924214) (lf 25233924214)) (lf 7822230220953321111580)) (node (node (lf 270367) (lf 1008926169741606984) (lf 270367) (lf 270367)) (node (lf 98530627489893313900199942) (lf 1130514570432561222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3244321) (lf 7305793463174249873470) (lf 3244321) (lf 3244321)) (lf 85769960898588))) (node (node (node (lf 581639) (lf 864790092957876276) (lf 581639) (lf 581639)) (node (lf 32438747504683) (lf 8456585316) (lf 32438747504683) (lf 32438747504683)) (node (lf 12618104419007622332438) (lf 7453340364479616499720) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3252619)) (node (node (lf 3288473609) (lf 963870382929657910) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 1103490770289606676) (lf 12282388627) (lf 12282388627)) (node (lf 7181262891) (lf 747678905225494548) (lf 7181262891) (lf 7181262891)) (lf 105561572507659)) (node (node (lf 1515681) (lf 8456585274) (lf 1515681) (lf 1515681)) (node (lf 105565935485086) (lf 134701314867238) (lf 105565935485086) (lf 105565935485086)) (node (lf 3227907) (lf 7453376403172240179226) (lf 3227907) (lf 3227907)) (lf 819740902544556060)) (node (node (lf 53330676293663) (lf 963882477557563468) (lf 53330676293663) (lf 53330676293663)) (node (lf 99739700883462732043010058) (lf 7453115184498247565320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3260721) (lf 94565114003500)))) (node (node (node (node (lf 155659) (lf 963864884968865836) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 981901275053113428) (lf 2617548835) (lf 2617548835)) (node (lf 14832738445) (lf 7231799291609604079624) (lf 14832738445) (lf 14832738445)) (lf 3522881)) (node (node (lf 42334217805837) (lf 8265123228703135580212) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702989) (lf 134702523547656) (lf 3288702989) (lf 3288702989)) (node (lf 14832853197) (lf 6051207673089068548108) (lf 14832853197) (lf 14832853197)) (lf 85765799510027)) (node (node (lf 7748434236364146507923) (lf 105559827677242) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 134700241633302) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 811059) (lf 891794097462362132) (lf 811059) (lf 811059)) (lf 119855828156506)) (node (node (lf 18143888236557) (lf 963875880487796800) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 16845832240) (lf 13356277955) (lf 13356277955)) (node (lf 3162383) (lf 7453376406470775062560) (lf 3162383) (lf 3162383)) (lf 1008892084880998428))) (node (node (node (lf 1335443) (lf 94565114363948) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 1008923970986836054) (lf 12148056227) (lf 12148056227)) (node (lf 1843345) (lf 720650714552205320) (lf 1843345) (lf 1843345)) (lf 3342667)) (node (node (lf 139271) (lf 864791188308705334) (lf 139271) (lf 139271)) (node (lf 3154468903) (lf 1130491476795719692) (lf 3154468903) (lf 3154468903)) (node (lf 8523571287) (lf 7453205258689818394636) (lf 8523571287) (lf 8523571287)) (lf 1008900883859898412)) (node (node (lf 117110136348821) (lf 112156897542202) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576115755) (lf 1130494776672829472) (lf 34638576115755) (lf 34638576115755)) (node (lf 2007253) (lf 828753600967917590) (lf 2007253) (lf 2007253)) (lf 9329164394)) (node (node (lf 103914386137229) (lf 112157300195400) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289221) (lf 16443179118) (lf 117111747289221) (lf 117111747289221)) (node (lf 3195163) (lf 101166478655530) (lf 3195163) (lf 3195163)) (lf 981870487519576092))) (node (node (node (lf 11074084997) (lf 981883680853540916) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 119854821359706) (lf 12416508069) (lf 12416508069)) (node (lf 46734814781461) (lf 855758700152225800) (lf 46734814781461) (lf 46734814781461)) (lf 3359079)) (node (node (lf 1302663) (lf 918834384642572342) (lf 1302663) (lf 1302663)) (node (lf 1369129474381430800) (lf 1130488178797658132) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6778806309) (lf 7453160227091591118868) (lf 6778806309) (lf 6778806309)) (lf 100064618807350)) (node (node (lf 10805764233) (lf 119854821228602) (lf 10805764233) (lf 10805764233)) (node (lf 69823350956091) (lf 134701180649508) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 6125039693076896153626) (lf 2056413) (lf 2056413)) (lf 810733701679185948)) (node (node (lf 4228112407) (lf 123152416637000) (lf 4228112407) (lf 4228112407)) (node (lf 963883583311200390) (lf 138002266177610) (lf 963883583311200390) (lf 963883583311200390)) (lf 3211559) (lf 810742498040643628))) (node (node (node (lf 1630343) (lf 98963160629300) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 1103458883646619656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101255893) (lf 7453376393276635529224) (lf 15101255893) (lf 15101255893)) (lf 3449251)) (node (node (lf 1187981) (lf 981884781439172662) (lf 1187981) (lf 1187981)) (node (lf 1387137825643986964) (lf 1130488178931875862) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 876621) (lf 7453232284685629177876) (lf 876621) (lf 876621)) (lf 9060515912)) (node (node (lf 50031738724379) (lf 963875879145504832) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 1130507971215212582) (lf 35738356162593) (lf 35738356162593)) (node (lf 3318163) (lf 7010501426313609642016) (lf 3318163) (lf 3318163)) (lf 954848888547131420)) (node (node (lf 53330676293649) (lf 981896876067078220) (lf 53330676293649) (lf 53330676293649)) (node (lf 120410282221763) (lf 6051198663690790535176) (lf 120410282221763) (lf 120410282221763)) (lf 3424565) (lf 8265006130714777223212)))) (node (node (node (node (lf 548883) (lf 981879283612598316) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1008922872817385556) (lf 11208532131) (lf 11208532131)) (node (lf 647243) (lf 5903651732698609958920) (lf 647243) (lf 647243)) (lf 3211591)) (node (node (lf 81000834017453136398098442) (lf 981883683269722164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460059277) (lf 1103490769484300296) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101304989) (lf 7231799293808627335180) (lf 15101304989) (lf 15101304989)) (lf 85771235917852)) (node (node (lf 46732801187861) (lf 112155286896698) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 1130494776270176282) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056437) (lf 7305604289999667413014) (lf 2056437) (lf 2056437)) (lf 9060565092)) (node (node (lf 1279039888305635340) (lf 981890280339488832) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235342531) (lf 134703462531120) (lf 15235342531) (lf 15235342531)) (node (lf 3293455) (lf 7305676355290286866468) (lf 3293455) (lf 3293455)) (lf 918820092602056732))) (node (node (node (lf 1089541) (lf 94566456688684) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 117655798054998) (lf 12148056197) (lf 12148056197)) (node (lf 6107603027) (lf 7453223270889304653832) (lf 6107603027) (lf 6107603027)) (lf 3490133)) (node (node (lf 385055) (lf 981884780365168694) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 1103475376589717516) (lf 7449468967) (lf 7449468967)) (node (lf 12913288354633530064926) (lf 7453232280287582666764) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 94567060553772)) (node (node (lf 10256632915856606773254) (lf 116554944118842) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1414164371814563866) (lf 134702523744288) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8121147479) (lf 7231889371298733047830) (lf 8121147479) (lf 8121147479)) (lf 774704904525938716)) (node (node (lf 8117414157133615939732) (lf 116554944118856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 116561454579844) (lf 1130514569895690302) (lf 116561454579844) (lf 116561454579844)) (node (lf 3326235) (lf 107764488110128) (lf 3326235) (lf 3326235)) (lf 1008892085149630492))) (node (node (node (lf 11074183301) (lf 98964100038708) (lf 11074183301) (lf 11074183301)) (node (lf 1515687) (lf 123153356193888) (lf 1515687) (lf 1515687)) (node (lf 186922681532436) (lf 74774173057032) (lf 186922681532436) (lf 186922681532436)) (lf 3285391)) (node (node (lf 1695903) (lf 100064014434358) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 1130494775867523092) (lf 3557187603) (lf 3557187603)) (node (lf 13208400242012121219142) (lf 7305604288900155785236) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 6711361547)) (node (node (lf 1237129) (lf 123153356161082) (lf 1237129) (lf 1237129)) (node (lf 96114251527134608856825886) (lf 1130507971080994852) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1810621) (lf 7305649328194964455450) (lf 1810621) (lf 1810621)) (lf 819740897981153308)) (node (node (lf 10805829783) (lf 8456536136) (lf 10805829783) (lf 10805829783)) (node (lf 180324806475844) (lf 5903588682303826657288) (lf 180324806475844) (lf 180324806475844)) (lf 3162411) (lf 819749696892747820))) (node (node (node (lf 9740205138888510980100) (lf 8043699249423435006004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 1103464381204840456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15034138836) (lf 5903624713299868942348) (lf 15034138836) (lf 15034138836)) (lf 3187075)) (node (node (lf 1543675923) (lf 1008906380142968886) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 1130494776001740822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 630829) (lf 7231889370199221420052) (lf 630829) (lf 630829)) (lf 112157300195335)) (node (node (lf 85232590831888008332066826) (lf 105561572573248) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691421881) (lf 1130514568285077542) (lf 106115691421881) (lf 106115691421881)) (node (lf 3383707) (lf 828753601639006240) (lf 3383707) (lf 3383707)) (lf 85769020981276)) (node (node (lf 10805829789) (lf 112157300392012) (lf 10805829789) (lf 10805829789)) (node (lf 981896882577490058) (lf 828743704423596040) (lf 981896882577490058) (lf 981896882577490058)) (lf 3424567) (lf 963864884029227052)))) (node (node (node (node (lf 1138821) (lf 1008900881242652716) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 116556689080404) (lf 15235113123) (lf 15235113123)) (node (lf 909391) (lf 6051252706886319079432) (lf 909391) (lf 909391)) (lf 3342663)) (node (node (lf 112710479093893) (lf 1008905281033994292) (lf 112710479093893) (lf 112710479093893)) (node (lf 103365704237196) (lf 134699302109192) (lf 103365704237196) (lf 103365704237196)) (node (lf 6510305367) (lf 828747003226963980) (lf 6510305367) (lf 6510305367)) (lf 94567328596012)) (node (node (lf 14295408787) (lf 123151745351738) (lf 14295408787) (lf 14295408787)) (node (lf 12416639157) (lf 1130507970409906202) (lf 12416639157) (lf 12416639157)) (node (lf 2023635) (lf 828750302432985110) (lf 2023635) (lf 2023635)) (lf 8456536075)) (node (node (lf 88521223397517) (lf 105560230625344) (lf 88521223397517) (lf 88521223397517)) (node (lf 55530236715075) (lf 16845226032) (lf 55530236715075) (lf 55530236715075)) (node (lf 3227925) (lf 101166210220070) (lf 3227925) (lf 3227925)) (lf 954848889621086236))) (node (node (node (lf 4630585349) (lf 8264961099116549947444) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 1008926170010091610) (lf 56628540137507) (lf 56628540137507)) (node (lf 14295916739) (lf 7231871349203642138632) (lf 14295916739) (lf 14295916739)) (lf 3391835)) (node (node (lf 1187979) (lf 100063611666486) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 134702523580428) (lf 12819226791) (lf 12819226791)) (node (lf 15101304993) (lf 891813890684928012) (lf 15101304993) (lf 15101304993)) (lf 94566456066055)) (node (node (lf 84023517546408279781031942) (lf 981902372551442490) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559197) (lf 1130511269347491872) (lf 12953559197) (lf 12953559197)) (node (lf 8523800631) (lf 882806692101259286) (lf 8523800631) (lf 8523800631)) (lf 6715425576528734748700)) (node (node (lf 1302559) (lf 117654455763016) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 1130514570298343492) (lf 56629748359235) (lf 56629748359235)) (node (lf 3490077) (lf 891820490707484740) (lf 3490077) (lf 3490077)) (lf 85769021325340))) (node (node (node (lf 1105927) (lf 8043645206227906461748) (lf 1105927) (lf 1105927)) (node (lf 1351817) (lf 123153759010912) (lf 1351817) (lf 1351817)) (node (lf 1761367) (lf 909828288926007304) (lf 1761367) (lf 1761367)) (lf 3359091)) (node (node (lf 1140957193) (lf 954863183272247350) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 134702523645972) (lf 12282405043) (lf 12282405043)) (node (lf 7449960523) (lf 7305631310497920057364) (lf 7449960523) (lf 7449960523)) (lf 9060728890)) (node (node (lf 1319061) (lf 8053882938) (lf 1319061) (lf 1319061)) (node (lf 106115691372703) (lf 1130512369127571492) (lf 106115691372703) (lf 106115691372703)) (node (lf 3162371) (lf 7305676349792728727578) (lf 3162371) (lf 3162371)) (lf 8264961085922410414108)) (node (node (lf 12819095703) (lf 954875278302806092) (lf 12819095703) (lf 12819095703)) (node (lf 1663051) (lf 630578717843881992) (lf 1663051) (lf 1663051)) (lf 3326251) (lf 94562832302124))) (node (node (node (lf 221195) (lf 918833288486420532) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 1103469878763061256) (lf 1417261) (lf 1417261)) (node (lf 1558295504352788506) (lf 666609713886167052) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3383707)) (node (node (lf 3422740499) (lf 100063612059702) (lf 3422740499) (lf 3422740499)) (node (lf 34638307581975) (lf 134702523662358) (lf 34638307581975) (lf 34638307581975)) (node (lf 69826438324303) (lf 909808493555744788) (lf 69826438324303) (lf 69826438324303)) (lf 981902375571374166)) (node (node (lf 120407194820755) (lf 918839883811356736) (lf 120407194820755) (lf 120407194820755)) (node (lf 869299194305118368) (lf 138000118186026) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 3260681) (lf 101165807566880) (lf 3260681) (lf 3260681)) (lf 7527136358968959959068)) (node (node (lf 123708011454623) (lf 112158642585676) (lf 123708011454623) (lf 123708011454623)) (node (lf 42336231399437) (lf 666607519023661064) (lf 42336231399437) (lf 42336231399437)) (lf 3440955) (lf 94566456295468))))) (node (node (node (node (node (lf 548869) (lf 954857686116761644) (lf 548869) (lf 548869)) (node (lf 15101075617) (lf 8265123246295321624660) (lf 15101075617) (lf 15101075617)) (node (lf 112713566560397) (lf 6272568599774962565128) (lf 112713566560397) (lf 112713566560397)) (lf 3375425)) (node (node (lf 1400971) (lf 954862085505450036) (lf 1400971) (lf 1400971)) (node (lf 3020251173) (lf 1130496974085505032) (lf 3020251173) (lf 3020251173)) (node (lf 9224362949183415074970) (lf 7453151215494289850380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 117656804573195)) (node (node (lf 10403111059) (lf 954868679756480570) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 1103490770423824406) (lf 105015777091735) (lf 105015777091735)) (node (lf 974931) (lf 7453367392674450538516) (lf 974931) (lf 974931)) (lf 119853881704455)) (node (node (lf 981871590588432522) (lf 954868682172563520) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 1130514568553513002) (lf 4765294659) (lf 4765294659)) (node (lf 3244301) (lf 891813892027105312) (lf 3244301) (lf 3244301)) (lf 864776898818342940))) (node (node (node (lf 1335431) (lf 94565114347564) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 981902373625217110) (lf 55528894275589) (lf 55528894275589)) (node (lf 1843407) (lf 7231844327605877866504) (lf 1843407) (lf 1843407)) (lf 3244363)) (node (node (lf 7527046280383705464964) (lf 98964100431924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 1130485979237498892) (lf 3288719399) (lf 3288719399)) (node (lf 8523620431) (lf 828750301761896460) (lf 8523620431) (lf 8523620431)) (lf 963864887586111532)) (node (node (lf 12147925125) (lf 963882476215304250) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 137999044952090) (lf 12953526453) (lf 12953526453)) (node (lf 1859795) (lf 738672805482364950) (lf 1859795) (lf 1859795)) (lf 9329115242)) (node (node (lf 88521223348365) (lf 105561572851776) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 138001998348358) (lf 55531042086981) (lf 55531042086981)) (node (lf 3293463) (lf 101166210727974) (lf 3293463) (lf 3293463)) (lf 963856089278496796))) (node (node (node (lf 4630683653) (lf 864790088797077556) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 119855223963738) (lf 12282290339) (lf 12282290339)) (node (lf 14698569923) (lf 7305676339897124077576) (lf 14698569923) (lf 14698569923)) (lf 3490145)) (node (node (lf 1302667) (lf 864791190724673590) (lf 1302667) (lf 1302667)) (node (lf 1369129474381430828) (lf 1130514566540247052) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7181459523) (lf 828744804740546580) (lf 7181459523) (lf 7181459523)) (lf 98963160465415)) (node (node (lf 10805764245) (lf 119853479051322) (lf 10805764245) (lf 10805764245)) (node (lf 1564735) (lf 1130494776941264932) (lf 1564735) (lf 1564735)) (node (lf 25233924214) (lf 7453367393773962166294) (lf 25233924214) (lf 25233924214)) (lf 8043591149838238384156)) (node (node (lf 2080595991) (lf 119853479051336) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 134703462858822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3277089) (lf 85770363551772))) (node (node (node (lf 1122439) (lf 963869282075738164) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 8456700004) (lf 58827831877675) (lf 58827831877675)) (node (lf 16577650887) (lf 855758703373565960) (lf 16577650887) (lf 16577650887)) (lf 3375481)) (node (node (lf 3288604689) (lf 963870384271835190) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 1130514567077117972) (lf 1482805) (lf 1482805)) (node (lf 61030076801067) (lf 828753600833699860) (lf 61030076801067) (lf 61030076801067)) (lf 112159246352456)) (node (node (lf 828750302433935496) (lf 8456699962) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 864796144030826654) (lf 137999849750566) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 3252619) (lf 6125057710773940551712) (lf 3252619) (lf 3252619)) (lf 864776894657544220)) (node (node (lf 35736342732817) (lf 963882478899740748) (lf 35736342732817) (lf 35736342732817)) (node (lf 99740291179273090748661770) (lf 5534689829625983565832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3309873) (lf 94566456180780)))) (node (node (node (node (lf 286731) (lf 963864885371519020) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 981901275455766612) (lf 2885984291) (lf 2885984291)) (node (lf 990904631520952460) (lf 7305586267904576503816) (lf 990904631520952460) (lf 990904631520952460)) (lf 3547567)) (node (node (lf 80999653353768227677749252) (lf 981883681524891700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 138001058430984) (lf 3020201997) (lf 3020201997)) (node (lf 14832853149) (lf 6124994649384040972300) (lf 14832853149) (lf 14832853149)) (lf 954848891969896476)) (node (node (lf 1220629) (lf 105560230330426) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 137998776516630) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679987) (lf 909808495971876884) (lf 679987) (lf 679987)) (lf 119856096591962)) (node (node (lf 15944730714125) (lf 981890278594658368) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 138001460478000) (lf 13624713411) (lf 13624713411)) (node (lf 3211535) (lf 828753601907441700) (lf 3211535) (lf 3211535)) (lf 85768618442780))) (node (node (node (lf 1597587) (lf 94566456541228) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 1008923972329013334) (lf 99517413499043) (lf 99517413499043)) (node (lf 123159128408208) (lf 6272631650169745866760) (lf 123159128408208) (lf 123159128408208)) (lf 3375445)) (node (node (lf 253969) (lf 100060390441014) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 1103472078054785036) (lf 4228243499) (lf 4228243499)) (node (lf 8523538511) (lf 828752500785184780) (lf 8523538511) (lf 8523538511)) (lf 94567060504620)) (node (node (lf 117110136283269) (lf 112157300195386) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576050203) (lf 1130496975696117792) (lf 34638576050203) (lf 34638576050203)) (node (lf 2007221) (lf 7231871356900223533078) (lf 2007221) (lf 2007221)) (lf 7895981168451274506268)) (node (node (lf 121506572181645) (lf 112158239719496) (lf 121506572181645) (lf 121506572181645)) (node (lf 116561924366530) (lf 16845832302) (lf 116561924366530) (lf 116561924366530)) (node (lf 3244315) (lf 882806693443436586) (lf 3244315) (lf 3244315)) (lf 981870487788011548))) (node (node (node (lf 10000375941) (lf 1008905279020417076) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 119855224012890) (lf 11208532105) (lf 11208532105)) (node (lf 186922681647172) (lf 882780298319101960) (lf 186922681647172) (lf 186922681647172)) (lf 3457383)) (node (node (lf 1433735) (lf 1008906378532159542) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 1103469879568367636) (lf 3691421747) (lf 3691421747)) (node (lf 6778560549) (lf 675621315348185108) (lf 6778560549) (lf 6778560549)) (lf 100064014286859)) (node (node (lf 12416458903) (lf 119855223881786) (lf 12416458903) (lf 12416458903)) (node (lf 69823350956087) (lf 137999715532836) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056381) (lf 828750302701420570) (lf 2056381) (lf 2056381)) (lf 810733701947621404)) (node (node (lf 253975) (lf 123153758814280) (lf 253975) (lf 253975)) (node (lf 113263053914246) (lf 5460866824533992112136) (lf 113263053914246) (lf 113263053914246)) (lf 3227943) (lf 810742499382820908))) (node (node (node (lf 1122313) (lf 98964502806580) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1130480481410842632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761493) (lf 909801898902110216) (lf 1761493) (lf 1761493)) (lf 3473785)) (node (node (lf 1187977) (lf 981884782781349942) (lf 1187977) (lf 1187977)) (node (lf 169328347742228) (lf 1103469879702585366) (lf 169328347742228) (lf 169328347742228)) (node (lf 876589) (lf 747678909386244116) (lf 876589) (lf 876589)) (lf 9060565064)) (node (node (lf 50031738740763) (lf 981890277923422272) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 1130511269750145062) (lf 175926223028272) (lf 175926223028272)) (node (lf 3449251) (lf 7231862355198526914592) (lf 3449251) (lf 3449251)) (lf 981870486714007580)) (node (node (lf 10625612834976808796176) (lf 1008918473428697164) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8043708269824413548682) (lf 6124985639985762959368) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3506485) (lf 864785693166534700)))) (node (node (node (node (lf 548899) (lf 981879283881033772) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 1008922873220038740) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 828747002958528520) (lf 7449731147) (lf 7449731147)) (lf 3227975)) (node (node (lf 95118293082253) (lf 1008905279289163828) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 1130512367248523272) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832804045) (lf 7305586270103599759372) (lf 14832804045) (lf 14832804045)) (lf 85769020735495)) (node (node (lf 10182836931262867980292) (lf 116553870278714) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 1130496975293464602) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2007251) (lf 6051252714582900473878) (lf 2007251) (lf 2007251)) (lf 9329000548)) (node (node (lf 1279038238836817932) (lf 1008911876358930496) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8338874188302428700867) (lf 138001997414448) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 3326223) (lf 101166076002340) (lf 3326223) (lf 3326223)) (lf 918820093004709916))) (node (node (node (lf 872488965) (lf 819754092120686644) (lf 872488965) (lf 872488965)) (node (lf 810742502000967812) (lf 117656200708182) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 6107619411) (lf 747672308155727880) (lf 6107619411) (lf 6107619411)) (lf 3539285)) (node (node (lf 647199) (lf 1008906378532044854) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1130496974353940492) (lf 7449600047) (lf 7449600047)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (lf 94565113888779)) (node (node (lf 10256777031044682629126) (lf 116555346772026) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1414162721943142426) (lf 138001058627616) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8121147447) (lf 101165136478230) (lf 8121147447) (lf 8121147447)) (lf 774704904660156444)) (node (node (lf 8117414157133615939724) (lf 116555346772040) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 116561924366468) (lf 138001460871230) (lf 116561924366468) (lf 116561924366468)) (node (lf 3375389) (lf 108863999754288) (lf 3375389) (lf 3375389)) (lf 1008892085552283676))) (node (node (node (lf 13221666949) (lf 98964502691892) (lf 13221666949) (lf 13221666949)) (node (lf 1368201) (lf 123153758847072) (lf 1368201) (lf 1368201)) (node (lf 14295916741) (lf 855785093397463048) (lf 14295916741) (lf 14295916741)) (lf 3309935)) (node (node (lf 1695919) (lf 918834386253217846) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 1130496974890811412) (lf 3959873587) (lf 3959873587)) (node (lf 13208400242012121219110) (lf 6272613642368306118676) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 7114014727)) (node (node (lf 1515671) (lf 123153758814266) (lf 1515671) (lf 1515671)) (node (lf 96114251527134608588390430) (lf 1103489671851704356) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 137455329837244) (lf 828753601236353050) (lf 137455329837244) (lf 137455329837244)) (lf 7084369465202851627036)) (node (node (lf 12819112095) (lf 8053932104) (lf 12819112095) (lf 12819112095)) (node (lf 1477220814650114056) (lf 6051162634893771505672) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3195179) (lf 819749697295401004))) (node (node (node (lf 1188989885118226438) (lf 8265060178308352278580) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 95669055742090) (lf 1130485978969063432) (lf 95669055742090) (lf 95669055742090)) (node (lf 1794139) (lf 6051198665889813790732) (lf 1794139) (lf 1794139)) (lf 3219847)) (node (node (lf 1812111379) (lf 100062672486454) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 1130496975025029142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69826438324327) (lf 101165002260500) (lf 69826438324327) (lf 69826438324327)) (lf 112158642372615)) (node (node (lf 85232590957989897477251082) (lf 7822338327135587500096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691421857) (lf 134701315375142) (lf 106115691421857) (lf 106115691421857)) (node (lf 3178761) (lf 7231871362397781671968) (lf 3178761) (lf 3178761)) (lf 85769960505372)) (node (node (lf 106113677910173) (lf 112158239916108) (lf 106113677910173) (lf 106113677910173)) (node (lf 981897982089117834) (lf 7231790284410349322248) (lf 981897982089117834) (lf 981897982089117834)) (lf 3522871) (lf 981879282807144492)))) (node (node (node (node (lf 1204357) (lf 1008900881376870444) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 116556286476372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695947) (lf 6125039683181291503624) (lf 1695947) (lf 1695947)) (lf 3457353)) (node (node (lf 112711552835717) (lf 98962892423220) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 137997836992520) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510305359) (lf 7305604284502109274124) (lf 6510305359) (lf 6510305359)) (lf 918828891312324652)) (node (node (lf 117108525670547) (lf 6711476282) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 1130511268944838682) (lf 12953526455) (lf 12953526455)) (node (lf 2023603) (lf 7010483406417541988374) (lf 2023603) (lf 2023603)) (lf 9329164388)) (node (node (lf 103914654638235) (lf 105561170149440) (lf 103914654638235) (lf 103914654638235)) (node (lf 46734412161093) (lf 138001461477438) (lf 46734412161093) (lf 46734412161093)) (node (lf 3162391) (lf 891803990382477350) (lf 3162391) (lf 3162391)) (lf 954848890023739420))) (node (node (node (lf 1409392645) (lf 819754094939258932) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 1008926170412744794) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295916691) (lf 7305658325498614562824) (lf 14295916691) (lf 14295916691)) (lf 3244383)) (node (node (lf 1187975) (lf 100064014319670) (lf 1187975) (lf 1187975)) (node (lf 104465350082726) (lf 138001058463756) (lf 104465350082726) (lf 104465350082726)) (node (lf 1843361) (lf 7305766414088694906892) (lf 1843361) (lf 1843361)) (lf 94567329153068)) (node (node (lf 12282159251) (lf 117654455763002) (lf 12282159251) (lf 12282159251)) (node (lf 12685058221) (lf 1130512368859136032) (lf 12685058221) (lf 12685058221)) (node (lf 7986798647) (lf 891813891356016662) (lf 7986798647) (lf 7986798647)) (lf 810733698726395932)) (node (node (lf 2214846491) (lf 117654589980744) (lf 2214846491) (lf 2214846491)) (node (lf 47834058006599) (lf 134703328641092) (lf 47834058006599) (lf 47834058006599)) (node (lf 3522845) (lf 107764488454212) (lf 3522845) (lf 3522845)) (lf 85769960849436))) (node (node (node (lf 73735) (lf 864790091213045812) (lf 73735) (lf 73735)) (node (lf 1515657) (lf 7114375268) (lf 1515657) (lf 1515657)) (node (lf 5839151175) (lf 101164197462024) (lf 5839151175) (lf 5839151175)) (lf 3391859)) (node (node (lf 2214731789) (lf 954863183674900534) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 138001058529300) (lf 12148170915) (lf 12148170915)) (node (lf 7449960491) (lf 7453205263087864905748) (lf 7449960491) (lf 7449960491)) (lf 9329164346)) (node (node (lf 1220745) (lf 8456536122) (lf 1220745) (lf 1220745)) (node (lf 864796144030826654) (lf 1130514568150859812) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 3187075) (lf 891813891624452122) (lf 3187075) (lf 3187075)) (lf 819740900799725596)) (node (node (lf 855771900802187414) (lf 954875279242330188) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 58829979623499) (lf 828739306377019400) (lf 58829979623499) (lf 58829979623499)) (lf 3178801) (lf 981879282807029804))) (node (node (node (lf 352267) (lf 8043735278220454035508) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1130491476527284232) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510733373595) (lf 828743704692031500) (lf 121510733373595) (lf 121510733373595)) (lf 3408255)) (node (node (lf 5570224147) (lf 100064014712886) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 138001058545686) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69826438324271) (lf 81371242823700) (lf 69826438324271) (lf 69826438324271)) (lf 117657073123414)) (node (node (lf 711654513434574986) (lf 918839884214009920) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624304800) (lf 138001058709546) (lf 106115624304800) (lf 106115624304800)) (node (lf 3293449) (lf 882793492458635296) (lf 3293449) (lf 3293449)) (lf 8043645193033766928412)) (node (node (lf 12953329821) (lf 112158239965260) (lf 12953329821) (lf 12953329821)) (node (lf 5167996941) (lf 5682272789415183171592) (lf 5167996941) (lf 5167996941)) (lf 3522875) (lf 918828888695078956))))))
set_option maxRecDepth 524288 in
private def p26477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39e454f80e500be17945a2829317120a9413e85250a3615dc2ef8071028e0b1401c836b15d60d940ad82bd062539d60ce8e60902317945a2881106c1051e02f81471c8b01c401c8aea8bcb179473c8a9e8bcb39cc1b18293171239d415e8b79173a0a9472185e506c1390e7398363173a0a4c5c48211054a0bec7218e449cf309645d74df5858a37d411f4e778cea172a73ac1e10a9e0da41b2831f070539ce73783629ce319dc2d64e6f8a9e0a741508087057639a2736c3630a9e02f406180ed053a39ae1508e69842e09ea314c6750c2515a633b858e801705d42d685b10ac615a42c786290176002c1f2436386c62eba733c5b10caa18a2732c5c103e1398e0f780bb1c7a1702730c54b1cbb02140c14e379c6e06340418ac89cab153c41ac38306c10d8e41a8e3b06c62e72724c55f0aee01c271dc1d706f20d921b1ce4d17120d8c13f8b6105022b240288083054a20d42a58b451c92096454f8e550312028c0608e3103060bec1838305164e2c3c5bc80fb042238ea72ac05f01ce3924152807f1caa07740ed8b0f164e38cc72dc0fb017616342c785910abe158c2b385c10b5a168c0f88175093a04da72ac2a506ca17961b585e49c9f076c712483586c639345c480c301920a8c5ce827f05022d8456480510146062441a836106d60de45a285e581ce39240f785c70ad217941664835818603247268b8906c62e7413f8b6105022b2402880a3057a2de410882a305f60c1c5878259153e390c5a2819d034e20d2721c063047e172c2af857701ca392471d800300e138ee03181351baf08fc6e7c5a50caa174241acb2701f6071c0318aeb04b22a7c01c80e5101704d403887318b3e1cbe33a85768d7b170c2bac6770b350d8e397836106c6152c2ba881b0d7a1cbc7218e4d17120d1c5878e5b0a7620642ad8dd31b9d1af62a586ab1c86148c28d80c103ba076c0eb8b0f164e03ec3988bcd1bf61af2397c36b1c9a2e242a585750fbe205c13486a91c8601fc5ce8e3b168a38cc71f80e502c62a7a35ecbc908d6118c40545759c8639345c4807f0e5e1af43f3883304d215d41b58b9d1c762d14408c379175d15d61b083631c9a2e24397881106ca0af41b088330fce390c2ba85250a362c3c1898e5b063610dc41a87cf0a6a373c1688dd70cce19f432e48118a96148c28d81dd03b62c3c593847b179a37ec5e4846b08c62042726c0871c991cbe03f8e4f06d639543978e431c6639741b482fb060e0c2c5bc806304220ab411f85cf0ace164405d854f173a0e0c072814d153d3976719854b0192035c15182bd1c822de45ce8b2700c638fc23d80e11cba2f3272fc40507e5393e7278e549cbb0fcc2028ac89cb7396c716c0f301f638b272acb0f00c21cbc721854b1c6612b472a808108f62c9c04281871c9a03cc5c48e5b06d639741b4831f175d3976042854b0306390c1518b9d1c7638fc5a280e1033a2b2272dc06106c20d9417d82a3057a04f45bc8e598b4e084411f8e578ada174a72ac4ad0aea152c291851b179a37ec23584eb101d1cbe2a7854d0a96148c28d80c1018e03540ee81db03ae2c9c5a284ad08f638dc5e68dfb07e611ac3978405036d394e6fd846a9ca3174c05d856d0b29393e1b183609c83152c7204e4d857609da721ce49168a390c59381c7161e2ebc725c30706f20d82721ce49168a06f405980af0a9602140c1819b031206745758ac9007e023c2c285630bc206f405a80af1c860d941b582c5173939260de854b037e07045938b0f010a3902723c211047d390e0de80c91c8539161b18b0e9c87152c0e781cb161e2c9c720c107030d38fe16280bb0bbe38f633a858c9c77039c71cc2c50bbe157c2c68e3301751cc65938b451c6e38cc03e854f0a9a152c23d873102ea06dc0da85b1009e029c2b483f90c520f941c4840b178138de0c4818b031a2bac5648e35809e028a719c54b083210545e48dfb179938c606080c306d138be1c183649c5b2c9c712c54b1bab02140c3467b8a6237522bac347105620a4298855b0cf615d43338e248bef0c145d74363860e2eba1b0c36301a60d822b9c5730bed38ae1758e0b9c1617e2714c4511c4f18d42a385718ae219c2712ce111055388e0a183129c4314cc2a14e1f82da064a70ec63505a215c42f782ea9c0b38142fc4e1b85d6386633485eb8cf217aa70ac52f1c2915be335856f0c160dba70bc43308a1385616e82f49c27143c1754e118a62151a303c5750c0d383e1b883010c0e17ce33e85f29c1b07ac1b845ed8bda0dc42b7860a9c1719f42f44e09859e0baa703c48d0aad18ce33686328c7719f431d4e058cfa199a31cc67d0c71380e33685ec9c0300b401784c884e70aec1394dff8a7a0d3c17f4dfd8866113a148c217052209ca6f2c3911bc937ee044842307220fda6fcc52f064a0ce41794df7859237d62e586750bbd37ce19d85569be319542d24def80da108c1e74ded819603440194deb80da108c1e64de9817e03341044de781a60822117c11b045e00ca6f2c08908460fba25ec4bd0aad378e23d8a9a9bbf02241c78dde9bc31084036838d079d377e200841f07dd377621083cc9bb70d0c2ab4dd9843209ca325c6790c95375e26185109bab15142ad8dd38cce374633e867a9b9f14d42a34dcd8a6e151a6e5c43d087e00ca6e4c2d706920cc26e3c3c307a9) (q (ReplayFast.packedGroup 6 0x2b45b382b500c62bec7208ea916fa084474c8a8b01c62ccc73a8e81163208fc2f3c0fb0bce174274cc25f1719390635f80af0156051c75080ad16ce0ad40eb8e99106b153c292851b062620d235fc1471d4202b45b382b50d7e06f40ee81db03ae2c6403e8ea28d7f0af404180ad16ce051c7538ea916fa3ab406780d70d7e390475246bf84223a8415a80630a960e5c58c8eaf0482134c5cb8dfb0d7e2e6405d84e90b1e158c312847b07d60e141e74eaf872e2c6475082b500c63aae75585ce9d5b02b45b38147057a3aa45be821101063a9c75082b500c6149428d836506d20c7c17d8313047e0e5c2e78b191d57159c2c881cb01753aa6041854f0a4a146c15d827705260d941b4831f06260e0c0a682609d4f01f403f8b1916fa389415d802d04f53a9675082b500c602ec2c885670b9e3a747408ea3971a3a6612d825f1d313a76031823f1c8e082c5be82bb04f53a0617d8e9d06c139060418e411d020c1673a8b32857b051c75080ad16ce0ad40318e6f1576393403d8b7d057a3a8c18280bb0d7e073c57d4e41837e070458c8e4115f53a8e108807b056a018c2a5858f0b22158c2b385d70b9e09042698b971bf62e64274826f050a2d3c12d8b8c857b0af41b08abb01be2ccc74ec37917190af60568b671cde39345be82111576051c75082b500c60bec11f85cf0ace164415e830580f606f40eb80bb01be2cca15ecb671cde39345be8211056a018c17d823f0b9e159c2c88abb00f63a84292851b060a02ec06f8b331d3a0af2750c54b082e106c74fcb991bf62e5a74ecabb00f6107405d80dd029a2a2a721c41d083e10845cc8b9709d20e2c23d83ea860b0c1435fc39703962c621cbc0851c810c16292851b057b0c8c18940ad828e0af40568e6f1c860c140de836506d20c7c1858b8d0a9e0e0c1b581bd015e0ac403f806b157e0a0435882c50bbe17842af85630baa1614078839701b239840cd841f0312023c002803f04de13a45734305828e390c0568e6f1c9a0af4035830503ae38ec1b2836906162e3455f836b05023a5c20886b101e20362358c6bf0d7213dc35843058a9e0c141c1836106162e34158807f157e0a040708aff083a018474dc0bb0b1a157c2ef82c8860b0ac403f8e6f1c9a0af4126830504a60d841b4836b03ba107474c8e97155a2a9c5588e7914dd3a665998b4f151639e457d4e9780fe0a0407080089c8702b47378e4d057a051c5bf83051c860da274ac5a302693a4e07980fb1c9e2c5a748cb231bf62c92747c071000604d2746c5851d1719dc2f04e8981123a1e20f80d89d0b39f405d4811902202ea741c6650b4539f62d186650b2120462c985e79be204d2056c251015914862b685e6872f072c0e78aec800f001c1e340098556152c1628e3f0bbe002403080650abe2bdc58485d51bf609bc2748b0a81d701f403f8b16815b0af40418df500d6051c2a785250a460a6440880ad06ca0da41b58305061603ac1c180d91cea069c0868e7d16fe2bfc5c68b1b0562071c03e84110106148c29080611c7e0394547804b083e10840538ded08160e5a740cb19038e2bea73fcb17038e2bda73ecb8d1c6b39f45a941a78106069c71a4e7d84fe2dfa569c6750b3d02b62a782bd010637d414c8147018206f40ee81db03ae390c03f82b1015a2d3c5798b131656039c20e8e5b010606240c580a3009e2b4a056c147057a020c6fa8e43056201fc0eb81dd037a02b45998afb083a39e473e8a8a9cb7018472d4e7d84a62e3273cc0610076038c736c0711c7b02ec5acce3d0aed02b60a382bd010637d44088e43041e075c0ed81dd037a03542a7829900d609fc0568305049502b673680830a9602b40738b591cbe2d02739c463027939b6158807f1cda177c2af858d15fe018420e80ba9cdb0ac41644e4383ae076c0ee81bd16fa2c5c57b8b2f055601f4030841d01ce02ec2c6855f0bbe2dfc15583051c5b0d841b582cc8b6319542d84b59856201fc2a5841709d2205c13785d70ac6163c05d80e708f62c42408c54f057a091c1b0836903ae09541c140eb8a9e03040758e2e86c72d6454083d316b9051e2a783631ce6020c0a38811057a0a646fac21904f520460a38b6116f20834031836304fa153c40880af016a06f45ce829905760da41b282fb06d637d2408cb9d028e2d845bc820d1ce6020c1b1827d0a9e0a6415d827b005a393c593807d1c6617dc0738b451c762eba2fbc2a700c602ec71f859106d6159c1b085cf05f608fa0a3ce7306c609f41498b89173a01fc1528147037a07740eb8b0f168a38cc03080e7017616442b385cf0bee2de471f872f9c8e0dac17d83608bef051c0de8e7306c60a4c5c4807f173a0a9471981dd161e01840eb8b4501ce02ec2c6855f0bbe09f4162836b0bee0d820a3ce7306c62e741498b89054a01fc13e814703123984593872f057a0da41b2830b06d62c3c1278061038e2a7c0728e388e5f2ebc397816516891cbe7398363173a39e454f80e505262e245bc821100c6051c0c48e61164e01447368083014a0a9403f827d1c860d841b582c50bbe157c20584050aba17545e08bcd04da00f41c4816b0031179639785ca828f39cc2f28b451cea2c9c40882fb1cf22a7c02f8363173a0a4c5c482a5028e157c2cf85cb1c8e2de41858b0f1c5a39ee0e38134828f20447398363173a) (ReplayFast.packedGroup 6 0xaac5bf8e97157e39d458d80fb08f627ec0728163151d27ee10880630bee02ec13e827f0b1e2d4c2b180510b5a028c0c4817492c309fc55847e3815a1f8c5b5482f807201c23f1c0ad0fc62cb4416c379103f0c8c1b0481b9c3615123f1c147015a02ac0468af5082e020439bc2ab0e43070412f825b150a39e45a344f981ce3a6a163c5250a36075c71d831306d102360568737011905265ba84d3178902360ee8397028e02ac15580ad0a9603ac04682c702922dd4044816f1cbe107c6ef8ab307e62dbc140804307f20b247468092834f19dc2c2416f81c2397c5594149828e02b40ee839702920b1c383808d01d602ac2a5816f1bf61c8413f8b5f04b62eaa0b7c14709a6084403180ab05562f143f181a7028e134c055854b09f213dc72f8e6f158a206c3f380e102de17da3f1c14709a602ac1408e5f15891c1e2a58b15164a134c6fd8b22858f07741cb8149015a051c1638b1509a62c8c03487e2858f051c04684e903ba0e5c07580ab015a0b1c20b80690556072c23d870716e61f8e2108e808e0f152c383838b07d618942b1858f0176039c0728b2d029a2a12163c147011a07741cb80eb01560a0c108806309d20aac0d3c26f0baa175c2af85630bbe173472382fb06c20dac163408d83ba0e5c0758149028e02ac15580ad0a962d8c58b806309a62e146fd87e3170e105c0e5847b017616342c785910abe158c2b385df0b5a18942e781a7011a08fc40ac2fb1c59023613e854b09a62e146fd8b87082e004c00b820d02ea0fac1f28b4b031213dc046870f156e03b40f1c0510145069e031841705563a6a0a4c1dd072e051c05582ab015a152c0f18dfb034e1cdc5b18b17170e107404087e300c6072c0a480bb1c7e16441b5856706c2173c17d82428fc7039c0728b2f029a2a1a0a4c1dd08f6072c0408063072e09f43f180bb01b603940708a87156e052475647e384fa0204031858f0b22158c2b385ad0c4a173c121824105f6004c00b8e3106d205d41f280c903120fe404680a9156d1cde04382bb04ee3a740ee854f04ba097c14c814d057638ba0d3c1dd03c60e5c0a380ab055602b40d3872109d21f0c39b8b148f8701fc0318211057a09bc3d6c5cd0cee175a39bc147015a02ac0f181dd034e1c84274854b08f62922390c07f03ba152c6fd8397164a2dd40e58211083a17dc07380e51682053454d426b84060e0a0d3c3970556069c20b84e90a06194c2b385cf04d51ac603182bc84d7152c3908a49057a11ec58a41a7850209fc13e807f0a9637ec1558ac716ea2d7c03182bd00a210742e685cf0ac6159c2d685910ca6140c13380830a9637ec1cb8b25055603b40518189083a072c05d817301ce03dc5a081a715cd078e05587ad0506078c3d6807f015a390c0ee8397028e02ac155826b162a084415e85cd0ac6175c13784e91cbe2c92135c7ad04d6078c0568e43028e02ac72f854f04c60a64155854b04ba1ac427489611492297c0b687c3014213c44fd46b196ea2a6c15e80e51bed09ae0f187ad00fe02b40ee83970156051c2a588150fc620b4417826b09d213f472f8b75164a05bc0b685f70e6e03940a48de283c71eb403f80ad1c8607741cb814701560aac2a7854d0a9639bc0a881b7083a3a9414080e1102a1f8c4168e410e6e09ac06b816d0d622c54588881f03c617da752c07f15662aa455682bd01ce06fc72846b18a961ac440a87e3105a1cdc274842902da0fcc5924e418556152c40a8e410fc51eb60568e4303ba0e5c0a380ab0556152c7588e9d16c62e14543841b01ca3a9455b80371d560f4c5c18ddf170e054455b8b1701d6153c2a6854b036e2cbc0c68eb30f860f7c3d64eb3837e063405d80911d4f163433a85829d4b3a9475880ad1d3a2a1c5c280831d4e0f4c5c180ed0816014c0534ea581563ac40568e9d150e03940a38b8508362d8c72181dd072e0aac2a7854d1cde0a640418ea700a20f4c5c180ed08163a941db80a501ae116421784bf03693a7604382bb04ee3a747374eb183ba153c75882bb06ca0da4183814d07053ac60568e4303ba0e5c0a380ab0556153c5b180ef0292097414c8b4b041a09042e5855f0bbe3ab455b8eaf81c20a241644ead8106012c05141498a9e15340a6814903693aae01b800700ea09042bb80170abe184c1e34e5f883e397a754c41708362f12003c5cb0ba6157c2b685770c36001a753c0ad1d3a390c0a380ab05562d8c5c28a870836039475280d71cbe2e1c1c583c70c26186c2af856d0aee174c03a800504813a960ee8397162e03ac1b482fb1d56090a751c5671d43164405d4e9d8106077415d827706d20a4c18382609d3302ec2c685910abe159c2bb8617000f001c03a4e558cca185a720c1dd072e0d941b4836b05f60b342ef855f0b1a172c05d82431c81392e29082c89c87018c0328b729c8305bc58a46bf841609ea15ec211048102ae056814716ce0af435f80ab01b639040ee8ea916fa392c12f804b042207741cb8b1901060ad472a85cd0ac6390a72ac2b51d3a0bec0a68e549c972d9c0ee8ea916fa08441cb8b1900d2036c0558083056a018c54580e31666392c13080511c86158c2e68e9d04820bec2698369172e035c740c46907a1390e0418ea10bae18947218e5f173213a423d826f07d209f41fc80a69cbf020c2a58e5e9c831afc05782bd028e))) (q (ReplayFast.packedGroup 6 0xdec188890f11760d3c5cf437d833a023458e8965065b1564593419d811a0cb45c7859b065a2c741cb8b0104fa14545c0826506fa17e433e85e904fe0a0456081a115c203d40ce85d185a20ba22cdc32d06fa17e433e85e904fa0b5c2cd808d0a2a2e042e88b6d173e1cb6126872d16a91746046827d0a2a2e042e8872d84fe2e3a28ac0850a2917465cf808504fa2d54174825915222e3c2e88ac105022e0410b82788ba3039473f83971602068457080f506f2393c740459b865a2c7440f8b1a865b153c1a3832d06a60d244d3855f86560dea28ac27904ee00b40698e24865b0cb41a3837d0bf219f4333854f0a4a146c2e8834d0a2a157c1cb8eaa8abf09f458b855f010e166a2e8c32d068e09f43968e97072e2c5c2af859b841609e228ac515063e269c70889a48a2b23fc70888fc86fb149428d859b068e0cb419b82d905ae0b442af83971d2e0d342e8837d049a39cc18b88c886fb0e5c042854f0a2a152c292851b06222324420837d05ea074c08081868ba3149428d85d11ce637e418888408ba3153c28a852510c2232418d82f28abf09f42a58b17010e09e413b80210062085c10c80c301ae0a8c1fb8b13162a2c645938b250512018c11f8081082e2aa42e980a70c860fe431583e70712102c58f432d84ca0cb455f8eb9069a174458d8e8b049a29ec58a8b1900be0394723855f0b953ae647f8e9d86462c6a55fc32d06a60d244d3832b16350cb619683471d3a0d4c1a489a71d720cac55f4ebb84c639d42b68abb050a2d3a55fc54f06fa074c73a8abf050a2d4a75cc54f06f608841928a6b11523ade1748eb18be2183c3398dcc9d3b0e5c19683470a4a146c74b834d1d3a0884758824d062e232473988fd05d23ad6298882c9d630e5c2a785250a363aaa74ec3970a9e149428d8e9d1d570c441bd88c89d3b149474e831b1bf2232274ec3971d2e3a7442088fd0a6238b411288f69d4b074c73a4e9d8a4a146c7494e978a4a146c47f83111d27095418b459b86660cd416d82d705a209940cec59b011a0672745c2590ba32c6413f8b12833b09f458e8a911d162b041cb8b0101d23ab40ce8b39038206845708061026a167c2d286750caa16642e88e811c8e01145b6824f16a9166e0468b1d1d262ce40e98e75158203742cd4e9381c6166a1cbc1d9072d166e73f805f04fa01c42bc86770b363a045608e8b85022e3a740c0850a96068457081170312060c0c280c1003e028a0d0c0850a96068273fc0850a9600dc01c8ac115c2068608081a1030939ce18f8325108139be16b83530665393e2cd86770af1390e58b84e9164939066f18a7a9c1701845c28e93039e39ca0b7c419082a05ba183c1dd060e0da2566c0e91d5925864b08acd1546062c5544acd83220634566496195a22c440c78aac8a030b44705424580c6164c2e880bb0a0209122b4c26f017615a42eb456d8ada258455b4e3b8a962e1c6fd8b849c37152c1f9872f07f200dc048424380c6391c12184d317091cde33285ce8e4303940708a6e8adb0a241408b4a8acf17142b1c6650af50de6031882e82df2dd46fd8b728157018405d8e7d0279023605681470a9602ac155808d0ac615b45ba8af502de02246fd806116e6106c7208e1b16c601fc1bc836105f61c845968e3b01ae0fdc0178e4f162a071c07d80bb0b22159c2d18e728e4301fc20d873686f315b4056856316ea051c055808d1c82386c5b1807f0a9637ec5b9841b15ea0aac1bc8721165939062a58dfb16e6106c57a806102de0aac292851b062620d41b082c706d60aec0e78b6300fe38c605d8ba78b1a157e2af85df059915b6046814701560aac056854b0a4a146c031881f062620d41b082c70192035c15d8e311bf60fdc0178385071e393c5d38b09160a2bdc20d84d3057a174c2b6861b078e0f4c0b18a76974f152c6fd836b16fe2e9c58d841b038e3a5c72f8abe9c63207c2b18baa9c170ba470583329c5f19f42fc4e1b8112152c15d827b00620fdc06a8ab186ca0c7c1b449fb8ace15ec03846538b9e159c32985028fc703541b4472f8a9602246fd83f3080a2b122fbc0e701ca29fa2b1c0ab13f61cbc07380e50ac60de471745638fc617dc108814709d2018c04080ab05560d8417d8e470b9a158c2eb8815850609ba397c1470bee13a470d89fb0fc6105c04080ab055620540de81c1038e1cbc13f82811c62096c5898e75156138c612d8b2a8e5f0844031826f0baa175c2af85630bbe173439782c4903f0cac40f481580c60aac05d858d0b22157c2b385df0b9e20547234e2d85d220b670c85448bef386c4fd8147082e020405582ab0bee39344168b2f1c5a097c5434e2d838239e412d8b4a905b20b44fd4a49949216122fbce1b13f61f8c0318147082e020404680ab0556153c13e8e6f0bee0a6412c8a8701ca3a6c0de81c11cfe39d459745f79cde020c13e8e1b13f61f8c0a384170102023405580ad057609ec163802d0416393c71685f701ce0394717c25f14fd38b60e081c71621386e4fd87e3028e105c040808d015602b470d8af7010e0aec13b827b058e09f4016820b15e2393c0738aed037e17da70dc081055613a4108825f04b629dc57980e504fe09bc52fc5d714933a2c16449fb811a2bfc0e780ad011a20d416382bb0192146c292831306c20dac0eb8e310fc6051c20b80810156) (q (ReplayFast.packedGroup 6 0xabc1528b8e9db7017c7244aad955a068456843638472074c0ed81bd01aa034c063805f0a960d8c7528b6d165a05bc7678b630a2a09ec13e803107ee2dd40408b6706da3b5e1548e3e9d9f08e4309816f03b62db475281bd00be01fc1578e6c8c2700dc01c8ab303422b520b7c54b02dd0d8e76881d303b6017c1b186130cea15dc767803b1dae3b6c59c4ed79d9e00ec1b186130cea15dc75c81d300be3b5c5978edb81c601c276cc2b717113b5e1b186170cca16440e981bd00be01bc03f82af1d1e02ea767c3630c2e19942c881d303b606f402f8ed7049a2d2c5aa8b2b00fe0abc7674ed786c6185c33285911d72074c0ed81bd16fe3b5c03f8ed916a93b5e17d80d3019a3b5a76cc05f055e2cdc767c0e3017539e61b682cc86c70bec2cf80d3019a3b3c73c83631daf0854125436381aa031c02f806f0a962d7c6fd83f716ba0e141c7846306c60f125a5ceb916fe09345a54e7983b60bec76786d11d7239e4769c25516fd1b4606a80d3019a031c2a586d1176939e603f859f03a606f41578e7904aa2cda767ceb90b3e05a40c181d303b606f40408ecf09d22e0459782b716fe093473c8b4a9d9f0bec7678ed2975f2d841268bae9da7034c066824b042a2d82767c0811d72167c0e981db037a2edc5a28b89055e39e22cfc23902d2060c1cb8af51d722bdc2cf82fb1d9e2c2c2748b0e9d9f035406980cd018e152c368c3f70062092a365c3d3078d167e1cb8ecd03b62c0411c8af51d722bdc15781d315e2038c0de805f00fe02ec2c986550c062c3c2ac835706da2bea11cc39703b6167c58082b303a62bc407186d10a4a146c11c831700be153c1bf8afb06da1b2c767459f83a601bc2cf8e8f81c617dc599459f8da206f42cf82b310151afe06980c71c8e08fc35f8b2e9017017c74786430ba608fc009800510153a3e02f857f0b4e3a3a768c41d1c65167e368839703b6149428d8239062e074c0de80c700be152c73f8b3901c601c42bb857b0afa19d433286550b3e17147698135027623bc07984a51da13b562a588ef069a22d2769c5c70b4a06f4063805f0a9604d409d80f3093a3b460c2818903e13b1e05d83570b26195430146d19d8e074c0ed839700be153c5788b0101c60acc1bf8ec506da3b3c36883530dc93b3e1cb81d315e2076c580836d1d9a06f47184e499c921632766c54b082a10645858dfb16113b1e0e981db00be0bf473f8b3901c601c42bb85790cea19dc2c6859f0b0a3b1c765c2a7171d3b1e0ed81d31672038c0de805f0a963b1c57080f5026e118c5d98dfb176a0204764c41501753b1e0ed81d31672038c0de80d5018e017c2a581a102022b040c2807b031202ec20a84191c362ed2762cb8f05fa2bea761ce830b5d176e32185da9cd32d3c5be80871cd13b06593832f17111876302861c9d4f3a9c05d4ebf8b1e02ea752c0e301ba2cb47528ab29d7b03dc07a8b15072e2bd275dcb7d065e2e3a75cc08705713ade70c83729d57159c0f74e9d8ac6161a74bc0fb02693a4e24e8a569d170d341b745fb8cf217ea740c05f01c607040f781351d061712739c6430b153866318860a8573086415c827a9bf3190c2b54df58ab22c3a5acc15108d52afe05d8b5900e515c62b886348c7b19e431e466b9d061762318c66d0cd5181e2ca80ba8bf32c741cb8b00882319e4318419d85a20baa0c1c54b033a02346fc85f9072e181c5c78b0100c22afc59c80e70382060c06980d508222e0413d8df500622db41fb82a71c3110465db841d1d01060e1cb860716022afc59c81c100c22e3c6fc854f0a9a152c0c38183005a00bc08081bb1ce62e045db8e810822105c1fb8bb49d030a9403f84f89ce70e5c58081c101ce01842a5851504f6028406b82a307e638665db8bb50102105c74d4abf9bf2181c5c7854b03a6061c0c18e75005a04040c48ac115c201ec070803f011e16142c186770cea17842ea8abf04f60a8c1644abf958201ec5c78b81054a09bc108820f16da2d541268b9e8daf09ec5c04607872e153c36b8abf0c0e38641bd837f03a639d412d82a0957f37e42a785250a360c5c18882491bea093418f82991c9d1b5e6fc854f0a4a146c1b58e4f06fa0c5c18882491bea1b5a2fcc08d163a2afc739837d86d617e41be89649ce7153c0468b1d157e157c70c4abf957e0234292851b04922aa2727c7e510660d343f84abf811a06747278abf1629393e58e8df90a9e37d47398e4f0fca20cc1a687f1063e0dea727c54f1c9d39ce58e854f0c0e393e14c824d163538662fc890e8c0f181c3f24abf811a153c11c855f157d37e62a7808701060a7435c4abf811a2c7455f8965121e0d3c74e88ba957f023458e85250a3617e4554c323061d27ee0318e47047e1afc58b472d8b9e08fa36bc24d0531181e41983530fad17e62fc834906a6269a2fcc8ff069a23222cdc6070bf10df61a788ba833b06744b285250a3602341be83970b361b5c5c789fb0e5a243a4fdc27d0a2a2df41cb8afb171e166c2a7831f06fe22ec0e98ebb05fa09345b346d78b3609f428a854f0dae243c18f832506fe22ec4b1885303a60b3c73a856d04423ada420ce1905d11b5e2cd839712ca149428d86d70e5b0d3c74988ba8daf0b0c160827d0a2a1b6436b8b810e5a09fc5b68b55042209641388a910bb239fc4fd459b872e25942a785250a36) (ReplayFast.packedGroup 6 0x2edc5c081d502b62c0405d80fb0b1e19dc2eb86250da213a423d83eb002e2052368c1bd02b6152c5da86d11bf60bec5d9846301551b967548bc908262f3236bc58d01751b3e72f8bb48d970db419787da8c273b4411c81331d7203ac0de805f015a185475c82510c25185676e82a91701184e05d8e9b0b1a19d42ef8e79170209fc5aa43c7842207d21b0c54b082a1064748435781a6031c105821106c10b1e05d836d174d056e2a5841508322ed46fd8bb2826704cc0ee815b03bf077c15a82b716d9077e5bc82b3176d056e0ad813303aa077411c81bd01aa034c063805f0a9e152c0ef8b79164e2d145db8e3300fa02ec2c886650b9e0b1c5c4827b0062082c1fb8bcd08f608fc17d81e306fe07da163c239164e01f40de805f1c6602ec2c786770bae16b406a80c1018e152c197821104da09f471b817302ee000c23d8bcd07e60fe475981fd9cbe2b220efc15b026607540ee81bd00be153c2a5841d06fe077c163807d01761644332861703fa0d5c5968b6d16ea2d9c2ac83c68c030db44ca435786ae153c0ee81d506fe034c063854b0416083436b827b1cd215645978b87078f0db423d899486af10740de805f00fa02ec2c886650b9e163433a85df0a9e07740ea837f047e0bec3008559078e0d5c5a0847b03c5180606980c717022e3c13b85e784fa0b221e3c55906ae0db419681e286af01f420e854b132a1cb4196c47b17310b1e2a7813303ba07541bf841d047206f458a8b1d16222c642ac836d0dca1cb20efc13303ba075420e8239037a01fc0ef8b15163a2c4458c836d0e5907f606a80d3018e017c2a583dd07ee00c41c2838f04f62e0c5b181fb1c75077e20e815b037a017c03e80bb0b2219942e786170b1e19dc31285d70b1a19d42c1813303aa077406a80c70a96077c6fd83f307ee0fe41c2838f1cbe07f419682c7158a063470d432d80fa2dbc559803d031a0242163c05f057b134c15e41fd80be2cb459f8b3d03f7134c36541df80fa10740b78b6d0dae2ed423d84e903bd05be2ac832f09be25920adc13303aa3a3a099c133047206f406980c700be2bb457a807d02de3b340ad8af704f600c458782b503f607d40728afa83f7035406684d3079e2c220face510481056e0998b0f02662bd41568ecd02de08e4576807d037a034c02f854b02b62c2c23d84e9149e156458082c715e2038c05d858f0cee175c31281df84de13d41f4415b82de08e4576807d037a0354063805f0a9637ec1fb8b09070a0e3c2698b05007a0f4c1e386150c2e19dc33285610b22006405d80f701c62b2c578815b15fd05be06980c70416084413d8af68267149428d813302de07d4367834705fa0c5c19685e7068e04cc11c81df01f60bf415980d300be07ec19781fd047e083473441fd837a152c2e985cf0c8619942d38601027a0d5c25284ad03ee07f447445e78c2605bc0fa86cf0266149428d8347062e017c15982fd01ca0cb403e8239037a034c06385e703f620d42ac841d1d8d20d671c8ec104fa09da196c2b3047206f406980c713f6173c3328601065a0d5a0fdc54b03f622d2367c239011a2c743098b3902de04cc292851b062e07d43678bb704722c7403e8133037a10743968ec4903f13a45c0472d856a017c0728e3086c309ec59741f58c2604cc11c80d303ea0d8458e82c716210d8630981f506d60d8459c8165173d197e33c865f0a211b3e36b80fb037a017c2a58ecb047e174c32185a7027a118c5d98dfb176a11ec47784a5097e23a21b0c16f0c2604cc06982c706c20bec2f382a71665179e02f81bd0bce1afa0fac16f0266149428d8347062e07d2255ce730ba507d617e8ed505660d1c099823903be07d4255834d094212fc45b44ab847206f406980c700be1b3c39684ab103e02ec2c886650b9e27ea396c6cf026608e40de805f0a96146c29188e708d637ec5928415103e02ec055859100261994396481f8472039458c41f5868e04cc11c81df1daa07ec1a6816d03ea1d920fdc8bf094207ec45b416f8c2604cc11c80d501a6031c2a585250a36148c58a8b2d058e0c5c5b6816f03c611ec5ba8dfb07ee2dcc235803108c609ec5b1832f11660d3c4a141e38a963b541a4834f129d05be3098b2d02de034c09982c716da08e458a807d037a031c02f81e316c609dc13e8b6701ca3b5a0fbc54b118a26541a9890a83c7184c59680d302660b1c5b68239162a152c28d8523065e078c489890b08f612b45ba8e531211078e06981330c262cb41638b6d055e05bc0fb8b6704722c5403e81bd0182031c02f80e51c7e09f4140827f1566078c5a346138c260784099881f10692b5602f859e8daf034c063820b04221b5a309c1e1026608e40ef407780be01da2cfc03b00e10d8e07182a7101508e60de80d501a6031c2a581db03a608e42cf83631cfe2db45968ecf16c6145413d827d005a00c40c283f703122dd4040861306da2d9a309c6131d4a07bc74085c71d7a195456a85890342023c5594e7f9d723b847688e7e9dc301fc03d8081156e3a5672f8b869cff3ae41b1859f03a6076c0de805f1cfe2e0459780e31dc602ec2c88ee10cca000c74a4ee39d723b62770c1d31d722cbc0718eda9cff3b8c1b1859f03b606f402f8ee1000639fc09a82af1d093b8e0e98e8f80de3a3a770c1d300de3a3c0ed8edd037a3b7e02f8e6c9dbb)))) (q (q (ReplayFast.packedGroup 6 0x5c411c80d705460aec1fb890b16da2e3c1c784d301ca04f45d8423982e205bc2a5808906b1051e0a38bb682e302542a5816f1bf63b440e5807d00be2e245b18b81056a08e42828ea302e108e65c48b63056a05bc044854b01ae0fdc1c7832c82e3168c004836905f6382c57b830716fd02560b780891da2072c03e805f0a9605c406b82a307ee0e3c04a8eb9106a2e0c5be803d07a6039455f409582de02242a5817101ae0fdc01882a3047209e404a82719cbe18fa04ac27d0a36152c0b78dfb01120fdc1c783f31da2072c03e816900be153c2a685230176163433a857706fa156472f80950852255c24e894308d605440a581b712c21de204ac07d00be02ec2c686750b0602242a583f307f205b404a8e1b1566134c138437d80be2f241be8bc084732e2411c80dd162d05c60b78ed1039601f402f854b0a0a05c475c88350c2602ec6ef859f17051416044800901b6037458b827b004e3a1a0b8c34703be152c0b780891da2072c03e805f0176163433a858302e208e41acc27b00620d5620f83f6861700dc04942398ab23b4403e81cb068e077c02f80bb0b2a190c32b883516c6134c2824171811201f42a58b8904ee09ec13e8031042e0fd45b083f9080a00ec0498ac882df11ec49e847b02e205bc5c3417184720a8c064847b179a3b440e5807d00be0aec15c8bb516ea2e642ac80e50176164c32a860302e20d641aa82fd06da24244fd41719da201f40e582390546017c23d8b9901ca02ec2c786770ac2032415c8b75179a0aec5da855901ae033c0b88271029237845de803d07a20f3c22e8385003208f423480ab13f509c605d85950c86195c282423988f62f3476881cb00fa002402f86cb170e0ac43968239176a0da417d89450176163c2c886770cca175c2d185cf061609c211ccb87065e156436f86dd04720362396c47b179a1b2c5c382b11da2072c03e805f0e5a251405d472d88f62f343658b870562072c004805f0b2219942d185cf0e5a2ed41b482fb0e5e0c2c5ba472d8b2619543018421178a2f3415881cb065e15641aa872d17320db4484cb41029e2eaa365c47b179a3b440e5807d128a1b2c484494581ca2e6249ec08d176909c6158800916ea09c45da836905f61cba138cb7504220ac403e832f04e209b2484c05f010e0ae413d8b75004e00c410582b503ea0f3c0a4472f80be391a0b7c16f17991b2e065847b179a3b440e5807d00be0ae413d8b75042e0ad45af80bb00763922185c30b1d2e27ea31fc0e501ba2aea196c47b039601f402f8b171c762e0c06e803708320f4c55f413d87a604f2138c4ef04e1056e2a5808907ee00a40ad4133810e09ec013813284732e645c383470a9e03c40768b4106fe2b1c14e82810d95056e2a5808902b60fca099c54f010e09dc13d80d9042e04ca0adc42b01b104ce07682a0801308e400480e5163218fc196800901ba03540ad872f160a075c2a58a2b1296253c0998559121104ce196854b1456253c5828133127a129425f8944826706f411c81331d7203ac1968b0503aa075c31f8aff0b5e19942d18b0f01f6017c22e813694572c140eb81330012039475c8eba8c7f0354099815b1d7203345c283d10266002475c8b89160a075c5c0855903aa2bdc07d832d016206f402f845d096a18fc33285a3026d0cb60ad80d50012039406e872f0659056e58281d703aa002406e81331d72152c28d8523077211ac0ad88b314560cbc49e894f0ab2118c5874a2b8a46146c1dc846b0a962c045db8ac108c6397c4848a269167148c28d83b908d6152c5c08af71712118c2ac8a2a82b7148c582851b03aa0ee423581d7001203740998eb9162e2a9c367832f1166056c0fe472d979a156439646cf958211ec3674aa793f6397c5534b17956e11ec74a4b059d1e002257fcb0f176e03ec1978178958b152c1978559129d165e2cb80ba93f711ec585490b8a962ecc6fd847b176924262748bb491d3118c45b48c581d6152c462894f02f203ec6fa48c59d820cbc57b855908c612d245fc3f907e522de02f8136916b118c1e248b38e5a11ec2ac8bcc8e5b148c28d83b908d6152c4a7894308f6118c58546d18306390c59343eb89d20faa309c2af1db1167e2c686750aee017c1be44dd963e0df601e83d300e50026004813304aa2e320adc4630ab2250a09ec05f1d310026309823902663ae407581bd00be02b430a815b027a04cc75c80ad0c2a184c11c854f06fa10740048b11165e0dfc19785591225002609980ad1d72185409e837d0ab208e40998eb901d602b430a81bd00be02ec2c986550c0604f41aa858d0cea15dc0ea837d0012167c5a54009847204cc75c80eb037a0cbc0c1826700110df611c81331d7203ac0de805f171238cc05d858d0cea177c5d7827f058904f60998eb9015a1854309823901d606f406a80c700be152c368813d164e2d1476081d5161e03ec71980bb0b1e164433b86650b5a185c0bc847b179a37ec1fb8bc9070a0e3c23183c507a62f0209ec05f047204cc30980ad1d721854368837d09be03ac0de854b0a36148c5978b17083a075405d8af70b2203ec2ac86650b4613745c38e3b1bf6118c235813d0692250a1bec0eb037a152c0c1837d05f61cb4597841d03aa2bdc07d80ab0ab2118c527883588f638ea396c32f0ab22592368ceb901d606f40adcb39163a) (q (ReplayFast.packedGroup 6 0xee437280130306017c05680810176164433285a311d205260f18b0e815b017c5c38b0b00fe118c18340ab83a2077c1f98085072e0c142a58009030e03cc1dc86e500be052405d85910cca168c1e381df07e60e5c0a4854b010a00240c380f30a4a146c18b830507721b9405680ab0a2a05de13e81768293148c28d83b908d602045e68b0b0292118c380417780be3a6a055cb991d8a2bec36e8081015502b61f98397060a0ee4372805f065a02b40bb807f03f90fce1dc86e500262c9c5928b1503a2134c04080131632039402f81f5041a2c4c12d8b1a87d305bc584437d96ea05bc58543058012038c07283050c7d0cb61c58413010204f42a580850012061c079839700be02ec2c6858f0b2219d433b86650aee15842d185cf065a0df41e3c50515e90df62a580850012061c08080f3072e017c108801900722b2c17e8e46865b152c0428009030e040456b837916c50c2676e861516f90af61aa8bb48417017c5878b8916f2073417e8e59041509b62a580850012061c07983970026060c02f8081082e13a45b18af705fa04d42d286550b2602ec07180dd165e39d455b417783a2152c0428009030e03cc1cb805f1712082c03f8ed10b4a19542c980bb01c603740bb415b80261b42056c15b0159090e17e88108417017c587817916f107de0e68b0f1616078e2748af682f30bf409a4177968a39d4564415b9712134c5b140ad97122d8c57b855905fa23ea04ac6290aed004e046801301ca02543658095002603942a5863f171e2e745be8083057215641e3870d172e10846f08b9307a2272452383a308de283a009ced1002502a60f181f680ab0db40fb4013811a1cb404a807d00be152c0e580ad1d72185405d858f0cee16b42eb8625041601540098147176637ec5da83f709d20fac1f48015002e0fe40ba826f031209f41408ac101da02a2009c615039601f400940558416072c03e805f0e5a02b475c86150176163c33b86250b1a19d42c180950a9601540a3859f176a022472f841f02b62b0202ac20b039601f402f872d015a3ae430a80bb0b1e19dc2eb85ad012a004e2a5832f0da605e40bb801301ee0624136827d050209fc5628aeb15922d8402a82428417072c03e805f0e5a02b475c86150176164c32a8641012a2e045bf820b0c062e1415e82bf80d60f4215ecb89012a1174196420b815a3ae45c081cb00fa017c39686150176164c32a86410b1e19dc2d6809502d2153c10581e303ee0dfc0a788c484173ae418488b2815b072c04a807d00be152c0ef80bb0b1a163c33a86770aee16b4312820b015a0af45d981471bf62ed41f583891bc22ec215ec1cb00fa0254197817902e3000c099c05f00e102b610581cb00fa017c0ef80bb0b261954320858f0cee189404a80090a9602b45d986cf170201b46fd8133176a030c6f08bb107120f941fc83d1085e117425b84b2815b082c0e5807d00be077c05d85930caa190404a80ad16f22dcc03684210e5d02b610581cb00fa017c0ef80bb0e5a0afc04382bd019e035c05681711d3609f41e7803104f102b65e480ad07a10afe105872d012a00242a7854b057e2e245c2860300da156438780d901e20dfc3008b2e857b021c36f872c8417072c03e805f03be02ec2c886650b9e163c33b85d70b5a163433a85770e5a0ee4105837d065e2db415e814686fb025403e854b1296253c369817902ee252400980f7031213dc1368aeb06fa09f414080571592090e07680a28417077c0e5872d00fa017c1218b6d1702051c04384d303ea082c13c827d1d35090e04a81cb00fa017c0ef80bb0b261954320854b07e602540e5807d00be077c05d85910cca173c2c686750bbe1cb412180871d360b3413e81e304f20bec105823e84870ee42a58b890486134c4a4835314951b7e13d8277041609f436f472d811a01f402f8b8f03922e7415b80bb0b261954320872d172e10840368b8f173a072404a872f865a11741e8472d812a0f1c75c86cb16f91c262a58e9e815b117423480ad161d1b7e03e805f0176164433285cf012a38fc11f82fb03c50f1e2a58b8f16ce0f1c5ce46dd88c62bea365cb8f158a2e72301c6030d962b14367c42117651b2e2108bc88c0710845c2459f87160faa2a6ca4f147e1294513450588c604da25ac2ad1c8d0fde2a58087103e1c221f9cb790ab20cb452583c313910f1e269855914950da633b862486b302241f9407580be02ec2c686750aee01d400281f4865b156425a4307817639f409b42718a9608e604483f6815b072403e80ac83fb05241e341fb8bce09e20b8c0870b1a19d42ef8577172e05c413e8279042e2b545ae4171856e0b220b7c2fd101504f615482b316cd02b607d82fd015502560b78095027a07ec0b880dd015a1b3a0b8c09502de04f40fd81470562022476881cb00fa017c2a580bb0b1a19d42c180ad171e05c4367415b8502056a0fdc1cb00fa0cbc138826303f6156472f854f053a1f9c12882550ada2e320fdced1055e017c05d858d0cea160c5ce80890a9607f40b8c281083e056e45f830a827b05bc138816f012a04f40ad80890a96035c1fb838f070a0a8c76881cb00fa017c05d85910cca185c046814700be242c5b681fb1761056e1318347057d04f60b78009083e056a04ac095027a3ae40568b80827b02540a3816f01123b440e5807d0a96) (ReplayFast.packedGroup 6 0x2241f740a78106029a163c52f05ed0b1604483f0857b02241fa424b80d6092a13dc08704f509d604382748573021c6ec4279810e09e213bc54b090509b62a5848484b3152c24342418a961202105c06d079d029604180a48147020c05141fd8a5a116a0fdc52f05e907de29782f883c714bc1794181810a06020bfc08502fd0616042818483bf01b41e841b380da0f320d8c3911bd506860038a9a8337001c54b4187800e29da0bcc00714e5056e0038a6e8293001c53d40a981ce084403e82a701520de2038ceab00e104f603e80f7031605ca079c57b0cca178c16640eb81ca0de205dc1b30aaa06c2056c2a901ce0db416540a98aee19d42ea881480ab181431640358cea16aa004c0551756002402a8b9e8013002401a8163033500d602a8b9f001201540a9808102d2149428d83970622060c2a7837b01520f8401a8eb9049e0c240568309171a2cdc0e6806101ce0db471a8e3e815b02041cb8af115f605e41b68148806b002402a815304ba00d202ac009072e001c02a8a9b176a2e64585825304b204f40308b7516be0bf4106823f0ba6190c2c580ad03a639d47308ac7031201ec07082890082023a056c00900aa001c54d825316ea09645af820d176a04f41cb8b0b00c20bf411f85cb0cea177c292851b062e2e640b481830a9e0dfc5a080e706da22b4162826704fa14545c3405584be015201ac54f06fe0e5c05685250a360c5c02a808102d2060c09e80a907c20f8c1ef8179039a03cc06980c1006a2ccc5968b2b05fa0d5c35f85d30c8616542b580bb01c22ab407a815a806b073409e8397015a00d40d081df01ce0db405d8e3f0b1a09f433a8ead0b8206240f74035806a03ac0c3836d0ada38fa0c3cabb169e2df41428041002503ce1cb80ad027a05e4042854b030e03cc08081e3165a2cac56882fd041a011411f80191bf2174a0f1c54b010a061c0808e610312073409e8397015a077c073836d1cc5077e0568b6715b62d3c762820d1bae05da0bcc39715e22bec57981c301ce0db471f827d04fe145457b4055810205a40c18397010a001c2a785250a362a445458a7703360aa403081cd06fe17dc53f817906da145415c827d062e38fc1f08054833702040e98e610336062473a8397000e2a2c53b872114de29cc1548061039a00fc0ef808f0b0a19dc2c78ec883bf001c13e82810a2a2a1a0a4ceb902921b820bcc081072e001c54585f714ee29fc03081cd06da05e453980f5082a02ec2c685910cea19942e085a303e604d409b82fb093a02a20bcc007150e2a2c2a781a114de0a7414084e51c9d05de07a813482b7011400c4153800e2a3a056c06100c62bd2004c007001202b453d8253163502b60048007015a002475c854f02b6054c129824f05322eac197854b171a11ec3ef827f16a5054e0ad832f00123ae4003817702a609345474153800e2a2c2a7854b15020a640a94177800e378a0adc0091d723b4a0a7c1d501b102b65488253173d01d609f810c806b039c06f8aba801300d4004800702c629ea01ac009163a2c5409e8b191622039c59280810386018c1b082c6801300240038a9104be2e7a004c007001202b454d4009801201d4292851b08f600d4054814f062d00262a7837b00ea097c18f814f0011054e13f87de80eb153c1bf813d00ea2dd45cc8b4100c60db40738b41179a072403e854b1da2156405d8995122616340b686750b8207ba03ac0750a9e0dfc0a9847b04be00d20a9c0070a962a7c53f8e4106da15644ca40758a9e0dfc00380751515051e031824081d7021c2a78e6b04ed02b612f8baa8157164c05d40758a4a146c23d80350152054c18b40358a9e149428d830f06f602a2004c0070a962a1453b8a9f1c820bf400440139d4e024a004c55911dd001e04680130012152c0038b1d010a061c01782bd0026001c0c1803516da3ae45c084e9028d00d600980070bf2073c0038b8f00262c742a580850012061c0808ae1060a0de42bb86750b1a0a9c040805f1d91001e01a80071d720c240e8854b1bf602240098009015601d459140ab8a96022400480ab00ea004c02f8b1915da03ac59380e5083602ec2c886650c2e107c1388385071e2c7c1e988b48157004c02f8397163203ac59380e5083602ec2c686750aee107c138838f09b9001e0e8813d0a9600d46fd83dd0026001c3848b2316e603941cb83e8800f00d42a580890012001c03ac187005e0d52003c13d07ba004c02f8b2716322c54383841b01ca107c138838f163e0f4c03a8007001e090201ac013030600d475c815b072e07dc01a8eb902b6152c0428009030e0404182861300be02ac5738b87007201fc76d8ed1017502ae01a8eb902b6152c0428009030e0404182861300be0204764801303063ae402f858d0cea15dc05584e9105e2b5a055c58d0cea15dc02f8e44806b074405581df006a0c141cb837d03be02ac01a80ad082a1454040854b010a00240c380f3060a0e5c02f80bb0b2219942d18179010205da0bcc05f15f605e45b340ad8a960214004818701e60e5c136820a806b004c593815b16322c945918081082e0744072805f0176163433a85770bbe03940438035005a07ea01ac06d010e004c02f8ad500e22c4c01a803d042e00cc1c68b1e8157004c0c180ab1d72056c1cb830503ee184c0ad854b010a00240c380f3072e))) (q (q (ReplayFast.packedGroup 6 0x33846878c8901ca0a9c0e08081082600dc736460380d2019c02e841b128a180c66f8ccd19fa321c0e0807b006e250a4a2c4d3056a106c067806900ba009c040838b0c5613a413a8cc518f633c466b803701ba07044a1c1330ac61f0a49ec3f900da01ac034805d07a600f46d18d3f1b0e36dc15a80e3038204cc2bb85790afe18540d385211b820b3420281eb012232f2293c52700220f22489c1ad0145242e2c586268b5706442d5490982fe23ee47d8d51031e32aa47dc1910316327a477c5711bf923a601c80f50ada1412462c48d116d22fe0e386e6916f03340128dd4916b06940bf436786ea0d9a459c5eb05d11ab63568548915b22b45ea818f182922b60c8818b17a516ae04885ab023120d603380691816071c0e08c171846067c6f4482f856a317a40fc48d0c8519b61a1866c85970344014840308fe0b2a293c2a7001d07260e381c91c1d087e2938529043d2056106880b856a051a3e1c2ab01c23a82315c3e70a060de43154595838e03ec0c585948b97134c27485ca8e63188c2a446598346196238bc16906651c3e0a185410e2d141e28385090e1d1cbe18e86748e2f1104120851508d51b6e0eb86ca8d770d0c050829c8d730d3c1b846ab9b7e317c1e98dc28d4f30e46d083d31b4513862708083010e08c414d469d846207da270c4e10db61a72270c4e10d7613bc39346a3851232da34fc20707051a6e1f484b889c3138427784f30e2d1386195869b0d4e1a8c16b853709c1184e66d8cd3031a31fa270c089010e151c334872f0d3e184c32f86b909c2138c6d846138112021421884350c261aaa356c6690bd60672353c2590d5611cc23786ad093a1a9a397c4ed0d711b6e27786da8e5b3ac4175472386a619ea390c6690bd61742388c43508a10966044808509160962387c45105d61c361f8863684b310ec12c47098a6e1c222b9c57306011c2618085470ae715cc33946438a5e190a383c089010a110412c428f86760e0a10ec5eb051e0bba10dc21b043a14aa303c07f054a181a32bc65706860292380c063041a0c12379c4170716134c1e446e781f60c1a372c48d0cb51b86040841509011b7e07080e717a91b760ed817e8daf1b5c37383a30de51b5e1d3839f0dd91b4e3118dcc8da30a9c1558cee8bbb11ec1f24397872e1772367c5b10b1202420b9c1c701f605ca365c0870576036235fc0f501f631ca33ec3090af10c1e03083068cf30e241c38dba8cef0a2452480928ceb0b741a081fa8c17380c305466d893602840dd4665824607ea331c23103c51986095832703f5197624885568cb7110413b4659820205fa1dbc0a105410ebe1d78023076d195e07680a68cab142c2274653887607f2328c34d0669193e19381f68c9b050c324c54108d5191e2a083108c8b0b3c1a783008c870ce42ab464185ba0b1a31fc5fd1c06067231ac54102860c42316c451021e06ec0f084b88c4b10ec12046239c320dc22dbce2f0b6d188638884eb0e45187e16883368c3707ac0ca46178bfa18c42a3447d886a11f2007c0630c36395472b8ea1001e051a30ac081082e1202309c48d04b1135e1c681b2862f135c1e783168c23014c052460f95a6160a306c191011d181607083fd0086004a301c60318560374656460381c6037c5f24601809602922ffc1d9020e05fa2d6c08f0b5a07c20e1c10902fd01c61b681c300e117e60e682fd026917de22084890481042e0bf8e5d021609022face4b0b4d0d861ca83930a5508a611483610b4d17c620681ab01491796210820a8baf083456a85e5047d175616e81e28ba73a7404845cf95a639922e5c6530d61053e034814e8b93037401b81328b8f035c21745bf892e155a2dec387078916e60f880910b5b069c2e145ab8906161a2b3c56703e1169616883308b47108421741af81da06bc20680a4876700c41d9459f890239922cec39b0231165609b8ec302e9164e17d835e8b2303ec0df85870b123a0c1ab813503de0bec2c7c36b06bd16362c3858b8ac604ca2c2c0ed0816029a2bdc38d076915b639881328ac30a942b0456b892608222b2c2a504fe15861078a5f04dd0c56078842e861b0c3428f83148abb072c72d400b8102002a009c07b002507d603181f4848b0ad4122455981be3aca28ac3911bdd08be093822e8a230aa473c43eb81020faa0bbc1c102ed14160e088b686c707041b1430b80f60c2a26ec2ad0f8512d60038e4080e7017c039417380fa05ca11fc063047d024e03d809284df01fc137417580fa05d2047c07b011d0f9e04083e6878b01941e243c980ca0f2209bc061026d04e603081388277018409d413580c204d21f2c08107c9024603d8090890f19b42fa44858cf216e200cc6650031120e332859c890319d436b43058cea0c1222dc6750ca10fde33a862287eb183c30643f38c1e17fa1f8c60f0be10fbe30785be87d3192432343e38c9218d21f0c6490c410f4632485bc879f196c32743cd8cb6187a187c67d061d0f1e33e864c872f181432c437d8c0a19121bcc6430cad0d8632185c886af19542e343098cee0c221aac6770c210cb63318510862f1984288430f8cba144200cc56500310c262b08018860b157400c407181c6017c03842f9857609ea17bc06309690bd607d80611cf504f60df813c857f108415f4273810e09ca148c08705210bce0368ddc8597) (ReplayFast.packedGroup 6 0xfc0238be3081631a2291c3f9034e019c036849117c602fc00d80a304fa01ac0368067187e314415380e7059112460c884908a370fe40d3806700da01a46078c2901ea01ac61f810f019e017401381890cda12cc5f1840b080a31a46368047071212d413a8c46896b01fc1088308896700fc248c0df012111b624185ae86cf0334012819f02fd0bc6014801b092228aa0b7c06700da01a460781c101ea01ac61f80cf019a017417881f10b8a3a0c0bb85f905f605ba178c0cd00da019c01281890316289a0d7c1910b7105e60bc84b700ce01b40348c0f152a066c00980d10052006c25f8c29038212ec23984290762253c6348be3008e064406f81f10b860b140d38c6d07fa02420bcc45d00ce01b462d8a950336034405f842f07b211d41e684970cde155c2a4832300d601b40338c3f00d2303c06780cd0d9a0bf40b7c36718c5004e0368067002605bc236806900ce05940b08be717d6118c30c416f81a205bc05f842f002605e4036806b00d2019c02e801b02a62a345fa8c5b1872302c62c8419039e118c1c3882f0d56312c26983c90c3a12cc5ef81af080a155c62e89130b960a54622416f802605bc1788067097e05845f544b380f60a9c070859685e305bc0098067097e308a0b7c16f002605e40368067038a0bc40a98a8d17ea316c62c8419070e12ec25984b517be155c48981ad067e1bca25ac06700ba01ec06f882f0b2d12ce033806d18b601a46058463083218744b083c885e3004c036806705e211b60b08bf885e312ec1784363854e0d8a178c179002611b4259816f05e2155a259c0d1019a01b4034806700520094291851b0a96061c1388e2508d6118c25a86fc88db019c0b08a7086c70ab462142f180d2019c178816117cd0bc612d84630832071405f801b06c6195c202846d09660bc40d686f289670714033805d12862fcc5fd80e701023a6a236c0cf00ce009c13e891317da2fcc13a827f17e10d8e1b1806702c22fca1b1c06701ce0a9c37d836302c22fda1b1c0cd00ce00941b18343067e1bcc0bf8bcf17d201ec37343638d4a11b435083a30d5d05be009806b00ce30e40b08bee802701b4035801302de368c0b08cea82df12cc01e8013000e033403685e1096e12ec25f868901c607140b78d01174a155c1b186f3067e196448985671abe063465e46f3804a006c239813086c7038c0c4856682df038c25d8007019e0334036806902c22b9466589450aae05bc1ba8cfb0de6340a0b7ccfb06c605bc17d835f1a051a260368cdd02c2361a2f0c0130bc21a24036816502c23372344c01300da34040ae8d868bc3034405f842f096600f4009806d00ba078407181c50bc204cc6e1893d0aee107415a8689090117860e280e301a202fc217806d00ba05844a28d0d083a04cc2bb86e10902342c03d85e08de70bf41b145678ace04ca343c5770265149e1448092896701b40bc80131b7a058468244ab854e1562009c3d3083205e4036806b00ce017437981cf08c6004c6d086ab1b6a134c072852702e1004e0bc83d30de601ac0b08ce9002611c43438cf88027001c255801286fb12cc1be85a88de701a469e8161199105e60bc84578052006c1d880d1017e11cc217417994e605840bc440780d2019c0e281cf180105e6214806702f2115c53986f1073201a4203846300262f9a203c06702f2115c53986f10732004c033841900d22f9c20384010816073c5fd8bcf00ce01ac5f7805d17fa2fcc3798e550f85101e03d8081179e101c5fd494580d601b467582a719f51c2e1338dc88ae315c42a4445788ae00a400d84291289115e539806d01a202fc21781610802342c53b840908ae09041cc8a7b0e1615241f083d494f701b423d88b719a929de014801b076929ce014801b076a019c036806b00d211645fa8d01198e339c237868719ed29be0f584b88d0f106402e81cf08c61a1c0b8c0e5054e1204183857702e1297e2698814949708440fa4a49855a1ac251fc0e500da01ac6c88cb300761636144858d061528ae24983b0944f05fc60c494f817e006c4a74913817e006c48946fb819e019c013827d04ea1bec5eb827f17b527ee29b882d905a382237dc281051230ba378c029003614b41da46d78dae1bc41d086fa939320b40ce496189a6317a4abc40b129f195c2ab49498052006c4a2c4730761250e033806b17de0a9c5f946d18a860c3c333461980d2019c5f381c100d62fbc0368bf900ba2fcc5fe86d101ce106c26986190792004400a83068c33186472a8df11d42003409b43e187c219c2315c2b302dd180e2f582ee8bc3101464244ab8052006c29683b515c5004e06880bf085e004c0358ce91a12134c15a841b07f2033c01384ab1a0e0e2c31584e904f633d2255c06b19d233e40728d09056a0fe40678027080610142ab8c8300f6178413a8cf505021ac4255830a80270fe4200840b0812155c0098943190e343c03d841b0c05250e04084130c0717840b286028bc3033405f805d004a09f41a1833b02fe08242f08cd918fa33fc6688037056a15622f0c06900ba03941538e9b059217840d3830b18ea07046384013819a02fc035806900ba00946728cc319da31e407286d1082600dc4a1827d06860cec009817f0412071c0e08d4c928701ac6778ced019e009c13a8ce3050213a435a460380d201743018ccf19fe)) (q (ReplayFast.packedGroup 6 0xb361df8136800f024c0b280a90026001c1e983bd059a08f46bf806b000e08f46bb80f501d615dc56982c8859b0ef405483d3002600e4049816500d60b346bb8ca304b6115c06e8d6707f216346b942cd877a024c0b280a90026116c16680dd01ca3292166c45708020fe40b2856b007203d402e8ca5059a096c6b4456b807203d407585770ad632b412d808107161c04650456b81ea03ac2bb8ad30bf215e40d3803900ba009416680910312063c12d8d6d0dba352a22dc3bd01520f4c00980390126059407a805d19520374166825b1add08f6378823c877b02a4009803901ea0b24071856c86cf12442c38e8305910bc603d808119690b3603d820d059a2b541dd867c859b083403d80dd15aa15dc5698e770e0204dc1de80b5028d05be2028be0812705bc17880930b521874054806718b20e1c0348c0b00d630e403686ab0836134c23183c88127034405f82cd097e10bc054806700da0bc40b782cd097e1aac20d80bf189601ac61c882f00d2302c00980f50bf2315c62c8047151a054c066805d07f20d9c5ef807b01260384201855706ee20d410484810312160c0484367881a12fc2ab81a906ee37a2049c0a900ce05bc62e841301020fe400982f118b2011c1c38069181603d40358c39151a054c02e808b0126103c2aa882f02e6312c60b80e1038e3afa178c01300ce01a40b78c0b01ea01ac61c8a8d02a602a402e823d17be00fc17883f90802102462e8413071608ec61180930b42116c0e38c1706ce155a049c06b00ce30e4067805d004e069c25a8c4504ea09f404980e11895116e0b78067002601a460580a9033703d40cd423b807e01ec07a81c10922037c2c385831d060064240823b02690e6e741813685e3034405f842f097e0b3211ec0d1017e006c205842f0cae0bc42ab416f82de038c07280dd01520f4c03381531b6a32e42d38d7c82df004c01c813302de0b342bc81a70aee116c00980390152019c0a980d1019e02fc0358069004e169c11e8d2d192612fc21783f90802350c0498d411a6e106c26982ab0a0613a413e82751a6508f6378857715a6004c01c80a900ce054c06880bf01ea12fc21784010812155c1cd8137027202cc05b81c7047a0d9c6b0423d87f215dc1fb86290af201ac02e838b07ca0f241848477047a22dc6ab439b88c602a2166c0670026043c03481668593073c0cdc463026d05be05483d300d636842bf85210aee39dc067806d00ce009c3558db509a60aac16486b104fa09d46d740a98026034406680bf00da01ac033819b02de00e4054856b174a368c25f842f07f2370c6db82ab01ca03ac2bc857f034e1484166836b04120e6c0c48557012206a465e45a78de202fc00d85f112ad023e144808e8b23073c09a456b82ca02a21cdc0cd017e126c2b540a980da02a46c0801300da02a46c3816f019a00941cd81891212004c0b780a900da361c1cd818900d635e4075857f0a420a9c07280bf0036179c051439b80da01a469180f500d635e407585770af215d40d380e50072046422585911b160e7c1cd80911956096c6b8870101021a0c2028d8c8b2301b4014801b07620fe420580911955162e07582a71c79146e06780cd06bd05e60668025116902a60e280a882e723142ab40a982de004c071803901a2033405f806d004a146c21783f9015205cc2c585a702f2125c24d848d0812060447d868f0b1e033c066806d00d233046a28d63092203d42c885871b8a3a0c2fc45ab89223a7407545a7821e01b403485510de22c1c5dc8ac3037603d40c885ab0b1f0e8c349458b81a202fc217806d00d20174202840d02f214b45838bc3010211d422e8b95178e105c0b8417980da019c0cd855682e7034405f842f02de01b4033819b002601ac5b88173196605de206855682e701a4036806b1a6203d406880bf085e0fe40718039092216ac2c3844b1d06141422e84748153034405f851b085e0fe40b7801300da01ac05481731b46367c12d8a3e82e7038c01c80cf019a01b4034805d026615dc2bc857f15a6069c2908491192e32ec0bb8511054e0b3417d858f197d02a606880bf0a3610bc0b7801301c600e400d8027081610140bc81330aee15f42bf83570a4207bc054829701460d0411b40a9806a05e4071803900da01ac02e8173015236a46d582ab0c2902a607180cf017e006c01382a7059209f405181a504ea02a20b9c06d1b7602042c540a986d6038c036806906da0a9c16485a71aaa34ac6ca80a902e5169e15380cf019a01b413f85d70b2636ca054c2670151162e036806b00d2367c69d8db91b3203d433c87008a3705bc00980e30072162c28d45978976155a2c5c58b0b89146e25b816f0026038c066806d004a07c40c489090316062406680bf004a006c0528493081610140bc851b030202fc00d80a5080a124c03680670336165c28b82408b2f02fc00d80a50a47124c2ab451b80da019c0cd8b210aad05e605f81890036028c0c580e300720334036806b00d201740128295052e05fc6b28d551aba358c6ac8d1507122b5407a84b50af105be03680670336004c05f801b152a316c0b28c2902f212ec0b780df17c6155c214865682df12ec25b806700da2a540cd816f0aad05e6033806d00d2303c0098c5b02f2059461481c101ea04dc2d385210b42019c0368c2901a202fc217851b0a46) (ReplayFast.packedGroup 6 0x32546898d4700f6104c2558d38811f009c20683d3015e090a013c0d1017e10ba012c01b01a202fc2178013000e01a4033802517a200fc03d806b180a002c05480cf00ba009c1fc808f091a100c45b8c1117fe104c2ac827b06c5023e033806914ea02d2012c0070016006c033806914ea061c06880bf02ee10ba005c01b000e024c054801301a202fc035806900ce059401283d3008e3014600842f07f2302460980e7054e106c0478179080a2ffc60880f7031606fc23d800a811f019c0348c091802039c0588bd10322101c04740258126006c0b2806900ce001c0c380a90026034406780bf00d601740138025180a30040588c0d085e08f41fc840117a2304401f8413071612442c183f707ca11dc45b8bff0ab20ab413d8c06804b00e40348067030e034405f806b085e05941fc80eb047a07cc68c8c8b04b6037468d80251a2d07ce0348067030e08f406880bf085e0fe412d81f301c600e40358069026615dc2bc8e77034e12446478a5f193507ce01c806b00d2323469285ab1a4d03ae03480cf00d634bc69c8d49054e03ac26985771cee1ac440a8d35052234a200dc007012602a400981f307a6006c05784bb048701a403380b5830e155a057c0690de22c0a00dc4bf0036071405780b500d2033c066806b1a32096c0e88d171a3e0dd41af82fb0bad006e1e98039097e01a4033818700d6017400d8d211a3208f420c8c8b1a3601ec06e823b854e39b200dc3d300d601a402e80e30476006c1218d2f192a10640bc8d391a260a9c075807d1c79090e0348067030e01ac02e823d0802323c64c84190102162c648401b817e01a400d86571292325211dc0e3007212dc0c8856683e712fc0348067000e061c054801314ea3004203859704760efc0f98bd0847710640348067030e02fc00d823d0cae05e460683f9080a2ffc1c38c1101ee062c23d83e51cce05d20f9c06900ce001c0548093097e101c20c8c01002600fc06f8191011f019c034806b180a017460482a71d7e069c047825b180502c6067806900ce009c03f807b180e02c45e841af892e07f20b9c5170a2611aa0adc435089d02e601f81ae81630a5413a40298b9a08fa012c2a70ced001e00980930152001c01480b102b6059422b83f9007e03d40358067004a0d9c60f40258116019c02e80b9184230ac36f82a70826073c02e80b9007e022c03d80f500ce009440882cd05fa069c612809103121b7445640b9807e01ec07a81c101be02e4248415b8596059407a806b00ce08f45f28bd517b20204209856b17b902c605880288173161c0d38e83059a04dc05c83bb047502c620084568053001c0498165002603d405480d1017e01ac033805d02b605cc05881c1005210bc1fc840503e630f46278be1054e039c0c884b3034e0b320f9c0d1017e10bc20283f9008e118c0e080f500d6019c09b85a1034e12445ec8bdd054e106428d416f88d611d2014c16502b602c407a84b702de0e1c023802907f2101420c806b00ce01740f98c3704762f720f9c1c101ea01ac03380e7035e15ac5ec416f838201ac0338c3d189e0a9c073846308320c1a014c0d100520b12058c0b100ce29f422d802901a209c405f8597085e02de2018556816303d4033805d02de0e1c15480b9016e02c420d83bd04860a4c0f98c2c8527019c62a424380ce319a0f9c0d1019a02fc033802506da07cc0f784b7031206440c5817f085e10145e9416f81ea034405f806b00ce017461e8c27189e318415381c101ce0db41de81f303de12dc0c8816f085d05ce054800702b6024c0b2801301ea01ac033805d02e60a4c209838b055230f46138c4f18c20a9c0e080e704850aa607a806b00ce017402382a9183e30942fc85a10612083412d8c1c8553011c07a806b00ce01741548c4d186e17e42d08309041a096c61842a9808e03d40358067096a30ec15484630a3512d607381c101ea019c02e82a71d42204400c82fd041a096c619429380d6019c02e8c2b1882314c63281c101ce0a9c17e8811083631ba0b9c0a9000e056c0498165002603d4067806b00ce01740138173185631046358c5303820e1c02380e7054e0b340d38309096a08346248c3504ea09f4149860d17c905ce049845b02e5146e0e080e7060d116e1ba83230a3505ce054838b0826024c165800702b6059400980d1017e019c0b9845b085e0fe4207858d0936123424b88b7115a163c347445b859612ec239845b0aad1636035806700ba30f4613823b17c1116e0338a93081e1b5a0b9c41301ea01ac033845b02e6165c53e8a83151215ae0e7846301ce0a9c183417381a202fc033842f081a16340e085a70ad6039c54481728b4f01ac033855715060a9c544458d80ce29f40b9456b8826118c183445b88b601ac033859714fa2a0c5448a79039e118c07382a70dcd116e06880bf00d6019c217840d0aae14b453e8a83151229e423a81c101ce0a9c22e86e68597033c0668ab10011056e0688067005202040ad82710341056e0ad83bf0102019c165840d080a2a642ab42cb877e034405f8067085e1a0c23985970d0a0e7c549415b877e01f4040807b00ce29b40ad8bd317ca0b2c2ab43bf80fa01ec03f80cf019a019c0128027077e2f4c5ed8275068605fa1dfc07d010202fc033801b02f2195c2028c1a859b16841668ebe877b17142e08e830902))))) (q (q (q (ReplayFast.packedGroup 6 0x175624c81fc86370c6c2ea4af583222bb2579c0dd00e52bc621081de95db329c0c58c9c95d7063c6a743c180ca0f04240478d81f604da0a4c009029119e620f86788f170b5c19940178f261e34250878a8023004400b81f48cc30a94330430380c2018c1814ae786760a622afc33b0abd2b860ff833d128519d6096867495b70ce456d43198632385256dc3190ba92b5e19d837e903f152c40f48ef91de3842568c1d3010a03c47434a81807203dc0c580e302ea2a040394acb88260e2c1e24ac981ee06fc0ba437786ee155a55dcabb0c1100962458024958f17ec30482c4958b0d245594ac18a8e2afe34d86708e2f0b5c38b4abb8bf62aca55bc1151c112ace1688332956305a47374aad88c6368a553c2d1061d2a7e245855695370b5c1a482fe84f70294150421b843609ea54cc33f05ba2a5e18e81fa93eb0d044fa49af867226ba020c0e100812a46244865a9023018440841c9837e07222aec07d0ab92a3e0e08a76917f01f445f4663867e198a545c11503390ec602b83b0950f11cc46f46238c461512305c60b05892a160418089081d0ef652f83bc81d303a4053426b867a09aa540ce710af129fe0aa830c945310ec21f8dd4900320045148a408b8f030c2e348ad8a8222b253dc27f06dd29e613f85a48d4736b43518d92871f02241c747d1869e0d343e848b5869a0cca060c0c11169085e10b8278871f0e3c0194a7781ea04da23cc5fb0cbe11e419946458a7a19124dac463117d0b161a6837082f7112424789b504ee0b140bd8dec947f107c1ac45738a6215cc70849eb93d628fa539c34d115d0ef62a083bc94db0b7c170803294bf0b8c52f458580a6161252fc2e5006505c60318170947f24441a988ca94531294514452b8a821114172852a945f12542ab4a2b8a82388a513c93b0ba2221a4ffc143061927d609181f693db0d3419849eb869e0d3445e49bf83ae0d924dac48f04811c863908e10935f0c941c14961869e0dba1d3c3a7074626ba4abc4f110e9253e1d581fc929308b411a8032928b13ac377494386560e0a49ec4ef1339244e41484ef14c524261fb8582906313cc27588308da314dc36846b189e61ac247dc7cb09de228236fc6df14c923160b481b4916f0e8c0ad460b8c160baa45ac0d5085d033e19480ce915b110c29545398a7226fa41ac39f1bf920be29b8e2702b51bee37d8a4c90330b3c29b82fe902b04940fe480b810a020c0dc42398472103a35ec1190d7a07c233cc38f058919de33c8676900714c429b88fe8147013c05147f189e61fc22d5c4a10b55200625684a1145d1ffe2568a2c8f9b11bc51a47c389da235a397c4ed13c515be2b785448e5b13c4438470d902e13cc521470189e227b237ec3a3089d016602c83b48da30b3c36846fb89de2062379c4eb09de204a378c4ed13d50fae0f583ea8ddf13cc419469389d61a4a373c4eb0dbf13bc41546d787861b5c2a343c7878e199a36bc66f079e135236ac4f30f991b3636686d509e6286236ac4ef0d9b2014358c4eb100d101e21984071c111a8635086ab89d61aaa350c6a10f79089611285cb8b963732355c4f30e711a9627586a189de1cd2349c4ef10511a3e28386898d0a1f3427988a08d0b13ac27787ca8d07089433ec2cf05d119e627684ef10051996332867909e613c44004679904e13d44fa4677906213d44ff466589da13ac27787fe80a30144052465989da1962330c41d1d35196627589da8a0f04540c3c507030d0fae1a783ea8caf18b452984f113e118b627684eb13dd17b62f687bc8bf317e44ce461989da13ac4fb461789da13ac4be43bf822a141c1df461590f213b4450460d9c26114a300c4f113b917e6278897e8be313c44ff45ed89e21e5a2f3c3a71bf917861c884230589175e27584ed0f29172e16788408b730cec15045ad82da1e3a1dfc3bf0a8d08e621282388b57129451245a783d6163e1a486d28b1b07ac2c5c34f0da515ae00386ee830705b40c1456782da187a15dc2bb03b60d922acc1690c3d149e05083430a23115c2a444b5888600ca259ceb70a8d12ae2758a44892314f41a7855a88b7043c0b481b888af126c334867108220fa43164451898a14cc3684417869a384470285a488133ad40ce410783b2041c0c041878a8e19a42f58411030d101e3868450880721042a443eb8bda38221dfc6030cd10ef6222852a877729642508a4c861710cc185437589d6265a1b3c34d12b90d8e08a8e1686bf0e8c6fe430b822a14d471442fd859e045439642cd83d61b4a165c1d301b10aa6298861685270d34280429183d6064a138c4eb1309090e0e98208847b28442758a1283e7225c2758898830f384c228417981be16b205cc0df01710106020852681d7039c28840d1882e0faa067c3410cc902fe01f8490816b0ce433040b181da195a057c0dd061500262a58185005e397406a823903b60022054c1230e5d024e36a808f80fa01fc30f406b8a520c4a034c27f0159019e43589b5022a1e3a02ec20d056608fa013c0e90c01009621d827680370e341794013892a376a005c4d31015001e0348067000e024c054801b0016004c01281651801009606880bf085e0f4c057806900ce061c2ab806902ca102469040138016006c00380a90026009401c83d3015e009c047824307f201a4035805d091a22dc20484031a5e) (q (ReplayFast.packedGroup 6 0x12944544481821e231223fc3490f16062c369441b8836229a22ac52d0cb9106e20d84731109106e20d8455085221ea22ac39f10d9106e20d84711115106e47788a8832704540c9437f89d61fc2136c989022a1e1a085c10b04d90dde03f856886db12fc18a42ed85a20bb2193c4eb0ff50c66102838286230d1c0a342c785ae197a15cc48d0e1d0ade2998e2c856709040c2427381160a04351425386920d4c4ba424d882a177211dc05f047502f605e80c70411092e1238a2a820b041425a4219864609241ad89fe842b0cfc193869e83eb13c42768a6483df0cec54f41dd809e02920eac9eb1201074602180df031a1b3c0ba41cd84660a820cfc3ad035d060619c864e82ff0b7418e8127058d05c616e831d0c69051e1318330826b0d0c0da40f385ba0c7451540eb867e08c418d40d18a3a14a418840b3855a292a056c1151c3a115204bc5fb00d901de275895280e301a4559406d9cde01a60b482768023099c576400f89322052006c0e703b9001619e837e80070ce418c400181d6094c0ea8011000a31e40008b2b18e201b406d8b27179e017c73680030076204463b82fb01a100065958c7100da036c0618b27179e003c0348aa3154201fc040807d016600040068c7b190e31cc09982190dba15dc1398dd515a611fc09a809706ee164a002c06d01b631f4038836b01e601b406d8b27179e04cc0ea8001000901c6008806d018601a41b2400598fa2cac638806d01b603145938bcf00be12047508e6d02e215dc39b800508ba01dc0a383c303be3212008cc7d00da036c5938bcf165631c464081cd002202b45938bcf00e200ec63b80d1842a01b4061824a80e32cac6388c81039a2c9c5e7805f00da036c7368c8100da01c40788c7480e32c9c5e7807d18e60004007806902fe01c2056cc8118fa02b403e8c73001a0bec5958c7100da2c9c5e7800f00d203c463a836d02fe3a02056c2fb165631c40e6806d01b62c9c5e7805f09023a842e08e83165631c40e6806d164e2f3c007806901e231d463e82f506da31cc0bf81ee80db07d46428b27179e31f40568de1190600f448581f5190a10841058385049a321c644806900da0acc0e886cb18f613a4129800f15462a8406883e708ee0fe42d181c5039631d463984bd033e0602159cc7d165a31e415380ad049a321c0408b27179e017c12981f5190a37841598c8283a30744640424d83ea145464241f583aa31f45968c79054e2c9c5e780ad00be3224269841b0c4207d20eec2ab1d4107560e281cf166e31d20dec1c50dc100463158c78801f06f46428419001e2cb463c400f98fa02b45958c71039e06f4642846301d6003c2698c88801f003c00883c8837b1084017820a81d726d4644406980d22c9c5e7406980d231e403181bd01d632040eb81dd03b631d46388c730d7e038c03e81d5190a094c1268df10a0a117400d8c7d19060a9c159c03d1cd909360758c8103b6075c63a80e304a631cc03e806918f2018c0de824d0155094e20e8c88849b01a463c82a718f907560758c8103b631cc03e81dd18e201a463c81bd0832118c0b88c7c81d731f41268c7103aa31d407181d918e601f40348c790566018c0de80eb19122c742ef424d80d231e40de8ad50c55074e20085e080d301a463e40ad81ce03945998c7480d3034c63f8253049a2f3c63b82b70afe148426b8c8103a631c40ea8c7500d202b463d827d0571135e0ee8c7103a7074c64442b784a231f457d8c7683a7074c0eb84d718e9074e59e8bcf19020adc2f18c7503a631cc20e868715ab039463e44d7967a10740ed8c7300fa06f406a8bcf01c6135c4dac2ab18f9178e5e780e3190231f407585e3165e158c56a8c768d0f01f40de8b391dbd135e4da8c8500fa22fc76f845d007a135c64141f583ea12040028686967300ec59c4b3d84a631fa59ccc7f049a31da0bfc18902fd2cde0a88c709667058c5e74397856209bc1cb8502949701fc5254679880219e2597c24d18fd2cb612a8c7e9657055c63f4b2784be31fa31fc63f1565025e1a1809703750f1e71083c7164d184e57586128fe70d9c4cf47e793060d3449a47db91f226841a4895e8fb31f4c463835312191f4e1a7834d11711f463e887d30fb60d4c3f947d18fa21f641a487e6964f130426c41ef81c607ba592c9870f0a04544314b2395d6336a323c3230c8d2c860738564963f055c5464b1d883a1202098c04f02612c060298b00878b00541e24a73869e29ca470c8e112760d244c445398a7614e2405c1eb1c3d04b609683410932202a58cc4730411182e6e68e051b91138618c84e081130224042826c87030b44305414d870205341864b17831a07c258ac33b06f527d611889f49627111c1204b118a96252a587c33f04620a62088c2d502220baa585c34d15760b12057ce9d015d2c2607a81cf026d22ce32588b30a1a1342109c20d04260ba2583c4d10a1a0ba204ac09515952c1615a82a717351c1e0d380be8c23102c1d7420788161842065c52f114604543df402b840e250a00ec5510a5a00740158083017a032c38383b5047210ba580c52d0af52bfe6e4826305310ece01083b295f7039456a43bd877a00ca4f4c49b092a123c4f44af5854a02aa54fc52d0a962a7a35ec0f503821af2074c04b01d12bb61a982d706612bae57a8aeb15d92bde14480e11bed) (ReplayFast.packedGroup 6 0x1c413883230c6a050c089833f08e201fc22e8117065e09f4575818b052a0a5c6888d5b1aa603d409c8045041e08a208bc2710286043c1918167068601c431a833f02260cec136807f08ba34746a780f5027216842ba8117068e1afc0b6873110b91afe089833f08e201c41a1832f8e921d1c2508752822f347407a8d4f021e360c186832f049e35ec6b58295008a2c8c08b4635821239740ed86348ae312d444a43318eaa221a138c07f067e044c038883b08e220f4250884483cb13b443c4113822601c41a1833b03ca112c08a86bf0efe10d42b8877a83cb11bc19d8113028b09c44c1411384da0b4403883430d9e051408a81130e7e0d3425a8e11094e075425081e503da19a4339807d02ea1a442fd83f50b620cc457a8e8a8e7f1e4c3d984350f8215c62b886fc8da31eac27587ae828b1b3c2378071068605143cc84a10f450516367807108de09b40f584b5141e09b4367816d02891a6e34d85ee866f07ac55f414585a215242018669044212142fd861b066e022c0a246cf88de09b4238807106861b3c3688a0702da1e6a368c471068601c413682d1022a1ea42a486690822056c20184cf0f691b3e238834304da075436781150f711b3e136847108de075450b468b95760dc2136c46f067e01c4238826d0b2b213c42684a110ad09b61a1833f0d9e13ac315407f8d16112c19d833f068601fc13684710da204542ca884e8da3112c0388343067e1dbc39f882f0b96133c315468b868601fc345846f0ed91a2e19d833f068601fc136847108de24cc2cac1eb0b161a2a136c767108e0454237890680ff01c419d834300fe0cfc13685950efe1d0421a85cb0da213343c04595822a21740b6843505ae14dc2a386690bf60b1c19b84e3083509b6038833b068601fc19f826d08de2612136c5370a8e19a42fd84eb0f0209b40b6898e84db39bc237826c80ff11741a482d71b9a1b4c38486690ce6071407a8a8f0bf60fd47418dc90f160dbc2e2807f054a062c2ca80e70a36127c0f847559102128443f475182da2c2a0a2c263053504360a2810c8e9f1a2c177473d89d6106a39bc8370eaa0454458468b90ae1de408a893a84db2654432898904da1a2a36ec22b046600ca345ce1d0e2119260c38906878f14cc1e346458bf60cda318c3490f1517d60f582c48a7b137c13744d789d62802243c4eb125d0756154864e812f225c3a581eb10bd01c603884410686155432d85ff0c921454120407188de0d0c19f833b0d16025c36e807106920d343b288e1022a061c0ea407188e21cdc04b833b067e0d0c237868b00e2121c26b88db0a7a285226bc34308de025c39b8071090e0cec19f868b03d61d6c29e87a0890f285c0f587a280e31cdc36e809706760cfc1a1846f0d1611dc22e8071090e04540f5818714b9121e16887c90eca061c3848dcd0b2a135a038c7370dba025c19d833f068611bc34584410aaa1cf40f581ed03ca01c413e833b067e0d0c237868b0dba0b4404b845d0bfa18c42438e110ec5121e2fd860907e61a042fe84871c0619146ff849105d60dbc53b82b50be91cf6168847708ba1cf40e2865b02d22b142fe83f31c06121c34082eb0c8a124420e837c8e7b1d7408a818711e91cde19d833f068611bc34586dd012e11042aa83710c1217ec03846dd812e0cec19f834308de1a2c36e88450e7a11c441e81eb096a210a387c441048609da36ec09706760cfc1a1846f0d160d2436e86d30a7a1d4c0f5847111391b7619f88ab012e0cec19f834308de1a2c16b855508e2226c3a881eb0cb605a456388b4812f0cec19f809710c60cfc19d8097107221941a1846f0d1614f629e85550a8e19a432d85fb15611a3627589a686eb0dd44cc409786760cfc1a1846f0d16025c4d489eb067611bc1a1833f164a232c16885550cb605a4715878a812f0cec19f834308de1a2c2aa8441012e1d5c28388c2812f14dc2a389c90cd2025c136468b8d16241c4238767022a061c488468b88e21a2c42b873f109e20dc1a781eb0da62152345c45d0d1a1b7408a868a8dbb061c4aa86dd12cd1a3634688b08d171db43aa868b0d9d1b7636e82cf0a7a0fac40d87768dbb22c40c388bc8daf1de449d850712cd1a3649d89390eda1634499468b859e04543bc868d0ee21ddc345834f0e1219ec2c581cf151e13f427f81ed1d091b5620d86cf8eea045449b46cb926a2adc3b9429384420a4a363c18b05891afe3c0811513051a1e50e85070f8119763ec87da8c9f0d34559462b90a224d43b9850712b9086e28f85190a4a14a410d410982120612255c4ab1499189629b853111cd047608e8129006518862758a248ad306fc2b445e3837e2a021f6c1c1027500b61f68b12803f00b400f45df892e253a2eec32913e9170601b8af28b27062c564458189161892103c0ed040d05ee29a86d6803f007c0bd457f88420db21bec37d14ed15a606f8b168a43071c3c644bd8c3a160409943919bca0e440d98a910b4501ae28e806a883712f443088a71152106c42984b5858a3864708441b9152229c25a8e110cd217ec20d8899114212f443081eb0e9e07940f686c7094e12844488441091e09dc279885302d20d3445a86510cf60b64158837689d310cc22b44d78cd217ec3c544bd91420cac25e81e1051e1b5225ec8a7115214c420d8ac1113112d6445841b1132))) (q (q (ReplayFast.packedGroup 6 0x23544578759118212d40f58473119d071e278878880fb04d408b81d50a6e079c2a386690cce19cc2fd84110be60fd4166867b083a0ffc16b8e6f15da15cc18182ff00fa071c07d8211055a157429e858b05520dbc2fa818b0a36385c4d9453d92d613cc265853d09bb19ac29043ff92061da42c6891c859b1e4c4ba82cd139d079e0ea8537022e1374708867b0cd2199c339841d0bf617cc1fa83ff05ae39bc576857306060bfc0e38211055a15742df858b05520dbc0f3860709e6176c29e45bf82d21dec4b5816d12de132c548896c8abb384433983f50cf610743c789730b160dbc26f828303ce0dda1ffc3ff123d137649189d51376132c23889c283ab235446888af0eb2230425a81eb09e20754467422586a6384433485fb10d21c8411285a5044213743fb44e18d5a275226ec26315cd04d6570813483ab10a44664135822e16b40ea813509c2157426e89711c22199c250802512dd157623981d489c3045c2d681d5026a247c1ff891d094a11bc48c43ff885216fa09ac92313aa25d424c8dcd0b1e19a40f085fb0f1604940b481b5026a0d043fe822510dd07562d68537022e1abc1ff81d509ba25c42a384a5094219a44b6896f0bf6123c38b865a83ab0ffc08b85ad0d5e075426e896b0a6e151c3348429082211c42f344dd83120aa616b8dcd021212d438486690ce610742fd83f515da22d474582a50ab907564b982a910d614dc6e681d50b962724334867302d2043c2fd83f504e213843fc42a9892a0d041008123036a05a41548e6e87ff045c2d686af123e245c48183ff0bba21242c5818703c213c408784dc8d5f248c4ea89751b9a163c33481e10bf613cc278878b0ffa26c40b48343036f028424d81b68d5b13ac4ec45ad91a213ac469402586a638bc3c5816900491576073855c89bb19b448a400584060012261c11510350d861a985311c2219a433385fb0be639bc576816904ee10c416384c10986106c11284dd103102ce1a982d70a6204246e6858f0cd2199c33981c50bf617cc1fa841d15da0bfc74580e70165094e2d689c6822f045c460811704a6240a08bc117069229cc46a420b86c2082a34ec3470abd15c62b889d2816b04ac05a469b8186379a345c3bd0cf90a7e1a1829e877b08841704007800e0ef2165c007059509be003826e8663001c1984653800e1b7208ec0070239041600381048c93001c7444647800e2b421c7c007071d18ee0038a6c8c6b001c52f4633800e2522317c0070db508be003822e81b3001c06c4033800e00ca312c0071b95179e2f389688aeb13c42ba45e78bce25b2265c5350866150c3348411058e132c6fe461f84c61aea2fec1230cd916fe278891489cb1394193c4f3064d16ee48f84eb1241165616384cb02b50a7e050829e8adb15b44d5857589d626b22b8c4eb13ad15b627884ed13a10e9e4dc83a713a515ae1c383a88a1307fc1c1448b8916194a270c34914f6372205dc1b5016202ea1dbc3430531001e00386ed09d615aa170c343076d06060e281f0816b0cac05a818109c208a41708509129215b435784ef0e2915b627584f30d6914261958229016a14a42ef866486330cac18c44e1867204ac27044e593a213bc3fc445389e2247a207c4f112510ffe27987dc832f0b940cb42cb810a0b2a1f7c55307050f8e13f8cae86cb01c415040c7818e0d921eec5350c490ef66e581fc866322b41de426f889209ba138c201092a04d2137c447006509b610882ad04dd08a619f869c83d31ffc52b41c38a5a16fa084cdcd1ba61242066c1c302120334246802d14d9065601c80e30265064e4188912822705a4345407f85ca01d2038c34300fe044c238807f00e207a4138819312aa0654520816d022a2a2c2f485ef1c5e0f441144193832601fc03884aa8327064c138826d08960d0c0b684a10dad0abe08a8710832709c4136811503d207ac03f8071032616ec70186330e222a2c4a6426d83d207ac03f807108de283449c816d00fe07a449c82711616288a0f4c07f08e20cec4cd8071067601fc4c9807f067607a4237898683d309c403f8343067e0cec13e81e9122205b43c241e9889624443c286e3164a09b43888ab30c3e18bc31b82af0c760fbc1f8847d03260bb424f84a309ca07a41078376865f098c19a4271867e11c403f80711126226c25088aa84db17f431987108453193c1488a5c832b11bc50a41138f7e13ac3e2407f8226065403f86ac832f050c323404180823a34757419588de11c403f8113032a061c4994195822601fc23781970686061c0ca876c832f11bc089807f067619220cac1eb157e151c284869b05d504e655f8548822f29cc491411388e201c419f859508e201c419f807f022e22342378881022618bc38841138aaa0cfc038847100fe044c08b846f032a2234440816d0c7611f41ee81390cd212140cb808b07fe103c43b4195911a220421a839908a60f8c33881399c22227208bc11300e20cfc19d811710ba07ac2b84117822611c4038833f067601fc08b81eb0942219208bce1f0b7618cc388846f0661044e1a1833f022611bc3a2411386860cfc038874700fe1c441f186711c421d3203fc27102860cfc0898071068609b403f845d06760c8c31a811703c2058c35f85490cd2121409c816d0ae2217209ccd11182e065407a8139007203742b641178686) (ReplayFast.packedGroup 6 0x48c03e412d802204b44f88a01094a2792096c4f103ea28cc2528a52824300442fc4109821211c4008810908de26141a185371332150c33485fb024225fc0508457134e143c48786bb06a6051a090c01109e22672084c011131a04244ce84f1085225fa084c0111332033e25289a68023042400885370a8a199c6e886690bf613ac27787e1024220aa008c01108e2033c084812d0a6e15143338dd10cd217ec275865d0da604d40f5895114ae04860908dc8826b0aa43e0412d8a6e151433485eb0d1613ac2ee85370a8a199c6e88851114a182c090c4df0921042629b85450cd217ec27589a1121a1c8c26f8aec819f033c2388010810f021c041829c819f199406781090c2d033e2ee801100e2185c6e686690bf613b427588790b96088457f8120816708042fe4011816604b406785370022151433484110bf613ac27786cd0d4a20343f0847f1c2d02ce09a812d0166030e19480c30a4a198a096c0b308520852090c4eb0b1502ce0678011016614dc2a2866909d604b40ea8433024225440bdc4a512bd048629b8120825b24d411e85a70f3902ce00881350bba14dc2a286690bf613ac059855c8243182c27182c6821313ac2c5862d0b4e175a067c473026a0044067834102f5033e09a812b025a08541c88121019d02ce1cb81090165085633285dd026907960348290826b04d4133821506c213ac21481e486c310a4134421584ce04d429b85450cd2104410a84eb1112220c4358835085221e210ac267085213b429b80110a8a19a42e5822109d617ec33283430429099e09a801104ce0d8427580970b1e18aa1b0c267026a14dc00885450ce60fd427583610a0e1ed43d284a50f810d86508879d1c1a0d2431542698cb2141c2eb426789d604d413388971112220c21984ed0d0a149c43c426789d604d429b80110a8a19a42fd85eb059e172c11084ef04ce1b3440e880d08661f84228826884cf13b41a1868b042b2bfc496413588e604d20bdc4eb09de1a9419b881c826b04d400884eb02f607563d28337145905ee275817b012e163c428417b8a6e151433485fb0bd63824275817b0f6a11fc4a8417b89d6129419b87c0826b0044239853703aa151433485fb02f604d2059c4a5016505ee27584ef0aba20743f0860b04d2137c271817a83ab08540ea82e10a79085613e82150442172c27586c30d820d84452421588e60b8427584ed0b1a18b20eac2210b960852061c52f067e08a411886630a46049c15080c301490046275898b03aa260c29b85430cd2104470b810f0022099c0f1401183aa004429b85450cd217ac275885f0f022adc4c141d588e607521a0c12b04cf0ca411441b58cde0f3422f83d4824b0f0c1cc83d4802304940ea8201036a14dc2a186690822099c33685fb09d600444d04267889613ac2d641b5821e048c29b85450cd217ac2ca412583aa12541008537024a15cc1a081b502d20dd42398543120e099c33482d70c8915ce0ea8537024a0dd42a186690bd611cc2b94375840219b423983751305049629b810f024a048c416885a8b5b260c4c58973106a25f21bac4f112ed07561ba84eb03a916ae27587c28b2b13ac704885e8437180450c40c38186086c14c458d894a27e2133c90704ce1fa22c5c4ed125915ce4c187e90d06216a2aec80d0e1624fa29ec4eb0e5d048629481208a57152c703402d891a00b200fc02f003d0e4621e85de85bf0a9c57b423b81ca08ea0e6c4210721067e04f81cc8133026415040c987460e8449240c78192031a090c2df0242067c31d410989ee042227fc33b005513e646e883f0a0e1d7a0f4c5ab03d1026e1a1809b039909ee010822b04f5138650c85070f791186350868f0d990e5e1cb88f880ef01dc4a844539b9a19cc1fa896106de0e5c27987d0886b10d43ea84eb0fad10d627784f311ed08261048298866f0cdc6e642699b9a19cc1fa86670be614dc1a4860b0b1e2a6c1b78269149207b46fb43ff91e223e425288e28167265c059895080231fbc4ce801112190e5e4d08a651056257c133860a85531dcc154878086c3042427f831d9b9a19cc1fa8109083a162c4b081c509f109be137824086070b740958a968413014414e40d58856109406c40c5818a035410442ff9c0214aa166c7e109de256a156c4a5127d09d60b486e484a712242ab423581160a72117c7cb0a0e2012001c00302ba26ba0f4c1e9147908960188274825f07d44fc4121825e048210ac4eb111108464c584eb1319079e16882211081078e1bf81e282430484019411f823e001a0f1c93d0fdd07564d084a5131505fe11a817e838f0cfc16e8a99063a08bc0f1407d9c12106a00bc571026a01f42d684e1038e384433486670bf6005c2dd83530f1600940b68253016a089200bce110cce1da42398025002d071e27085ad0a6e01f409a8e110cd2199c2fd85f3038e07541a982d70cf61c2417f8e6f15da05ac0f38211083a073c29b84f309d609b41cb85d909823a0c1638461026d079e2fd8aed09be27420eac13500fa16b427081c71c2219a42f5891f122e2adc42484f30fba085448e8453122a207c250891a838f1e3c3b481c7002e13c43c4881f091a0d820e3c429038d045e21a859480fb04d408b807d03aa079c2398e1107fe19a433386730bf600941fa878b002e05b44b785f51389079e23982cc83ab)) (q (ReplayFast.packedGroup 6 0x75411484ed133a07d4708822d043a08541568950845b1ed425287a4845306d427681d50c2a28cc3de830b08e6286210ec889094a225a10ac6690ce617ac2fd83f50165075603a846f036a075430a41b580ea13c42758a0109e613ac116821d09e207dc70882150ce60fd41148e110cd217ac33983f50cce17ec29882310166174426684cf154e11bc4bc81b512d108c6495846f094a249a114c22910b108b6239821d80ea13c410e873d09d6141c4ee422990ee17d4425421d89d61e5a10dc11505de133c30642159c2219cc1fa86690bd61df43b587431d160b1420b85d101ce1582104c21d033107de3328ae70676157c18c81f683f701d439e41f784f60be2066c085019907460df81d083ab09a427041c9871e09ba0bfc437154d05f618f8b1482ef0c8434f414d86420532057c0af0b9105be2aa82a08017083416f800a8257055c0b741238faa13d446b4121891209da08dc1cf06f9030e0618820820b0bdc3d6826c81d729543df81eb133d01d609180eb00ea064a079c12d074d031e3f98a6680eb01d4075812080eb01d4090832901e6091c08286410636046c2a780c680eb05f42398121065205f4332807504b205dc0f4871e80eb04ac320822d072205fc33a82dd00061894319813f00ea10ac121825d02cd05f6332842908e905de27584f3104220cc0b8c4a5101d041611680030a5e05c407981430492093c4df808d02ce0bfc063c54105ba000c297817f02e2050c0638331020a00cc1ca846a82d705f403a41598a6a14cc518414782b2051a091c3290245056630c85f0828f186453140b987f602e209bc7a507861eea05acc23016a361209ac4eb1499048e091822904622c3c75c815f04c104b609681351435048e0018122826b0e7c1d189f6825b0e841d189de824700440c941218006004208bc54b04a502d61e98d8680573a4c5234003864a26bc001833902b209740fb400386720c942848339064a1a7c1928153000602d419283390a5e0e0c1bd842b084a045c19c8325070602d4015837b03c2207c1dc8123002e0d1c09086930259048609086e70cf613ac27784f7104904b61dd8a6a8243200c2a186cd0cde19c41e683e907aa12e41d18a5280570c940158339024226ba091c0b5092e190a090c15d03f614a428f8b58816b00ac05a8adb04a203ca05ac339064a0e0c1bd80cf062900ae05a8339005611d208bc62f053a05dc1044109807200dc00040d7946a29142568a66819f035c3f140c389d62072059c64f0d8e0672008c0110166042406780c3086902ce00880b30212033c3b0841b0a0e2a1a084c011016623cc46480cf0ec207ac09c40cf821210a40674109819e11c4059801111b2033c47f88e508e6237c7088669082220d446940cf802202cc067810911b2234c059801108de237c47b83a311fe3844334864b082213cc37e87d70a160b8411084d08213004405984f111ed033e059801111ca23cc25288fe8167042406780110b5610d405980c282130044084811709d613e208bc011019e04242d5820109d620fc46e8187021e19b421a410988e6033e00884350212033c00885490ce213ac1f488c711e2045c463867307ea048c33681e111f21f4c1b841098212033c00885490cd217ac275843511e220fc27c88dd0a4e143c1de82e88213004427588f1021211bc471411794de1d7a084c4a511f1033e00885aa80fb1ce408a880680db1ce408a80ce802314dc03e85450ce60fd433485fb00da0044084895b104e0d246e4828306dd0426008806d00fa14dc2a286690bf613cc35b86b30fca37244198453054a0c72067c473100d01f60f1806d80fa0484061812100fa09f4008806d0682033c29b85450ce60fd433385f30cd210442fd81091426254c16b83490c62372454d830106e207240b5826d0316176470b839a821314dc2a2867307ea07ac35c86d306922592067c5370a8a199c2f986690bf61ef43cf877505ae0d243188dc91536132c18081c901f609b4335813680db00440848537133a243c06789850996150c4c686690bf6045c4c8848d088201b44d341178822045a090c01100fa042409081350852106c16785370242151433983f5103604b408a8a131c1a0d2449b412d8a6e04842a2867307ea19a42fd812d083504d620d813508e6106c16785370a8a19a42fd881b08fe0cdc4a9413588e614dc2a286690ce60fd42fd812d8b961edc3ba83491b92163c1b781ed0ac9048620d82cf0a6e1e0c09084c31309048623980cf933211bc067898c8213004403e8121021217b40968135018627c209ac1eb0b1e24ba096c01100fa048408485ed09e204b40618a52825b13c40f5858f12b50426008807d021214dc2a286690bd6106c2f68ab704350426239807d0022048408485370a8a19c41f4879714de27c2084c01100fa048429b85450ce20fa427887bd14de294a03ec0110a6e0d0c08485450cd217ac2fd807d025a126c050866d037207840b486310da60d3c4b2412d802204d409681090a6e151433485eb00fa09c42fd81690c6224ba09ac1090a6e151433485fb025a00442f5807d04e205a431884f112b504b6096845d0022042429b85450cd2199c2f985fb04fa051c09a892e828f04b422e85370212151433385f30cd217ec13e801109e2256c09ac2d7069218c46e48a9b0e121374136407d821e) (ReplayFast.packedGroup 6 0x5d423b8a3e8037006c556405781b6168c556404b87f200546738401080a02546d08cb10b0e16240d3807b01be3a0c1ab80571aae012c0aa81b11a5a11745474057802a339c07b856903a2127429080ee809f2a3c696404b9b46019400a8ce701b609640e280431d7e29dc1518d2d03b2192201fcda3083e036c5b48b6b007e015c61c842f009e32c402580a70026009a02bc03f1b460054673806f01c6015c2bb857d06ae02ec0c481911962081c353814f0bfe34b205dc41f01b610bc25b818080af00540ca8ce6807f368c0f0801519ce355c07b818b037e00fc61c803901c602ec2e285c30ac639c4039817500ae1a9a05dc1e11b4600fc61c80e3002a339c6ab81bf0316107c06d81f1096e10ba051c629027500fe6ab841f002a036c21784bb007e32c402580bb0149025600a8ce707f2101405f8cb080af11dc6ef404f896e013c25f8d74809f01ec20c8065002a339c06d81c501be06442cf81f1054617143248e8303b2066c696403f802a339c01f807b0832019425b80f70396063c25f8d7501be15a40bc859f0b8609f41518e7102ea04f423b8265057a08946cd404388c603ba01bc1631871005602780151b42015c22c857a802b00540af8c39012a32c401b80dd097e35d40518da5082a0e241fe80fb1aae010c0818626808704046d2804307ca11dc0c241038ac6172207dc18d0559028e00a804f08e206c204ac0db002a010c0af8c3916d22dac05181dd012a363c01d84bf080a165c6ba8da5052a038c0e28415010236746cd82a51dbd025600a80db0086028c5b48b6b052e165a027cda3002a057c25f8d75009e368422c814b1a5a118c04a83ae809f005425f8d7502be30e40718da307a600f40398577029e0b7a021cb6b16d200540218cb101b6013c07d8043196200540d68b6916d6148a07dc013014d010e0218d57034600545b48b6b0b2d010e0818d7502be30e401b80dd0086368400a8189096e15a42e285c31d06069c04883f908b20ec40a5838d1a5a368c07d82c8820712fc00a40fd9b4e0aac6ce4043802a052c6968043031212dc25f8d75038205e410b8d9c81db170406e85d2819b036c1fc83fd0182171c3248da4802b03f46d0801508ea057422e815f029635d461c8d2d01c600f406680730aee2b4c1f682fb002d033600a815d1aea052c69681c102be30e4071847508ba03f406d8b6916d61a9c21085a30416369c6ce8103083a0aac45f8d57026203b409380cc8263126c0d1855681db30e4071813101da32c209dc2590b7903fe1fc85a281fb005423a801502be0ebc22e82e31b46052c696809502ba35d204acc39081632c42008da5012a104c1c580dd05e20fe417283c90b9207042bb83c115a60fdc282813b07ce03f407f853f098a13ec18b42e59872037401b84bc85c7015c2bd801581b6005422c85a31b46057c353846f04da118c16fc14b1a5906ce14480ae812b02542e0401587f211646d0815f1872112c0ae846f1aea005457886a6802b038c01e80730aee15e456983550ad60ea46d18385002a10840d9845d08d21414696421784fa0a041448d9b042e363a105c467041503c60c885cf151d03be0aa8d2c81b7036c6d340ed80f630e401b8ede81b7367415580ef187203b4658803700f603c46ba80db083a071476f41b98372098c2ac41b78686384425a834d0cd207842fd81b702d20cbc35d42dd85a20ef420141138226043c0ce85e91c5e187c2d24113893602841a1866d037207840894293869a028414986090bd617ec0ce845b15650a4e16281e1036e0b840b4829285af038c2cf42c780ea106a156c38907fa09344848090855303540da429d94f215ba137c4110bd6086a136c26d137a1bac37489c30a72246413789c104f70d3425a841709e619ec2b780e7038a1982137c91905a2270c29c896d1382005c2a2872109e619a411087f5063e17ec19d837b06222b9a136c07510cd02ce1fa83f107e602ca134c0f50b21099e084807283d3019404084131d41075e40e81eb0fdd00ae01581e9146d053e569862908c610641e282c8805707a401540d181b2053c0eb80d084b310646d1410d8c6a00cc198800905ca0432129c7c1114a045450e42358f8a045450f410b891a042a0ccc23505da088415082990116098c0cc85b70b4908d62f485ef1c5e0f442d2819904c608d2127c3a310e1092e17c89fe84870b8c125410d888a043202dc07900b504a609f807f0486059a02dc09f02520eb402d423185323ae4130422d83060042114c5eb0bf607da08fc22b0466047c329421d82be058c33641f7833a1204559418395c2030e008807509d6030c0c181f7083623fc40189650a8a172c33484cd08de0b1c51d81ef086e293a0fbc41b0186288428387c683071bbc061c4eb00ea087420d822903ee030c70886690bf617ac0c18ab70b960884573826315da24dc0f789530942252a0c1c33b0a0e237c0f781c31176060c47642298ec2030c20d8e110cd217ec2e5822115ce098c5768774818701d410e822909e613ac06184a1102d08a63558e110cd217ac33382290d1210d455b80250d6108a627984eb0fc9087621481f780ea1cf427881b5044213ac2e588d8836b06d40ea89f903ee06d40ea897d0f2a08744f781eb096a24b210ec075036a075443c81d5036a1e54239850713b5075603a81f7036a)))) (q (q (ReplayFast.packedGroup 6 0x46e34484350d420bf4366408b811607ca01fc5490ce60fd4334863d082217ac24280b9144e046c0f9886510ae1d4c364803f02b5046e2e8874e805303f4014408f811e0b5a083c08f04f500ee047803a8207023c2cf4101811e08ea006c08f001903fe0478ede81fb023c18440f1811e0c12055c08f015503be0478ebe81db023c7504019811e0062074c08f048903860478e9a81bf0eb431240db89422952066c3a1049d02ee05d8a0881831ebc2838a0a8177141c3d540b9948e13ac52740b181620a141448b7a81632d241408b4c814b1a8c13982851b2d024e0878030811f024c052808f09d638443954093814a023c708871c811f19a42fd8075012617ec275808e8127024c361408f8836023c36c40a78b363a2a052c72509d61c6a048c09103e5021e038808681472b7456f855680a70ed402982a0812b28dc49f834d131502460ce80768117174403b408985c208845834081889205aa039c323048500ee01d8ede80af02240e44017923e005c02b4067894a09b200bc2e713aa274c204801700ce11bc239826d094a272a00bc9d513a614c400b85450cd217ec390822100e625cc272807b95ce098c2d2834702f901ce4ea89d30a62151433485fb0e4208841a68417053a098c1db87f880af01d44354055896a01da027c5070479011e1fc81d4808707b425c403f82da07ac30d847d093e128c1b8837306960a34302403982d21942018c49b068602840dc829e804700c40118236806f05b4737403589be009e1a6867a8037124c24a81b4802b00dc61c801b006a3694040801519ce009c22e841508d234b407a81cf01fa00fa013c01b03be108400dc01b1aea054401b8039002a339c61c80271a5a03d401a8da51b460e2c20980811b4e073c16485a10b520da430e83e7079213ec01fc30701ca367201ccaad1a59009e00a8ce71a5a03d401a8da51b46104c0138da1006e1a9c0804037803603ba013cd2d07f2368c00d8d75004e32c401b80dd002a339c07a80351b4a104c00d8d75010212fc02b81cf01fa0c1a013c01b1aea2da45b58207035606a42ab401b81fa006c6d081c5006a369400a8ce70072009c65880df07fa02fc05c85870b06127474181bd151e022a013c0fd0036071401a8da5002a339c0138da3012207a40218e83007e1a9a013c02701fa00d46d2801519ce105404080db16d22dac02a845d08d234b407a807a808703f400a8ce70036368402381c5006a369404881e91caa158c0214039804e00e407e80351b4a006c6d08389002a339c0238415038a025465880a31b4602440f4804f1caa158c1b483e5073e010e0398acb008630e2051c0351b4a105400a8ce701b62da45b5805508ba11a405d8d2d0b42046c1b484b701fe0f9204ac38907fa02fc48483e480ab0bcc1c98023005e01542068557034a0aca02ac5a3014a02c4517404f81fa00d46d28415038a020403280911d7d009e01c80351b4a006c6d08389002a339c6ab847b0b2616bc2da8e8300aa09341fc83fd073e32c42f18c3902aa009c0748d2d04e2015c2904039802a339c00d8da1008e00d46d280391aae03dc0c5847b012a046201cc0910072013c6968155097612dc07e801519ce006c6d08047006a369420a81c5010230e402f82d71d4206242b1810700e617dc12086a7088e0bca027c039097612dc07e801519ce006c6d08047006a369420a81c5010203d435e8307031211742318da305e600bc1c982b2807f0554021804e807300e40ec80c11a5a024400a8ce701ea01841fc80fd006a369400d8da1071210540e28081060e3afc22e846306d2368c1f282f3093a12b41c88a16807303f400a8ce70036368402380351b4a10540e280810072024401f8c3900be3a842b18e8300e61a9c21080bb03bd00fe01f8cb101fa00d46d28415038a02040aa8acd1a5a09f40308e9b1b3902460738d9c807f03f400d8da1006a369420a81c50102005467380df07fa024401f40398036005401c80a314521752051c0fd006a369420a8081002a339c0aa8d2d01ea367423a845d0a3502562368592809711a40ef401b81fa012c696801b002a339c07a80351b4a1054040807b8a36367200dc45d0035012e0aa80399872038c00a8ce7007200d46d28415038a020407e8ede807f1c1c75f4035812a01ec65880351aea00546738191014e3684023803f07f2012c61c86a701d9025601a8d75038a01ec658801519ce107c06f80db0362117423480bb1a5a168407881a7096e0254217407b880a01ea048c0610117017c6968155187101ee01a8d7501b600fc0d884710b4500d601a8cb1083e10141b6403582c600d422e808b00f6005467380db18720374048818f1aae028c2118469059634b415180f5039e0c1c20e8da6814730e422e80a71b4200546d186a704ce028c2bb40919872037400a8ce7014e368402384bf01221a9c06680ec812300d400a8ce7014e3684023857f07f2024430780ba806b029c0b1803503621a9a01ac015014e339c0708d57031e058c61c8da1008e03b41fc803481c301ec00a8ce702a234b407a81cf0c8e0a8c0d88da304b2118c18380e11b39040616484630b5218742de40fb88e60eba077c1631ae902ee00a8ce708ba11a45848d2c814f074c20f8401007e0db46ba4035802a339c6ab818f187203dc06d81cd0d4e17042bb80350396) (q (ReplayFast.packedGroup 6 0x26000803b00820cec02581170042124c6f98009030622e40b6814904be2c6a025c183024d01060c1875f0f7a0b3c7088669000217ec298833b022e1dcc010872306a62bb427384788077000c0c188fb0006060c20d803b03e6000419d88a5094213b4010852b10f100ee0018183006310a430a4021817200ec2558011004213bc025894700960104018804b00ea223a025c4eb004101063ef803b0fd612ac25a85490ce60fd474580e70d52071401382ab004213f40704021808212ac2a4867307ea19bc1e786690bf617ac17d8531007600840c489911296205c25a8e8b004e071416082c3083a01d4025841b04fe1742028c5d105a20122020ca430042010424c803b0e0201d44c880210686252c149841a8083000401080411622004c028894700ea12ac2a486690bd6192c010884d00ee05ac49840518082103c4a340418956152433983f50cde0f3c33485fb0bd60bec29880210312014425a8e8b004e039c0e282ab083a012c13183b704421744020405180762642020c0750081012e1a689ed066a143416d82d902ea16cc2d8837901d202ac281806509b10106255803b0042223c42e81b712ad00f6708867307ea19a42fd864f082e12d4745802703960ac4073841d06ed00c625580211486384420487210cd2043c11085fb00621bc201dcae10043008452281350043012c01e80210a9202e43688215007615240208668804300f402580210efe141c0a2403d80ea223c03a803d09e210a443a404b88e600f2024c67307ea19a42fd82c51d162c844f6404184de24c201ec03d00422644275898e807b01d401e81f30f5229042a480b9042a01da01ec03d129613ac4a3403d80ea00f43a3889303d612d405c403d895600f434887ab020e02e201ec549042a02e2010c0210de61c34010c03d067605dc010403d80821c1403a81f3004200f405c817d06ba0d6c03b872104420aa2020c049008202e425286208093010425b854c808301d4020841b09d6223a020c46f007a030427580bb007b008437d833b02ee1bec010807511261ec44a680b906760c8458a828f068e078401e8a0d08de200201ec115033100ee2838a088043008425580c311d602e42e58e11007a08843348ae70bf6098c01d403d902602e42e58e110cd20a1c2fd803b95da251a010c0751126030c447401d83ea135c4fc400d80ea2292000c00102aa000412e825f003a00345a8401d82be0002006c00102c60004010801d04ae097c00b83ef007606245c585510aa62eb457e8ba10146005459a82ab00c2073c20e804901ea0834073800d01de03f4241859c8077000400e85190a26097c12b83130aa2154c0088ba10146133c06540218002097412b825f0aa2154c0b181bb0aa60a845c58abd00420aac5828b76804301041fc80470ced00762968610800314b401d801d0a2e144c1d7842902560e3402c840b0af600842a9805302ca058413c80b100ce042423a845d02ae03741fc803d038a04cc0578577154a00045698a76807b02bc555403b803a0594033804b011200f4598815701ca2bbc5a181cf0556107412d803b165100f601e801707a610a405f81c501c610b425b805f01da2f1c155841d02c200ec0478ae516b606240c88051158503b601e80ed083a105428a8bca81db071408080ed055609545bb40ed838a038c07f40bf838a038c5cd841d01fe2c1412a8b648113019c00e81650a5a11d40ab845d02c2022402f8b3115de2b3c07281cf14ee2d0c74182ab083a03b2044c01d02c2019c025803d01c607140448ad915d20aac20e80fe81130714296847508ba00740ab806700be06542bb856315a629dc57c81811619012e0b2852d17222cec072804b085211d40ab845d02c22c0c4748ae28097012c04484150bc22eea044c16516762efc0e28b9101ca0aac01d825b16ad012e0b28b3b038a2e4402f8bb908322efc0068e8302ae2c0c231816114ee2b8a00ec151166a03cc033852d002e00742148427075e2e841e9804b1749007600b81c51716039402f85510aa614b423a814b08d2050400e80a3174a0f4c5d083af08020fe404480d5175202fc15186e10b0505460a880f380ce03cc01e8afd1716073c5d682ab083a2e2c07280fe81e703cc0b980670a5a2e2c5d08b01071a0ebc02c8abd07f206cc5a840f380ce03cc296847481e7154c34f852d08520ebc00b85130a322e841e980f3174a0afc189801080cf2c7c0c58a750a5a11d40c68a9508c6019c546418d8a5a11d421483af152603cc00b83b90319062e58f818a831b15241f083d88317117453a8a8d039e0184544816502c229f45388a771d062a740c0c41d0019019e54a841900ca2a242968429097e0ebc53e8a93038a0e1c54e800d1caa0f2412a8066819714b40658a1a82f30aac02040b181622ae4557827f1569037607280dd157102265d0840b1579019e5418a9509a62a7200bc017085215b200bc0170ae201d42a486690aea0c9c27589cd13b2106c044879104de019c4db408980ea106c2a486690bd6192c050834302f226dc0c380890a2105e64ec806788de019a0a7c4b503c2053a083c531020d05ae0c3852701131134044414f869a07da09ec4e10835013e0f9804f0f6904ee3658736826307cc2d280768247172c09140a58d4602941f18cb880a701640294127836a08842e585ab11ed) (ReplayFast.packedGroup 6 0x7ec2e882d1002e10441af8535000a199c266830f087200a4346822d0a9219a42f581fb0ba2088c1138111002e19cc1fa82fb14421ca423980fd14d2296c2e683c31c1a01741e34029891a152c030803e800b07ec2a486690bd6199c01080290ba200142668052800b07ec2a486690bd600a42fd803f004a00142088017004222dc02c8055045a00fc23781fb0a9219a42f585d1044219cc03680b309d601344c6406d88de13ac51d4059845a152433485eb03f600a40ce810f0bf600fc01280050822005c01088b700aa016450283230286008c0b340598a9219a42fd81fb005200840b68ab3068e00fc2088017116e19cc059855f02890156275879f08de1e9a026c31f00b100a6014846f004213ac4a084ad12c900160af8004805315243348411002e008445b8054800b00142a486690822005c01088b703f601bc33783cd0bd60f6c27584cf0ba224da002c22d000a00fc21f81630cda0c8c09f807f1cba076c12b830c800b01bc0028399002e152433783cd07b500162a486690822005c01088b703f617ac01f80050442013411584eb0ba2001c49b4005807e00140508185007e08b417d85490cd217ac0fd801705ce0284191866f079a17ec03682631d7200541098a7f068e169403e82eb19a60b54014407d8646055403581af09d61b52031ceb9064601cc125402980de0f6c031839d074a03f401485a1054e0bd40aa8d3680db08b4191803f0a9219a400b81fb0bd60bec13e8257002a018c109806d1b5e33cc6d68d5b073a0e9415380f7005101b62758104800b00fc0b7803f03f60b9c2dc85490cd2104400b8021116e17ec11c8391028a0b8414d826309d6001420b8936800f125c542800680cb0e641ed4059867608c201fc03f0306152433484eb128a13cc02c806480d32b840da406580ea17ac20d87e510420674570807d08de05c202cc075063e152433485eb04d6106c3f2806d0339014e29a817e807f00fc2f5854909e601d41bf84eb0d1220cc02887e4807f19a42a4402f85560382011c471007600bc03a846f0a9219a42f580530042008c110808b094200fa011c0030646008c0b180710461014e01d802f0d3626fc0628059004601c40018053036a0264246870e80a7065c329802d06d900be0018073004600ec0178233036a027c1b2402f80060194017844500a5019600180590066110c0fc8205043203641e5864c80b3021c011c07508de000c2a48669090a00ec0f0802305720084032805900ce12840f9823d0f6a045410440678d0e2292032c5490cd21044279806509421cec3e782af1011019627985490cd210442f581f3047a086c3994059845e1cd2011c003028600ec0da832300460164128806a80b3000c029c5e50c9900ee0018059015208040f9807708de08f401d85490cd210442fd85eb03fe078403284f309e2019c029815b004a27a44bd814f13e5019e2f584cf01150196100805903c207fc01b405983c204e202ac4eb126d00ee0ff820103c201c401d84f30272014e41180550fd900ee2a4867107d212e401bc99700aa295a00cc0190076267c27f80588033295453380530076267c00b895d006e01942a580190f7e11bc50d80ad025a1234030819280cb299c06d802080c30cec004403b807600da02cc4290ced00ee02c80d712ba0164010836b14ce11c401d87bf01d61d4201dc4710076299a02cc36b14ce25740638059146a01842528a5480c314ec00c87bf00ea228c032812102d20182032c0190f7e228c05986810ab60b44218832d09b6298a030c04108e6286a02cca6706d62574063803706d60064030863f070205a454880ea8033064c00c8065133e152c5338013007500665338a3500b2257403a88a305a201944cf834d0a76123c0c484770e3212c403385eb0bf60bac17489ed066603dc022820f02d205d413b85af0862006432f84c714c5019e25884af00ca267c1a684b70a76062438c86090cfe0dc41b7855b01ce0aac08140658a96123c19e800880c31efc08a8a1b00c211cc52a40618f7e045450d87cd094a299a02fc0690c7d00ee03a8a5509420d9c1b58021091e110413b803b028d016652a8053894a28d201dc8a302d225744cf803b0226140414588288083045431f403b814e193a01bc075114500962e8819d0442024a000c0010219004e0008012801300042ab4005910e1e8c2b3893a8007004400184730306001436f8009000600dc1ee803b0a8e199c01280410097129403b4041830624fa01dc18307fd00de237800380060014570811a8013060c01d803715c200243438053008100262148008806f11cc23781830055002657081b50442060c00281230075001601d800515c200dc0da8221030600240da82210306384433485eb00960efc33e88f111ba07bc029c4a10041012e0da82210b961d7a01bc00115c2001419d803b03060cac01b868700820a3c58a81f90942008404680b7021501060c188f10f6a0bf411e403786560cec58a808d038500262e588f8800b002401b8e110cd21254101833b0076060c00283470cf608a44ad84f712b100de004818300022994101833b022e004c1478ad70042033c214835913f20f7c12f81a0801300ec0c18003001223e41678537103611cc129400980020cec01d81830006010408b8021001238444fd86690bd617ec01b84730275))) (q (q (ReplayFast.packedGroup 6 0x404280830d2a1b1417780bd15d5009e00884970a9219bc1e6846f002e0004014805b004d00a654286ff024a1c4a013c011000611bc5788027048e00a4008847300060c8c2a486690bd6005c007800d00ea0004087845902ba057c08e8091016a00b404b8021094206744af40298022009c23980110006091c1c880330c6a0924237800101aa020401540278022000c19184970a9219bc1e6801704c201bc0af815500d601940fe401f8646003c0068261048e04a4019401b848e01aa007c01b002211bc0078001003e01d44448a3309de203416e893e801f0004013800f0a9219bc1e683991b8e005a013ca61094a2942007c0270022003c21e843b003e126411c801f0022126454282e10a521474001809d0c4a091c5548e4d043d009e00f801109322a14012811f087a003a012c2210002152433485eb00ea009a00fc025003e004421d84990cca026c00783b300ad009601080110a92003403a80010c2a11bc097802509da2674021895a804b000425689e2801b0094010800d0a9219a42f58075002200041668689033a043c24586790b01009e16685d10d11009623b801b00220004237802a803711cc008400d80060cec03a8549063e19a42fd84ff001a088402282990462098c75c814d068e169400d8130801b13fc2a486690bd6004423780750002022c00d85d111121294006401b802211bc000817b127d004600d80290062000401383430a9219a42f585fb006a00e40878011014219b401281e103fe00ec01b84e9127d004600b80350022152433480010036009c01e82210bf600a40188657005e04bc57083b7094a098c03180950b4900f62a48669082217ac018800105d21744287844f073e24b201ac027002200d4014832302a6004a01ac0270022006c19185490cd217ac00b80290686125457085fb0062000410e80fb006a0e7c4fc897d029e24b201acba30025004601f8010804f00f400d8075000204f401380750002019a013c0110062009c01a85070852175a01ac5490cd217ac0188075000200d43da4027805200c40008507004d00f6000801b005200c403a833b09fe019c09e8e110cd217ac20880031286008c01e804f004f009c3b9401b8002287437c803f13061f9c298802904fa19ec311856f083a071400d403f80520cec27f84750046250a014c029007d010e33485eb00a100a62a486690bf617ac00080310dbe0b3457085d105a2078c0148048807f01d42304039830e00c601f827d006201d40008039008a010c30a4045807201d4000841b0d3a19ec27b889e808710a4000807510be384433883e90d8214c40f98097008612a4253873109660d44070403980020032018c075000200c401c403f80ea1a2201ccae100ea00044288001001a01d4000885f0a6201d40f98001069a12942a384a1096a19ec33486730952129c01081ed0bf60fd42478e8b05561b0444480e10cb60a0c01c403d80020d8c545893e806b045404840278bae384433485fb000200d43c084a5004e0d343d284df09420cd413a8020806b384433485fb000201d43a58721044201ea00ec0010c2a0074390802f8b16256a014c03513d900162a486670c7219bc1e782fb0786135426c8465056a08fc6e78268800313c40148005000200fc017834308de2b844c08979007a1154252897a807b152c2568020805f030c00084eb000a00fc014803d03de01d44978021000a11bc000802f10fa12b4439403d836a08844c089050e42216419f8302805300a40008486805300a4000800508de112c0fd82d1005e062437b89e70a6a15244fe881b0cce130415b8045061e088c21c80f901e2166408c402f800206d40f385488053384433983f50002001401f846f04fa13ac37a89e5125e0b147458027096212bc00dc0e7005d001603a80050a9219a411084f109d617ac000841b0ba224ba002c5490cd2104400080170052008445b8005047a13c425089e0800b00142a486690822005c0148021116e051403a803f000206d41a185fb0bd6006c278887113c2053c4924029807e00042a581b50686123c0044005802e152433484110bd6192c000807500d2088401484d10caa0012014c0cd0ba20322002c8b30e59000600b81fb0a9219a42fd85eb007e00a42758001004a250423783bd126e0e8c4594001807a13ac014800503f608b42a486690bd600fc01687750d321e9c0ce8071021e01cc0cf84c9000100f62758005091a152c0fd85490cd219cc01f803d08de09bc0268a20807b07ec2758029000a152433485eb007e09f44a087030a0e1744501822303de084401e8a3a805313ac01481fb0a9219a42f5803f00a6180c0ce804a80a700a42a486690822005c1af800503f617ac01f810f00a6174402a405380a600a401f822105c21f1a029c0290a9219a4208801706be00140fd85fb0bd600fc13e8053021e13ac02a80250ba21e7c34b8223007a07bc3c14055926e012c24583991165014e01485490cd207ec2f5803f0c060674275804b877a1dd2014c5490cd2104400b835f000a12342a581fb0bd61214339803f005213ac026843b0096043c0ce81ef121e07942398076809b24dc05980610289012e0fd80290a9200142758673007e012c05981ef0a9200142458399002e19bc1e68dc71345012e239804a805300a42758964805313ac2a486690bd6) (ReplayFast.packedGroup 4 0xe0c980018022003c00e81b500060c8c0008153092e0014006807500490006008800f003a06d4001832300f2057c0aa8001035e006c003400182aa004400780030646057c239846f000a2b3403780150016152433783cd002e0034000839907ae04dc30981d7000a003c566801d0006003412b830d0576029200ac163003a000c19182610022003c00e81b50006125c0118015075a0eac2a4866f079a005c00082470052047423980df0856007a00ac00f003a06d40088497150a000c191800d08562c64212815d01a603440d7400b8022003c00e80030646005c0028d6b08de2bc46c38027016a2b3412b8d891afa329c0058014804f00746b5800f008e00142c28d891afa05e46534025868a002200ec025000b001400781b5044201d400e400580560044239800f000611bc013822b0442152433485eb002e01d4000808b006200bc0b480050e9617443b940058002056403a85490cd217ac045867107d2121401980350ba20ba449f89590a1a143c1698004806b0034000800f00ea025c25c4033801a01d400082ef0522217a018c0110a9219a42f58485001e003403a8001021e0474177802d10be1d2c428880b004100be013823304560044015862500060e4403f86528057004423980030646009c11085490cd217ac007800d00ea)) (q (ReplayFast.packedGroup 3 0xb1c0038005002e0d3400d80190042005400f80b3008218dc0b48a911c2e002a008c019004200540028017000e00441a780750836009400f8023080e003c00584890882017c004402580ea106c0028017000e00441a7801d02260022011c005002e001c00d801f07d5006600180090032006c0038005002e0d3400e8113058d006600a8007000a005c1a6816d00820b1a000c0010031007e0008234803b00040a3401b80021f1200bc001134900560008a1e8023000447e400f80022962006c0010e4d002e0008a38801300044b14007800229aa002c00114d600141dd84ff00050016000854b00060cec004848d028d) (ReplayFast.packedGroup 2 0x613ac0004003800611cc0018007001e1294237800a8007000c00280170026003c00f801b002200640108015000e0034000801d001200b42fa860904de071c20d401f803200840028017000e123c1a1801d00120a4c1634013803200842a580130012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26477 : (runProg 6 (evenMask 217) (s26477,get4 s26477 0) p26477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  intro h28 h30 h46 h47 h54 h64 h76 h84 h93 h104 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s26477 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5264 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),(R (R Z5749 u117 117) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u104 Z1951 104),Z6749,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3609⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5375,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5976,Z1079,Z1079⟩,⟨(R Z2342 u111 111),Z6892,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3886⟩,⟨⟨(R u65 Z418 65),(R (R Z5508 u124 124) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z6200,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2842,(R Z7130 u28 28),Z2842,Z2842⟩,(R Z4603 u115 115)⟩,⟨⟨Z647,(R Z5607 u127 127),Z647,Z647⟩,⟨(R (R Z1657 u88 88) u128 128),Z6460,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z3359,(R Z7437 u88 88),Z3359,Z3359⟩,(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z5294 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z5785 u117 117) u127 127),Z864,Z864⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6782 u88 88),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3658⟩,⟨⟨Z293,(R (R Z5404 u114 114) u117 117),Z293,Z293⟩,⟨(R (R Z1128 u88 88) u118 118),Z6030,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u47 Z2404 47),Z6932,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z4214⟩,⟨⟨Z476,(R (R (R Z5528 u93 93) u100 100) u117 117),Z476,Z476⟩,⟨(R u76 Z1426 76),Z6266,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2958 121),Z7194,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4693 u115 115) u117 117)⟩,⟨⟨Z683,(R (R Z5642 u114 114) u127 127),Z683,Z683⟩,⟨Z1724,(R Z6538 u28 28),Z1724,Z1724⟩,⟨Z3424,(R Z7589 u28 28),Z3424,Z3424⟩,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5323 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5821 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2121 121),Z6812,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3754⟩,⟨⟨(R u71 Z320 71),(R Z5431 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,Z6068,Z1184,Z1184⟩,⟨(R u57 Z2509 57),Z7009,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4289 u114 114)⟩,⟨⟨(R u76 Z526 76),(R (R Z5555 u93 93) u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u126 Z1545 126),Z6328,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z3060 121),(R Z7251 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4939⟩,⟨⟨(R u7 Z710 7),(R (R Z5678 u100 100) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,(R Z6628 u119 119),Z1771,Z1771⟩,⟨Z3469,(R Z7748 u28 28),Z3469,Z3469⟩,(R (R Z5046 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5348 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R (R Z5856 u114 114) u115 115) u127 127),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u47 Z2202 47),Z6848,(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3839⟩,⟨⟨(R u7 Z337 7),(R Z5472 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),Z6136,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u54 Z2725 54),(R Z7081 u119 119),(R u54 Z2725 54),(R u54 Z2725 54)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R (R Z5577 u93 93) u115 115) u117 117),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6400 u119 119),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z3319,(R Z7356 u28 28),Z3319,Z3319⟩,(R Z4962 u117 117)⟩,⟨⟨Z758,(R Z5716 u127 127),Z758,Z758⟩,⟨Z1885,Z6723,Z1885,Z1885⟩,Z3546,(R (R Z5229 u93 93) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5276 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z808,(R Z5762 u114 114),Z808,Z808⟩,⟨(R u104 Z1961 104),(R Z6753 u88 88),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3615⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5384 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z5986 u88 88),Z1088,Z1088⟩,⟨(R u126 Z2377 126),(R Z6900 u119 119),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3947⟩,⟨⟨(R u65 Z430 65),(R Z5512 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z6208,Z1375,Z1375⟩,⟨(R u57 Z2941 57),(R Z7151 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4636 u117 117)⟩,⟨⟨Z652,(R Z5616 u127 127),Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z6492 u119 119),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z3376,(R (R Z7452 u28 28) u119 119),Z3376,Z3376⟩,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5301 u114 114) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z885 u20 20),(R Z5794 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6786,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3666⟩,⟨⟨Z297,(R (R Z5414 u117 117) u127 127),Z297,Z297⟩,⟨(R u7 Z1137 7),Z6040,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u47 Z2411 47),Z6938,(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z4221⟩,⟨⟨(R u76 Z481 76),(R Z5534 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6294,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u121 Z2963 121),Z7207,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4717 u117 117) u127 127)⟩,⟨⟨Z692,(R (R Z5652 u124 124) u127 127),Z692,Z692⟩,⟨Z1734,(R Z6546 u28 28),Z1734,Z1734⟩,⟨Z3430,Z7612,Z3430,Z3430⟩,Z5029⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5328 u93 93) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z5828 u115 115) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2128 121),Z6823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3763⟩,⟨⟨(R u71 Z325 71),(R Z5439 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6100 u119 119),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z7045,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,(R Z4309 u127 127)⟩,⟨⟨(R u76 Z574 76),(R (R Z5561 u93 93) u115 115),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1554,Z6354,Z1554,Z1554⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7271 u119 119),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4945⟩,⟨⟨(R u7 Z719 7),(R (R Z5686 u100 100) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R Z6652 u119 119),Z1791,Z1791⟩,Z3495,(R (R Z5056 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5355 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,(R (R (R Z5865 u115 115) u117 117) u127 127),Z1038,Z1038⟩,⟨(R u108 Z2224 108),Z6856,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3859⟩,⟨⟨(R u71 Z361 71),Z5481,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6166 u119 119),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2735,Z7099,Z2735,Z2735⟩,(R Z4477 u100 100)⟩,⟨⟨Z599,(R Z5587 u100 100),Z599,Z599⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6410 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z3324,(R Z7400 u88 88),Z3324,Z3324⟩,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨Z773,Z5725,Z773,Z773⟩,⟨Z1895,Z6732,Z1895,Z1895⟩,Z3563,Z5237⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5284 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5768 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6758,Z1977,Z1977⟩,Z3633⟩,⟨⟨Z269,(R Z5393 u117 117),Z269,Z269⟩,⟨Z1107,Z5996,Z1107,Z1107⟩,⟨(R u126 Z2386 126),(R Z6906 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z4089⟩,⟨⟨Z446,(R (R Z5519 u93 93) u124 124),Z446,Z446⟩,⟨Z1390,Z6236,Z1390,Z1390⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7178 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4675 u114 114) u115 115)⟩,⟨⟨Z663,(R Z5628 u117 117),Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z6502 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z3385,Z7494,Z3385,Z3385⟩,(R (R Z4998 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5308 u117 117) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),(R (R Z5802 u114 114) u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2083,(R Z6795 u88 88),Z2083,Z2083⟩,Z3708⟩,⟨⟨(R u7 Z306 7),(R Z5421 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z6048,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u47 Z2420 47),(R Z6961 u28 28),(R u47 Z2420 47),(R u47 Z2420 47)⟩,(R Z4236 u115 115)⟩,⟨⟨Z491,(R Z5543 u93 93),Z491,Z491⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6306 u88 88),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z3019 57),Z7220,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4929⟩,⟨⟨Z699,(R (R Z5662 u100 100) u127 127),Z699,Z699⟩,⟨(R Z1760 u100 100),Z6572,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z3446,(R Z7646 u28 28),Z3446,Z3446⟩,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5334 u93 93) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5838 u114 114) u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6832 u88 88),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3818⟩,⟨⟨(R u71 Z329 71),(R (R Z5448 u100 100) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),Z6112,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7057 u88 88),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5566 u93 93) u114 114),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1562,(R Z6362 u28 28),Z1562,Z1562⟩,⟨(R u126 Z3205 126),Z7300,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4950 u124 124)⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R (R Z1816 u100 100) u115 115),Z6714,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,Z3503,(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5363,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1049,Z5958,Z1049,Z1049⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6884,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3863⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5488 u114 114),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1326,Z6176,Z1326,Z1326⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7107 u88 88),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4514⟩,⟨⟨Z618,(R Z5591 u100 100),Z618,Z618⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6422,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z3337,Z7404,Z3337,Z3337⟩,(R Z4972 u93 93)⟩,⟨⟨(R Z780 u12 12),(R Z5734 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1920 u117 117),Z6736,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3570,(R Z5243 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5290 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5775 u114 114) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6772,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,Z3647⟩,⟨⟨Z289,(R Z5399 u117 117),Z289,Z289⟩,⟨(R (R Z1124 u88 88) u118 118),Z6006,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u126 Z2393 126),Z6911,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R Z4108 u117 117)⟩,⟨⟨(R Z462 u12 12),(R (R Z5523 u93 93) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1421,(R Z6252 u88 88),Z1421,Z1421⟩,⟨(R u121 Z2953 121),Z7189,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4685 u114 114) u124 124)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5634 u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1712,(R Z6512 u88 88),Z1712,Z1712⟩,⟨Z3412,(R Z7515 u88 88),Z3412,Z3412⟩,Z5013⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5314,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R (R Z5812 u117 117) u124 124),Z917,Z917⟩,⟨(R u57 Z2097 57),(R Z6808 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3716⟩,⟨⟨(R u7 Z316 7),(R (R Z5425 u93 93) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z6058 u88 88),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R Z6982 u28 28) u88 88),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z517 u12 12),(R (R Z5549 u93 93) u124 124),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 Z1539 126),Z6316,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z3029 57),(R Z7240 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4933 u117 117)⟩,⟨⟨Z703,(R (R Z5670 u100 100) u124 124),Z703,Z703⟩,⟨Z1765,Z6602,Z1765,Z1765⟩,⟨Z3452,(R Z7705 u88 88),Z3452,Z3452⟩,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5341,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R (R Z5848 u117 117) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 Z2177 108),(R Z6840 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3825⟩,⟨⟨(R u71 Z333 71),(R Z5460 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1253 57),(R Z6126 u88 88),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2637 u52 52),(R Z7071 u88 88),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5572 u93 93) u114 114) u115 115),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1579,Z6372,Z1579,Z1579⟩,⟨(R u47 Z3231 47),Z7325,(R u47 Z3231 47),(R u47 Z3231 47)⟩,(R Z4954 u100 100)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6718,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,Z3521,(R Z5221 u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5367 u114 114),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5966,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u47 Z2308 47),Z6888,(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3875⟩,⟨⟨(R u1 Z396 1),(R (R Z5498 u114 114) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1340,(R Z6190 u88 88),Z1340,Z1340⟩,⟨Z2837,(R Z7120 u88 88),Z2837,Z2837⟩,(R Z4565 u114 114)⟩,⟨⟨Z625,Z5599,Z625,Z625⟩,⟨Z1638,(R Z6448 u119 119),Z1638,Z1638⟩,⟨Z3352,Z7416,Z3352,Z3352⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u76 Z790 76),(R (R Z5742 u114 114) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1924,Z6741,Z1924,Z1924⟩,Z3589,(R (R Z5252 u100 100) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5266 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z800,(R Z5757 u117 117),Z800,Z800⟩,⟨(R u104 Z1952 104),Z6750,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3610⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5376 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1080 54),Z5978,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z2344 u111 111),Z6893,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3931⟩,⟨⟨(R u65 Z421 65),(R (R Z5509 u93 93) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z6202,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2848 u56 56),Z7138,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4605 u117 117)⟩,⟨⟨(R Z649 u93 93),(R Z5611 u114 114),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1658 u88 88) u128 128),Z6464,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z3372,(R Z7444 u28 28),Z3372,Z3372⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5297 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,(R (R Z5788 u124 124) u127 127),Z873,Z873⟩,⟨(R u71 Z2016 71),(R Z6783 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3661⟩,⟨⟨Z294,(R (R Z5406 u114 114) u124 124),Z294,Z294⟩,⟨Z1129,Z6032,Z1129,Z1129⟩,⟨(R u47 Z2405 47),Z6933,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z4216⟩,⟨⟨(R u76 Z478 76),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6268,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u121 Z2959 121),Z7195,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4695 u115 115) u117 117)⟩,⟨⟨Z684,(R (R Z5643 u115 115) u117 117),Z684,Z684⟩,⟨Z1726,(R Z6540 u28 28),Z1726,Z1726⟩,⟨Z3425,(R Z7590 u28 28),Z3425,Z3425⟩,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5325 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R (R Z5824 u114 114) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2123 121),(R Z6818 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3756⟩,⟨⟨(R u71 Z321 71),Z5433,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,Z6074,Z1196,Z1196⟩,⟨(R u57 Z2512 57),Z7040,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4291 u114 114)⟩,⟨⟨(R u76 Z529 76),(R (R Z5558 u93 93) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u126 Z1546 126),(R Z6346 u119 119),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z7256 u28 28) u119 119),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4941⟩,⟨⟨(R u7 Z713 7),(R (R Z5679 u100 100) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,Z6630,Z1773,Z1773⟩,⟨Z3470,(R (R Z7753 u28 28) u119 119),Z3470,Z3470⟩,(R (R Z5047 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5350 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R (R Z5858 u114 114) u117 117) u124 124),Z1023,Z1023⟩,⟨(R u47 Z2207 47),Z6849,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3841⟩,⟨⟨(R u7 Z339 7),(R Z5475 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z6138,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u54 Z2726 54),Z7095,(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z4461 u124 124)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6404,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z3320,Z7370,Z3320,Z3320⟩,(R Z4964 u124 124)⟩,⟨⟨Z762,(R Z5719 u114 114),Z762,Z762⟩,⟨Z1888,Z6724,Z1888,Z1888⟩,Z3547,(R (R Z5230 u93 93) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5277,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,(R Z5764 u117 117),Z811,Z811⟩,⟨(R u104 Z1963 104),(R Z6754 u28 28),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3616⟩,⟨⟨Z247,(R Z5386 u117 117),Z247,Z247⟩,⟨(R u54 Z1089 54),(R Z5988 u88 88),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u126 Z2380 126),Z6902,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R Z4065 u93 93)⟩,⟨⟨(R u65 Z431 65),(R Z5513 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z6212,Z1384,Z1384⟩,⟨(R u57 Z2945 57),Z7152,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4642 u124 124)⟩,⟨⟨Z653,(R Z5619 u114 114),Z653,Z653⟩,⟨(R u1 Z1672 1),(R (R Z6494 u28 28) u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z3378,Z7461,Z3378,Z3378⟩,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5302 u114 114) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R Z5795 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6787,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3668⟩,⟨⟨(R u7 Z302 7),(R (R Z5417 u124 124) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),Z6042,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u47 Z2412 47),Z6939,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z4224⟩,⟨⟨(R u76 Z482 76),(R Z5535 u93 93),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6296,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 Z2964 121),Z7208,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z693,(R (R Z5657 u100 100) u114 114),Z693,Z693⟩,⟨Z1743,(R Z6548 u28 28),Z1743,Z1743⟩,⟨Z3441,(R Z7617 u119 119),Z3441,Z3441⟩,(R Z5030 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5329 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u115 115),(R (R Z5831 u115 115) u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2136,(R (R Z6829 u28 28) u88 88),Z2136,Z2136⟩,Z3776⟩,⟨⟨(R u71 Z326 71),(R Z5441 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),Z6104,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u54 Z2566 54),Z7046,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z4319⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5562 u93 93) u117 117),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1555,Z6356,Z1555,Z1555⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7293,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4946 u114 114)⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5687 u100 100) u114 114),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1802,(R Z6670 u119 119),Z1802,Z1802⟩,Z3498,(R Z5202 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5357 u100 100) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1041,(R (R (R Z5871 u117 117) u124 124) u127 127),Z1041,Z1041⟩,⟨(R Z2241 u111 111),Z6857,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3860⟩,⟨⟨(R u71 Z362 71),(R Z5482 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6168 u119 119),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7100,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4479 u100 100)⟩,⟨⟨Z605,(R Z5588 u100 100),Z605,Z605⟩,⟨Z1606,(R Z6412 u28 28),Z1606,Z1606⟩,⟨Z3325,(R Z7401 u28 28),Z3325,Z3325⟩,(R Z4968 u93 93)⟩,⟨⟨Z774,(R Z5726 u114 114),Z774,Z774⟩,⟨Z1897,Z6733,Z1897,Z1897⟩,Z3564,Z5239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5286 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z5770 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1990 7),(R Z6763 u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3642⟩,⟨⟨Z270,(R Z5395 u124 124),Z270,Z270⟩,⟨Z1108,Z5998,Z1108,Z1108⟩,⟨(R u126 Z2388 126),(R Z6907 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R Z4098 u114 114)⟩,⟨⟨Z450,(R (R Z5520 u93 93) u127 127),Z450,Z450⟩,⟨Z1391,Z6240,Z1391,Z1391⟩,⟨(R u121 Z2949 121),Z7180,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4676 u114 114) u115 115)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5630 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z6504 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z3386,(R Z7502 u28 28),Z3386,Z3386⟩,(R (R Z5001 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5309 u117 117) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),(R (R Z5803 u114 114) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u57 Z2086 57),Z6797,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3710⟩,⟨⟨(R u7 Z308 7),(R Z5422 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z6052,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u47 Z2423 47),Z6964,(R u47 Z2423 47),(R u47 Z2423 47)⟩,(R Z4237 u117 117)⟩,⟨⟨Z493,(R Z5544 u93 93),Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6308 u88 88),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z3020 57),(R Z7228 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4930⟩,⟨⟨Z700,(R Z5665 u100 100),Z700,Z700⟩,⟨(R (R Z1761 u100 100) u114 114),Z6576,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z3447,Z7653,Z3447,Z3447⟩,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5336 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),(R (R Z5839 u114 114) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6833 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3821⟩,⟨⟨(R u71 Z330 71),(R (R Z5450 u100 100) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),Z6116,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2632,(R Z7058 u28 28),Z2632,Z2632⟩,(R Z4392 u93 93)⟩,⟨⟨(R u76 Z580 76),(R (R Z5568 u93 93) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1566,(R Z6364 u28 28),Z1566,Z1566⟩,⟨(R u126 Z3206 126),(R Z7310 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4951 u127 127)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,Z6715,Z1822,Z1822⟩,Z3505,Z5209⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5364,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1070 u93 93),Z5960,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6885,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3864⟩,⟨⟨Z387,(R Z5490 u117 117),Z387,Z387⟩,⟨Z1336,Z6180,Z1336,Z1336⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7108 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4530 u114 114)⟩,⟨⟨Z620,(R (R Z5592 u100 100) u114 114),Z620,Z620⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6424,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z3339,(R Z7412 u88 88),Z3339,Z3339⟩,(R (R Z4973 u93 93) u114 114)⟩,⟨⟨(R Z783 u12 12),(R Z5737 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1921 u117 117),(R Z6737 u88 88),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3572,(R Z5246 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5291 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z5777 u114 114) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1996 7),Z6773,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3649⟩,⟨⟨Z290,(R Z5401 u124 124),Z290,Z290⟩,⟨(R (R Z1125 u88 88) u118 118),Z6008,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u126 Z2394 126),(R Z6916 u119 119),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4196⟩,⟨⟨(R u76 Z469 76),(R (R Z5524 u93 93) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1422 84),(R Z6256 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2954 121),(R Z7191 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4687 u114 114) u124 124)⟩,⟨⟨Z679,(R Z5636 u124 124),Z679,Z679⟩,⟨Z1714,(R (R Z6530 u88 88) u119 119),Z1714,Z1714⟩,⟨Z3413,(R Z7568 u28 28),Z3413,Z3413⟩,Z5014⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5319,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z928,(R (R Z5813 u117 117) u127 127),Z928,Z928⟩,⟨(R u121 Z2115 121),Z6809,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3733⟩,⟨⟨(R u7 Z317 7),(R (R Z5427 u93 93) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z6060 u88 88),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6985 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,(R Z4248 u124 124)⟩,⟨⟨(R Z518 u12 12),(R (R Z5550 u93 93) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1541 126),Z6318,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z3030 57),(R Z7241 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4936 u127 127)⟩,⟨⟨Z704,(R (R Z5671 u100 100) u127 127),Z704,Z704⟩,⟨Z1767,Z6606,Z1767,Z1767⟩,⟨Z3454,(R Z7712 u88 88),Z3454,Z3454⟩,(R (R Z5042 u114 114) u115 115)⟩⟩,⟨⟨⟨Z87,Z5342,Z87,Z87⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5849 u117 117) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2187,(R Z6841 u28 28),Z2187,Z2187⟩,Z3830⟩,⟨⟨Z334,Z5466,Z334,Z334⟩,⟨(R u57 Z1254 57),(R Z6128 u88 88),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u54 Z2720 54),(R Z7072 u28 28),(R u54 Z2720 54),(R u54 Z2720 54)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1584,Z6374,Z1584,Z1584⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7333 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4956⟩,⟨⟨(R u71 Z745 71),(R Z5711 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z6719,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,Z3524,(R Z5222 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5369 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5968,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u47 Z2310 47),Z6889,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3880⟩,⟨⟨(R u1 Z398 1),(R (R Z5502 u115 115) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z6192 u88 88),Z1341,Z1341⟩,⟨Z2838,(R Z7121 u88 88),Z2838,Z2838⟩,(R Z4566 u114 114)⟩,⟨⟨Z632,Z5601,Z632,Z632⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6450 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z3353,(R Z7424 u28 28),Z3353,Z3353⟩,(R Z4979 u100 100)⟩,⟨⟨(R u76 Z791 76),(R (R Z5743 u115 115) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u54 Z1930 54),Z6742,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z3591,(R (R Z5254 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5271 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z801 76),(R Z5760 u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u104 Z1954 104),Z6751,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3613⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5378 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z5980,Z1082,Z1082⟩,⟨(R Z2345 u111 111),Z6894,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3935⟩,⟨⟨(R u65 Z422 65),(R Z5510 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z6204,Z1372,Z1372⟩,⟨(R Z2850 u56 56),Z7145,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4624⟩,⟨⟨(R Z650 u93 93),(R Z5613 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1659,Z6468,Z1659,Z1659⟩,⟨Z3373,(R Z7445 u28 28),Z3373,Z3373⟩,(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5298 u114 114) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z5790 u114 114),Z882,Z882⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6784,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3663⟩,⟨⟨Z295,(R (R Z5407 u114 114) u127 127),Z295,Z295⟩,⟨(R u7 Z1132 7),Z6034,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u47 Z2407 47),(R Z6935 u88 88),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z4218⟩,⟨⟨(R u76 Z479 76),(R Z5532 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1431 84),Z6272,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2960 121),Z7202,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4715 u117 117) u124 124)⟩,⟨⟨Z686,(R (R Z5648 u117 117) u124 124),Z686,Z686⟩,⟨Z1728,(R Z6542 u28 28),Z1728,Z1728⟩,⟨Z3427,(R Z7591 u28 28),Z3427,Z3427⟩,(R Z5023 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5326 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z943,(R (R Z5826 u114 114) u124 124),Z943,Z943⟩,⟨(R u121 Z2125 121),(R Z6819 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3757⟩,⟨⟨(R u71 Z322 71),Z5435,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z6076,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2518 57),Z7041,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4292 u114 114)⟩,⟨⟨Z535,(R Z5559 u93 93),Z535,Z535⟩,⟨(R Z1547 u93 93),(R Z6348 u119 119),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7265,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4942⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5680 u100 100),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1787,Z6632,Z1787,Z1787⟩,⟨Z3471,Z7769,Z3471,Z3471⟩,(R (R Z5052 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5351 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R (R (R Z5859 u114 114) u117 117) u127 127),Z1025,Z1025⟩,⟨(R Z2213 u44 44),Z6850,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3854⟩,⟨⟨(R u7 Z340 7),(R Z5477 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z6142,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u54 Z2729 54),(R Z7096 u88 88),(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R Z4467 u127 127)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6406 u88 88),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z3321,Z7377,Z3321,Z3321⟩,(R Z4965 u127 127)⟩,⟨⟨Z768,(R Z5721 u117 117),Z768,Z768⟩,⟨Z1893,Z6725,Z1893,Z1893⟩,Z3548,(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5279 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z5766 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1965 104),Z6756,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3619⟩,⟨⟨Z267,Z5390,Z267,Z267⟩,⟨(R u54 Z1092 54),(R Z5990 u28 28),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u126 Z2382 126),Z6903,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z4067 u93 93)⟩,⟨⟨Z436,(R (R Z5515 u93 93) u114 114),Z436,Z436⟩,⟨Z1388,(R Z6230 u119 119),Z1388,Z1388⟩,⟨(R u57 Z2946 57),(R Z7157 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4646 u127 127)⟩,⟨⟨Z654,(R Z5621 u117 117),Z654,Z654⟩,⟨(R u65 Z1689 65),(R (R Z6496 u28 28) u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z3382,Z7468,Z3382,Z3382⟩,(R Z4995 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5303 u115 115) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R Z5796 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6792 u119 119),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3670⟩,⟨⟨(R u7 Z303 7),(R Z5418 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1141 7),Z6044,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u47 Z2413 47),Z6940,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z4228⟩,⟨⟨Z485,(R (R Z5536 u93 93) u114 114),Z485,Z485⟩,⟨Z1458,Z6300,Z1458,Z1458⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z695,(R (R Z5659 u100 100) u117 117),Z695,Z695⟩,⟨Z1756,(R (R Z6566 u28 28) u119 119),Z1756,Z1756⟩,⟨Z3443,(R (R Z7633 u28 28) u88 88),Z3443,Z3443⟩,(R Z5031 u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5332 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),(R (R Z5833 u117 117) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2145,(R Z6830 u88 88),Z2145,Z2145⟩,Z3784⟩,⟨⟨(R u71 Z327 71),(R Z5443 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6108,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u54 Z2567 54),Z7047,(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z4362 u124 124)⟩,⟨⟨(R u76 Z577 76),(R (R Z5564 u93 93) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1557,(R Z6358 u88 88),Z1557,Z1557⟩,⟨(R u126 Z3198 126),Z7294,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4947 u115 115)⟩,⟨⟨(R u7 Z722 7),(R (R Z5689 u100 100) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1813 u100 100),(R Z6672 u119 119),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3500,(R Z5204 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5359 u100 100) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5954,Z1044,Z1044⟩,⟨(R u108 Z2269 108),Z6863,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3861⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5484 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6172,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7101,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z609,(R Z5589 u100 100),Z609,Z609⟩,⟨Z1614,Z6416,Z1614,Z1614⟩,⟨Z3326,Z7402,Z3326,Z3326⟩,(R Z4969 u93 93)⟩,⟨⟨Z778,(R Z5728 u117 117),Z778,Z778⟩,⟨Z1902,Z6734,Z1902,Z1902⟩,Z3566,Z5240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5287 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5772 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6764,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,Z3644⟩,⟨⟨Z271,(R Z5396 u127 127),Z271,Z271⟩,⟨Z1110,Z6002,Z1110,Z1110⟩,⟨(R u126 Z2390 126),Z6909,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z4100 u114 114)⟩,⟨⟨Z459,(R (R Z5521 u93 93) u100 100),Z459,Z459⟩,⟨Z1392,Z6244,Z1392,Z1392⟩,⟨(R u121 Z2950 121),Z7181,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4678 u114 114) u117 117)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5631 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),(R Z6506 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z3388,Z7505,Z3388,Z3388⟩,(R Z5006 u114 114)⟩⟩,⟨⟨⟨Z35,(R (R Z5312 u124 124) u127 127),Z35,Z35⟩,⟨(R u84 Z904 84),(R (R Z5805 u114 114) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u57 Z2089 57),Z6800,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3713⟩,⟨⟨(R u7 Z314 7),(R Z5423 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z6054,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u47 Z2427 47),Z6965,(R u47 Z2427 47),(R u47 Z2427 47)⟩,(R Z4238 u117 117)⟩,⟨⟨(R Z514 u12 12),(R (R Z5545 u93 93) u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6310 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z3021 57),Z7230,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4931 u114 114)⟩,⟨⟨Z701,(R (R Z5666 u100 100) u114 114),Z701,Z701⟩,⟨(R (R Z1762 u100 100) u114 114),Z6580,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z3449,(R (R Z7689 u28 28) u88 88),Z3449,Z3449⟩,(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5338 u93 93) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5841 u114 114) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6838 u88 88) u119 119),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3823⟩,⟨⟨(R u71 Z331 71),(R (R Z5453 u100 100) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),Z6120,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2634 u52 52),Z7061,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4399 u93 93) u114 114)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5570 u93 93) u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1577,Z6368,Z1577,Z1577⟩,⟨(R u126 Z3209 126),Z7313,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4952 u93 93)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6716,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,Z3517,(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5365,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1072 u117 117),Z5962,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6886,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3866⟩,⟨⟨(R u1 Z389 1),(R Z5492 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,Z6184,Z1337,Z1337⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7110,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4537 u117 117)⟩,⟨⟨Z621,(R (R Z5597 u100 100) u127 127),Z621,Z621⟩,⟨Z1633,Z6428,Z1633,Z1633⟩,⟨Z3341,(R Z7413 u28 28),Z3341,Z3341⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u76 Z785 76),(R (R Z5739 u114 114) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1922 u117 117),(R Z6738 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3575,(R Z5249 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5292 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R (R Z5778 u114 114) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6779,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,Z3651⟩,⟨⟨Z291,(R Z5402 u127 127),Z291,Z291⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z6026 u119 119),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u47 Z2402 47),(R Z6922 u28 28),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u76 Z470 76),(R (R Z5525 u93 93) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1423 76),Z6260,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2956 121),(R Z7192 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4691 u114 114) u127 127)⟩,⟨⟨Z680,(R (R Z5639 u114 114) u117 117),Z680,Z680⟩,⟨Z1715,(R (R Z6532 u88 88) u119 119),Z1715,Z1715⟩,⟨Z3415,(R (R Z7578 u28 28) u88 88),Z3415,Z3415⟩,(R Z5015 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5320,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z5817 u114 114),Z932,Z932⟩,⟨(R u121 Z2117 121),Z6810,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3735⟩,⟨⟨(R u71 Z318 71),(R (R Z5429 u93 93) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z6062 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2495 104),(R Z6994 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R Z4249 u127 127)⟩,⟨⟨Z519,(R Z5551 u93 93),Z519,Z519⟩,⟨(R u126 Z1542 126),Z6320,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z3031 57),(R Z7249 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4937⟩,⟨⟨Z705,(R (R Z5674 u100 100) u114 114),Z705,Z705⟩,⟨Z1768,Z6608,Z1768,Z1768⟩,⟨Z3456,(R Z7741 u28 28),Z3456,Z3456⟩,(R (R Z5043 u114 114) u117 117)⟩⟩,⟨⟨⟨Z88,Z5344,Z88,Z88⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5852 u124 124) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2189,(R Z6842 u28 28),Z2189,Z2189⟩,Z3833⟩,⟨⟨(R u7 Z335 7),(R Z5467 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R Z6130 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u54 Z2722 54),Z7075,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1585,Z6376,Z1585,Z1585⟩,⟨Z3317,Z7336,Z3317,Z3317⟩,Z4959⟩,⟨⟨(R u71 Z748 71),(R Z5713 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1871,(R Z6720 u88 88),Z1871,Z1871⟩,Z3525,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5372 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5970,Z1076,Z1076⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6890 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3881⟩,⟨⟨(R u1 Z401 1),(R (R Z5504 u117 117) u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1358,(R Z6194 u28 28),Z1358,Z1358⟩,⟨Z2839,(R Z7122 u88 88),Z2839,Z2839⟩,Z4590⟩,⟨⟨Z638,(R Z5602 u114 114),Z638,Z638⟩,⟨(R Z1655 u128 128),(R Z6452 u88 88),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z3355,(R (R Z7434 u28 28) u88 88),Z3355,Z3355⟩,Z4980⟩,⟨⟨Z794,(R (R Z5746 u115 115) u127 127),Z794,Z794⟩,⟨Z1931,(R Z6747 u119 119),Z1931,Z1931⟩,Z3593,(R (R Z5257 u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5273 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z803 76),Z5761,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1957,Z6752,Z1957,Z1957⟩,Z3614⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5381 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1083 54),Z5984,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2346,Z6895,Z2346,Z2346⟩,Z3939⟩,⟨⟨(R u65 Z424 65),(R Z5511 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z6206,Z1373,Z1373⟩,⟨(R u57 Z2940 57),Z7146,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4633 u117 117)⟩,⟨⟨(R Z651 u93 93),(R Z5615 u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),Z6472,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z3375,(R Z7446 u28 28),Z3375,Z3375⟩,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5299 u114 114) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,(R Z5792 u117 117),Z884,Z884⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6785,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3665⟩,⟨⟨Z296,(R (R Z5413 u117 117) u124 124),Z296,Z296⟩,⟨(R u7 Z1135 7),Z6036,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u47 Z2409 47),(R Z6936 u28 28),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z4220⟩,⟨⟨(R u76 Z480 76),(R Z5533 u93 93),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u76 Z1432 76),(R Z6292 u119 119),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u121 Z2961 121),(R Z7204 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4716 u117 117) u124 124)⟩,⟨⟨Z689,(R (R Z5649 u117 117) u127 127),Z689,Z689⟩,⟨Z1729,(R Z6544 u28 28),Z1729,Z1729⟩,⟨Z3428,(R (R Z7596 u28 28) u119 119),Z3428,Z3428⟩,(R Z5025 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5327 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R (R Z5827 u114 114) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2126 121),Z6822,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3762⟩,⟨⟨(R u71 Z324 71),(R Z5437 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z6080,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u57 Z2524 57),(R Z7043 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4297 u117 117)⟩,⟨⟨(R u76 Z573 76),(R (R Z5560 u93 93) u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1553,Z6352,Z1553,Z1553⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7266,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4944⟩,⟨⟨(R u7 Z716 7),(R (R Z5681 u100 100) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z6650 u119 119),Z1788,Z1788⟩,Z3472,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5354 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1032,Z1032⟩,⟨(R u108 Z2223 108),(R Z6855 u119 119),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3858⟩,⟨⟨(R u7 Z342 7),(R Z5480 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,Z6148,Z1288,Z1288⟩,⟨Z2732,(R Z7097 u28 28),Z2732,Z2732⟩,(R Z4470 u100 100)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5586 u93 93) u124 124) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1604 u127 127),(R Z6408 u88 88),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z3322,Z7398,Z3322,Z3322⟩,(R Z4966 u93 93)⟩,⟨⟨Z772,(R Z5724 u127 127),Z772,Z772⟩,⟨Z1894,Z6731,Z1894,Z1894⟩,Z3550,(R (R Z5234 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5281 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5767 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1975 u118 118),Z6757,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3620⟩,⟨⟨Z268,(R Z5391 u114 114),Z268,Z268⟩,⟨(R u54 Z1095 54),(R Z5992 u28 28),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u126 Z2384 126),Z6904,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z4082⟩,⟨⟨Z440,(R (R Z5517 u93 93) u117 117),Z440,Z440⟩,⟨Z1389,(R Z6232 u119 119),Z1389,Z1389⟩,⟨(R u57 Z2947 57),(R Z7162 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4648 u127 127)⟩,⟨⟨Z657,(R Z5626 u114 114),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z6500 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z3384,(R Z7491 u28 28),Z3384,Z3384⟩,(R (R Z4996 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5306 u115 115) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R Z5800 u124 124),Z895,Z895⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6794,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3707⟩,⟨⟨(R u7 Z304 7),(R (R Z5419 u93 93) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z6046,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u47 Z2418 47),(R Z6949 u28 28),(R u47 Z2418 47),(R u47 Z2418 47)⟩,(R Z4230 u114 114)⟩,⟨⟨Z486,(R (R Z5538 u93 93) u117 117),Z486,Z486⟩,⟨Z1461,Z6304,Z1461,Z1461⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7219,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4928⟩,⟨⟨Z696,(R (R Z5661 u100 100) u124 124),Z696,Z696⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z6568 u28 28) u119 119),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z3445,(R Z7644 u28 28),Z3445,Z3445⟩,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5333 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R (R Z5834 u117 117) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6831 u88 88),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3789⟩,⟨⟨(R u71 Z328 71),(R Z5447 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),Z6110,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u54 Z2579 54),(R Z7052 u119 119),(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u76 Z578 76),(R (R Z5565 u93 93) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1560,(R Z6360 u88 88),Z1560,Z1560⟩,⟨(R u126 Z3199 126),(R Z7297 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4948 u117 117)⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5692 u100 100) u127 127),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R (R Z1814 u100 100) u115 115),Z6713,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3501,(R Z5207 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5362 u100 100) u127 127),Z141,Z141⟩,⟨Z1046,Z5956,Z1046,Z1046⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6873 u119 119),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3862⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5487 u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6174,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7106 u119 119),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨Z615,(R Z5590 u100 100),Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6420,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z3333,Z7403,Z3333,Z3333⟩,(R Z4971 u93 93)⟩,⟨⟨(R Z779 u12 12),(R Z5732 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1919,Z6735,Z1919,Z1919⟩,Z3569,(R Z5241 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5288 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z5773 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),(R Z6769 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3645⟩,⟨⟨Z287,(R Z5397 u114 114),Z287,Z287⟩,⟨Z1119,Z6004,Z1119,Z1119⟩,⟨(R u126 Z2391 126),Z6910,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z4105 u117 117)⟩,⟨⟨(R Z461 u12 12),(R (R Z5522 u93 93) u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1393,Z6248,Z1393,Z1393⟩,⟨(R u121 Z2952 121),Z7188,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4680 u114 114) u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5632 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1706,(R Z6508 u88 88),Z1706,Z1706⟩,⟨Z3390,(R (R Z7512 u28 28) u88 88),Z3390,Z3390⟩,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5313 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u114 114),(R (R Z5806 u114 114) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u57 Z2095 57),(R Z6807 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3715⟩,⟨⟨(R u7 Z315 7),(R Z5424 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z6056,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z515 u12 12),(R (R Z5547 u93 93) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6312 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z3022 57),(R (R Z7238 u28 28) u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4932 u115 115)⟩,⟨⟨Z702,(R (R Z5668 u100 100) u117 117),Z702,Z702⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z6600 u119 119),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z3451,(R (R Z7690 u28 28) u88 88),Z3451,Z3451⟩,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5339 u93 93) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5842 u114 114) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u108 Z2164 108),(R Z6839 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3824⟩,⟨⟨(R u71 Z332 71),(R Z5458 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z6124,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2635 u52 52),Z7070,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5571 u93 93) u127 127),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1578,Z6370,Z1578,Z1578⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7322 u28 28),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4953⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6717,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3519,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5366,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5964,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2295,Z6887,Z2295,Z2295⟩,Z3868⟩,⟨⟨(R u1 Z392 1),(R (R Z5495 u114 114) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,Z6188,Z1338,Z1338⟩,⟨Z2836,(R (R Z7118 u28 28) u88 88),Z2836,Z2836⟩,(R Z4549 u127 127)⟩,⟨⟨Z623,Z5598,Z623,Z623⟩,⟨Z1635,(R Z6446 u119 119),Z1635,Z1635⟩,⟨Z3351,Z7415,Z3351,Z3351⟩,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨Z787,(R (R Z5741 u114 114) u124 124),Z787,Z787⟩,⟨(R Z1923 u117 117),Z6740,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3579,(R Z5250 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5293 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R (R Z5784 u117 117) u124 124),Z859,Z859⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6780,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3656⟩,⟨⟨Z292,(R (R Z5403 u114 114) u115 115),Z292,Z292⟩,⟨(R Z1127 u118 118),(R Z6028 u119 119),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u47 Z2403 47),Z6925,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z4212⟩,⟨⟨Z473,(R (R (R Z5526 u93 93) u100 100) u114 114),Z473,Z473⟩,⟨(R u84 Z1425 84),Z6264,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2957 121),Z7193,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4692 u114 114) u127 127)⟩,⟨⟨Z681,(R (R Z5641 u114 114) u124 124),Z681,Z681⟩,⟨Z1723,(R Z6536 u28 28),Z1723,Z1723⟩,⟨Z3422,(R Z7581 u88 88),Z3422,Z3422⟩,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5321 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z5819 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2119 121),Z6811,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3753⟩,⟨⟨(R u71 Z319 71),(R (R Z5430 u93 93) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z6064 u28 28),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z7002,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u76 Z522 76),(R (R Z5553 u93 93) u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1544 126),Z6324,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z3033 57),(R Z7250 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4938 u93 93)⟩,⟨⟨(R u7 Z707 7),(R (R Z5675 u100 100) u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1770,(R Z6626 u119 119),Z1770,Z1770⟩,⟨Z3458,(R (R Z7747 u28 28) u119 119),Z3458,Z3458⟩,(R (R Z5045 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5346 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5853 u114 114) u115 115) u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u47 Z2200 47),(R (R Z6847 u28 28) u119 119),(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3835⟩,⟨⟨(R u7 Z336 7),(R Z5469 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R Z6132 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u54 Z2723 54),Z7076,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R Z1600 u93 93),Z6380,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z3318,(R Z7355 u28 28),Z3318,Z3318⟩,(R Z4960 u114 114)⟩,⟨⟨(R Z754 u111 111),(R Z5715 u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1879,(R Z6721 u28 28),Z1879,Z1879⟩,Z3545,(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5374,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z5972,Z1077,Z1077⟩,⟨Z2330,(R Z6891 u28 28),Z2330,Z2330⟩,Z3882⟩,⟨⟨(R u1 Z402 1),(R (R Z5505 u117 117) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R Z6196 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2840,(R (R Z7127 u88 88) u119 119),Z2840,Z2840⟩,(R Z4600 u114 114)⟩,⟨⟨(R Z646 u93 93),(R Z5604 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6456 u28 28),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z3357,(R Z7436 u88 88),Z3357,Z3357⟩,Z4983⟩,⟨⟨(R u76 Z796 76),(R (R Z5748 u117 117) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u54 Z1934 54),Z6748,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3596,(R Z5262 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26477 ok26477)
