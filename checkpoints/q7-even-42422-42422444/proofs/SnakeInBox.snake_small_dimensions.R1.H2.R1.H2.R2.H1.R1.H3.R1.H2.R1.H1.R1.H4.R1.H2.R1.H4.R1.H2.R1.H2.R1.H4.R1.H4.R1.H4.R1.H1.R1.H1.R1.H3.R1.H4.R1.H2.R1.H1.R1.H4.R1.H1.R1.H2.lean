import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s26842 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94568200896536) (lf 90117) (lf 90117)) (node (lf 16040583343) (lf 981894682815037504) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 936859778536783880) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326231) (lf 7969849217236121141290) (lf 3326231) (lf 3326231))) (node (node (lf 147337511018506) (lf 14631141420) (lf 147337511018506) (lf 147337511018506)) (node (lf 105016045559979) (lf 16442064904) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913024067) (lf 675621314274443284) (lf 6913024067) (lf 6913024067)) (lf 3293511)) (node (node (lf 84023517438318590189256710) (lf 15302656100) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161584323) (lf 134706147213350) (lf 14161584323) (lf 14161584323)) (node (lf 140203907735727) (lf 720658406167543830) (lf 140203907735727) (lf 140203907735727)) (lf 83571943604235)) (node (node (lf 35736342749209) (lf 1117015864970772532) (lf 35736342749209) (lf 35736342749209)) (node (lf 14698537163) (lf 855766396733407240) (lf 14698537163) (lf 14698537163)) (node (lf 17249018073) (lf 891800691847512096) (lf 17249018073) (lf 17249018073)) (lf 819754091852234763))) (node (node (node (lf 1204359) (lf 981879286967664664) (lf 1204359) (lf 1204359)) (node (lf 12550824099) (lf 9371981922920320254016) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068054) (lf 7305577262904345001996) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227943) (lf 936857579513495600) (lf 3227943) (lf 3227943))) (node (node (lf 1302663) (lf 136351522422836) (lf 1302663) (lf 1302663)) (node (lf 12685058221) (lf 1103496267310956556) (lf 12685058221) (lf 12685058221)) (node (lf 56631493189671) (lf 765693303332306964) (lf 56631493189671) (lf 56631493189671)) (lf 3539285)) (node (node (lf 48929945346069) (lf 6862999537914772619308) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630279) (lf 1103500669115629636) (lf 1630279) (lf 1630279)) (node (lf 140753663541456) (lf 972859988790001686) (lf 140753663541456) (lf 140753663541456)) (lf 119856969080856)) (node (node (lf 1008911880453030032) (lf 8486367065097252634678) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 6376005711) (lf 87964151709704) (lf 6376005711) (lf 6376005711)) (node (lf 140754603065534) (lf 891800693458386976) (lf 140754603065534) (lf 140754603065534)) (lf 1080963973643681803))) (node (node (node (lf 4630618117) (lf 1008908581313396760) (lf 4630618117) (lf 4630618117)) (node (lf 65424633159703) (lf 9150620998433449492552) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509721) (lf 7969714092754625363980) (lf 123709622509721) (lf 123709622509721)) (node (lf 3309873) (lf 7674755366246876266558) (lf 3309873) (lf 3309873))) (node (node (lf 3422740499) (lf 125356808634426) (lf 3422740499) (lf 3422740499)) (node (lf 140200686117039) (lf 134700241043478) (lf 140200686117039) (lf 140200686117039)) (node (lf 16711999689) (lf 7231889370199221420052) (lf 16711999689) (lf 16711999689)) (lf 3424615)) (node (node (lf 972865490711134356) (lf 1008923975818592300) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 7896134315035445444742) (lf 675616911396012040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108019663920054450) (lf 7969885235038023893014) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 12214255627)) (node (node (lf 56628540137507) (lf 1144037462869262390) (lf 56628540137507) (lf 56628540137507)) (node (lf 184723389923400) (lf 107756703236104) (lf 184723389923400) (lf 184723389923400)) (node (lf 3252619) (lf 972885277557686308) (lf 3252619) (lf 3252619)) (lf 1116998269764829248))) (node (node (node (lf 1188963496369373188) (lf 1035947771264024600) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2039991) (lf 1117024663613931632) (lf 2039991) (lf 2039991)) (node (lf 1576329145188270110) (lf 7969885229540465754124) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3522875) (lf 7969930297422576746566) (lf 3522875) (lf 3522875))) (node (node (lf 3556974613) (lf 15034024008) (lf 3556974613) (lf 3556974613)) (node (lf 175926223028256) (lf 134702925594660) (lf 175926223028256) (lf 175926223028256)) (node (lf 15168258218) (lf 7674737328758622568468) (lf 15168258218) (lf 15168258218)) (lf 3408249)) (node (node (lf 4228128799) (lf 9371765743541136310324) (lf 4228128799) (lf 4228128799)) (node (lf 12101460473106039095364) (lf 81366410756104) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16712130775) (lf 7453340374375221149722) (lf 16712130775) (lf 16712130775)) (lf 15435874311)) (node (node (lf 26941055131685) (lf 981894682412384314) (lf 26941055131685) (lf 26941055131685)) (node (lf 679955) (lf 6308626440) (lf 679955) (lf 679955)) (node (lf 3178765) (lf 909834881834975270) (lf 3178765) (lf 3178765)) (lf 1117010364392734806)))) (node (node (node (node (lf 155659) (lf 109961363914776) (lf 155659) (lf 155659)) (node (lf 167133284139057) (lf 9150548936441364922432) (lf 167133284139057) (lf 167133284139057)) (node (lf 52232641372183) (lf 114355518177288) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 7674755355251759988778) (lf 3277083) (lf 3277083))) (node (node (lf 774698310208405636) (lf 131952938975276) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015911211163) (lf 134703730999304) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007363) (lf 7453178241490100633620) (lf 15504007363) (lf 15504007363)) (lf 3162443)) (node (node (lf 118209782161559) (lf 17047486590) (lf 118209782161559) (lf 118209782161559)) (node (lf 15235342531) (lf 134703462531120) (lf 15235342531) (lf 15235342531)) (node (lf 17114718383) (lf 7305631311597431685142) (lf 17114718383) (lf 17114718383)) (lf 117656804573195)) (node (node (lf 1297071879269629976) (lf 9372026952319524274228) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 14698504387) (lf 936831191234035720) (lf 14698504387) (lf 14698504387)) (node (lf 2007229) (lf 7453250305681208459296) (lf 2007229) (lf 2007229)) (lf 1026919677798285323))) (node (node (node (lf 1597579) (lf 9150359763266782461976) (lf 1597579) (lf 1597579)) (node (lf 29140480991253) (lf 1008923977697640520) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 666609716973174796) (lf 5973401673) (lf 5973401673)) (node (lf 3162411) (lf 972888576092618800) (lf 3162411) (lf 3162411))) (node (node (lf 1695903) (lf 109963377180726) (lf 1695903) (lf 1695903)) (node (lf 35738356244511) (lf 1103469879568367636) (lf 35738356244511) (lf 35738356244511)) (node (lf 13208400242012121219110) (lf 909808493555646484) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3211615)) (node (node (lf 18143619751945) (lf 7084369473998944649260) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630151028807) (lf 1103496271203270726) (lf 56630151028807) (lf 56630151028807)) (node (lf 679987) (lf 891795194289455126) (lf 679987) (lf 679987)) (lf 1080947482513244184)) (node (node (lf 2886000675) (lf 7896107283534492270646) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 909815090625380360) (lf 7449731147) (lf 7449731147)) (node (lf 17249067201) (lf 7969930276531855818784) (lf 17249067201) (lf 17249067201)) (lf 119859250151435))) (node (node (node (lf 10000375941) (lf 1008911879848329240) (lf 10000375941) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 9372062992111659581512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930329) (lf 891789696731234316) (lf 136904298930329) (lf 136904298930329)) (node (lf 3473717) (lf 936853182406590526) (lf 3473717) (lf 3473717))) (node (node (lf 10403094675) (lf 139650460008506) (lf 10403094675) (lf 10403094675)) (node (lf 140200551866527) (lf 1103496267982045206) (lf 140200551866527) (lf 140200551866527)) (node (lf 2040037) (lf 909808493555744788) (lf 2040037) (lf 2040037)) (lf 3309935)) (node (node (lf 10404224882845061103626) (lf 1026940573351444524) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8486466157489704943750) (lf 765688905285599240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023543) (lf 7969903249436533407766) (lf 2023543) (lf 2023543)) (lf 12885426187)) (node (node (lf 10847144912192639614982) (lf 9371981917422762115126) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027448521) (lf 6308544520) (lf 14027448521) (lf 14027448521)) (node (lf 3350935) (lf 936859778536783908) (lf 3350935) (lf 3350935)) (lf 1026930675263766600))) (node (node (node (lf 106507) (lf 1117015863091724312) (lf 106507) (lf 106507)) (node (lf 1581209) (lf 1117024664016584816) (lf 1581209) (lf 1581209)) (node (lf 123709622460577) (lf 909804096851623948) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309887) (lf 972891875030270032) (lf 3309887) (lf 3309887))) (node (node (lf 98966248267922) (lf 136352864600136) (lf 98966248267922) (lf 98966248267922)) (node (lf 12953575585) (lf 134704133701668) (lf 12953575585) (lf 12953575585)) (node (lf 69826572574799) (lf 7674755343157132083220) (lf 69826572574799) (lf 69826572574799)) (lf 3506553)) (node (node (lf 6375596059) (lf 9371783757939645825076) (lf 6375596059) (lf 6375596059)) (node (lf 119310502125765) (lf 882786895388639240) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781975) (lf 7453376403172240179226) (lf 16577781975) (lf 16577781975)) (lf 16107044875)) (node (node (lf 11068262641749675245580) (lf 8855401027962940342330) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134467) (lf 936853181466918920) (lf 14430134467) (lf 14430134467)) (node (lf 3162383) (lf 909835981346619430) (lf 3162383) (lf 3162383)) (lf 131956025982987)))) (node (node (node (node (lf 548883) (lf 126454038577176) (lf 548883) (lf 548883)) (node (lf 3959873587) (lf 1117012567241195584) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 5682263784414951669772) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244321) (lf 972870984309342250) (lf 3244321) (lf 3244321))) (node (node (lf 1187979) (lf 102266661453876) (lf 1187979) (lf 1187979)) (node (lf 855787295844155546) (lf 134706147213320) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1876069) (lf 720657307461222420) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 6715326495144419672198) (lf 139653278580836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6778560579) (lf 134706147213360) (lf 6778560579) (lf 6778560579)) (node (lf 62129856716849) (lf 720658410059857942) (lf 62129856716849) (lf 62129856716849)) (lf 136348502523915)) (node (node (lf 123705863905425) (lf 8412553067204515938358) (lf 123705863905425) (lf 123705863905425)) (node (lf 14027366541) (lf 720660604922314760) (lf 14027366541) (lf 14027366541)) (node (lf 69826438225983) (lf 7969849211738563002400) (lf 69826438225983) (lf 69826438225983)) (lf 900819990092513334))) (node (node (node (lf 7158066364012550996100) (lf 7896026202248525037592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 169328347742228) (lf 123159933681736) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106505241) (lf 7453160222693544607756) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309867) (lf 7305793463174249873470) (lf 3309867) (lf 3309867))) (node (node (lf 14026940557) (lf 126456051843126) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705591) (lf 134700106907668) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911047) (lf 765693303332323348) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 10268893333) (lf 7379535393577343860780) (lf 10268893333) (lf 10268893333)) (node (lf 56630687948871) (lf 1103500669518282826) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007251) (lf 7969849206241004863510) (lf 2007251) (lf 2007251)) (lf 11543085067)) (node (node (lf 15235113123) (lf 8486466144289054965814) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 93461307228168) (lf 14027448523) (lf 14027448523)) (node (lf 17248952545) (lf 111055640772644) (lf 17248952545) (lf 17248952545)) (lf 1035930177937129530))) (node (node (node (lf 1105927) (lf 9371810764144247308312) (lf 1105927) (lf 1105927)) (node (lf 16577388695) (lf 9372062999808240975958) (lf 16577388695) (lf 16577388695)) (node (lf 1117012018962432152) (lf 7453250294686092181516) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3408183) (lf 7674737355146901635140) (lf 3408183) (lf 3408183))) (node (node (lf 12013723795) (lf 15033958464) (lf 12013723795) (lf 12013723795)) (node (lf 9371810785588751548590) (lf 134700912115744) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 2040009) (lf 7453340371076686266388) (lf 2040009) (lf 2040009)) (lf 3441009)) (node (node (lf 837756402512576650) (lf 1117015864433901612) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 40136939708425) (lf 909804095508938760) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 720660605325017114) (lf 8121147447) (lf 8121147447)) (lf 1785867)) (node (node (lf 1342104577746755594) (lf 7379562422871689527354) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14027399313) (lf 909820588183601160) (lf 14027399313) (lf 14027399313)) (node (lf 3547567) (lf 118753564753956) (lf 3547567) (lf 3547567)) (lf 1117002667811340360))) (node (node (node (lf 1155211) (lf 9371981900930087698456) (lf 1155211) (lf 1155211)) (node (lf 1116998272919437464) (lf 9372063014101892137072) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123709555343520) (lf 675621310516346900) (lf 123709555343520) (lf 123709555343520)) (lf 3440961)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 16442064934) (lf 1597507) (lf 1597507)) (node (lf 13503584177088541540430) (lf 7969930269934786052116) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 3416479)) (node (node (lf 10805829787) (lf 8412580087702768582708) (lf 10805829787) (lf 10805829787)) (node (lf 14564270279) (lf 972858889278226440) (lf 14564270279) (lf 14564270279)) (node (lf 2039929) (lf 972862188216320026) (lf 2039929) (lf 2039929)) (lf 17046683659)) (node (node (lf 103915460059277) (lf 1117015865373425722) (lf 103915460059277) (lf 103915460059277)) (node (lf 981902380672499858) (lf 909834881834975240) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3293455) (lf 936859778536783910) (lf 3293455) (lf 3293455)) (lf 1035953267681312868)))) (node (node (node (node (lf 1138821) (lf 6715389545532692463640) (lf 1138821) (lf 1138821)) (node (lf 12148170899) (lf 9150611986836148224064) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 6272559594774731063308) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227941) (lf 891820483057057840) (lf 3227941) (lf 3227941))) (node (node (lf 1695889) (lf 15033860148) (lf 1695889) (lf 1695889)) (node (lf 12685107381) (lf 134699569954828) (lf 12685107381) (lf 12685107381)) (node (lf 195719848296484) (lf 7969714097152671875092) (lf 195719848296484) (lf 195719848296484)) (lf 3244369)) (node (node (lf 7896026205551422750854) (lf 136355548954736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15369576645) (lf 1103500668712976446) (lf 15369576645) (lf 15369576645)) (node (lf 17248952559) (lf 972859988789985302) (lf 17248952559) (lf 17248952559)) (lf 774702708119928856)) (node (node (lf 1008894837821472912) (lf 7379562420672666271798) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13960249484) (lf 936833390257324040) (lf 13960249484) (lf 13960249484)) (node (lf 140204310388927) (lf 882793494203629600) (lf 140204310388927) (lf 140204310388927)) (lf 123157516566539))) (node (node (node (lf 2483101701) (lf 9150404799263056248856) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675319574676) (lf 1080987069293920328) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120901657) (lf 720652908743622668) (lf 8120901657) (lf 8120901657)) (node (lf 3178801) (lf 7453376422963449479230) (lf 3178801) (lf 3178801))) (node (node (lf 1543675923) (lf 105565599039546) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405487) (lf 1103496267847827476) (lf 106115691405487) (lf 106115691405487)) (node (lf 1108016365720846534) (lf 909808493555662868) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457381)) (node (node (lf 14563877015) (lf 8855301941074556616748) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821735768226848774) (lf 134704670687320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023603) (lf 7674728322658879438870) (lf 2023603) (lf 2023603)) (lf 12080021515)) (node (node (lf 55528894275589) (lf 1080983769551077430) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040714443) (lf 111055640756232) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 118753161773092) (lf 3162371) (lf 3162371)) (lf 900825483422728203))) (node (node (node (lf 581639) (lf 9371846792941266337816) (lf 581639) (lf 581639)) (node (lf 1499317) (lf 1035953273251348580) (lf 1499317) (lf 1499317)) (node (lf 14698496154) (lf 7969849200743446724620) (lf 14698496154) (lf 14698496154)) (node (lf 3359035) (lf 936856480941473860) (lf 3359035) (lf 3359035))) (node (node (lf 1220629) (lf 136352327729216) (lf 1220629) (lf 1220629)) (node (lf 9371806279240076607646) (lf 1103490771094913056) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16040681643) (lf 7674728321559367811092) (lf 16040681643) (lf 16040681643)) (lf 3391859)) (node (node (lf 8043618172539877081226) (lf 7379517383576880857140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933703852101) (lf 675621309442588680) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798679) (lf 909811792090546202) (lf 7986798679) (lf 7986798679)) (lf 1835019)) (node (node (lf 12550774955) (lf 8855301948771138011194) (lf 12550774955) (lf 12550774955)) (node (lf 8855446076609906933904) (lf 108856349163528) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227913) (lf 118753161773094) (lf 3227913) (lf 3227913)) (lf 123159664713814))) (node (node (node (lf 1155085) (lf 100067101294636) (lf 1155085) (lf 1155085)) (node (lf 1414164371814629418) (lf 134700912082952) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 7305586274501646270484) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 47830836387863) (lf 15436824678) (lf 47830836387863) (lf 47830836387863)) (node (lf 5570617411) (lf 134703730999334) (lf 5570617411) (lf 5570617411)) (node (lf 16175194319) (lf 7010456384819777716246) (lf 16175194319) (lf 16175194319)) (lf 3441023)) (node (node (lf 12819095707) (lf 9371846808334429126708) (lf 12819095707) (lf 12819095707)) (node (lf 14564335817) (lf 720658405899026440) (lf 14564335817) (lf 14564335817)) (node (lf 25233924184) (lf 936836688792289312) (lf 25233924184) (lf 25233924184)) (lf 1026915282100977708)) (node (node (lf 103365704237196) (lf 9371981919621785370682) (lf 103365704237196) (lf 103365704237196)) (node (lf 5973254165) (lf 909835981346619400) (lf 5973254165) (lf 5973254165)) (node (lf 3211543) (lf 114355518177318) (lf 3211543) (lf 3211543)) (lf 1144039658134208523))))) (node (node (node (node (node (lf 155653) (lf 98966247473176) (lf 155653) (lf 155653)) (node (lf 62126769446957) (lf 8486403099391829803072) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 972888576092618760) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162395) (lf 7453367404769078444074) (lf 3162395) (lf 3162395))) (node (node (lf 9731940485) (lf 15033794604) (lf 9731940485) (lf 9731940485)) (node (lf 105016045559963) (lf 134702925594632) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504023779) (lf 8781325800401094754324) (lf 15504023779) (lf 15504023779)) (lf 3342663)) (node (node (lf 84023517546408279781031942) (lf 15436873830) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 1103490771766001706) (lf 15235326147) (lf 15235326147)) (node (lf 17114718439) (lf 720658406972850198) (lf 17114718439) (lf 17114718439)) (lf 1105931)) (node (node (lf 1297071879269629976) (lf 1144037462735044660) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1695947) (lf 882787994900283400) (lf 1695947) (lf 1695947)) (node (lf 2040025) (lf 909815090625429536) (lf 2040025) (lf 2040025)) (lf 837768490630152203))) (node (node (node (lf 1335431) (lf 1008900884731887640) (lf 1335431) (lf 1335431)) (node (lf 12550824083) (lf 9150666030031676768320) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 7453151215494289850380) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260711) (lf 972886377069330480) (lf 3260711) (lf 3260711))) (node (node (lf 1433735) (lf 139650057355316) (lf 1433735) (lf 1433735)) (node (lf 864795044787683500) (lf 1103500665357533196) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 61029808136231) (lf 81367081975828) (lf 61029808136231) (lf 61029808136231)) (lf 3424599)) (node (node (lf 18143619768329) (lf 981883686356418604) (lf 18143619768329) (lf 18143619768329)) (node (lf 43435608825923) (lf 134703328510020) (lf 43435608825923) (lf 43435608825923)) (node (lf 974947) (lf 82469680627734) (lf 974947) (lf 974947)) (lf 123155503964184)) (node (node (lf 1335331) (lf 8855301946572114755638) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 855771894291628040) (lf 7449747535) (lf 7449747535)) (node (lf 17249067257) (lf 7674755349754201849888) (lf 17249067257) (lf 17249067257)) (lf 1116992772206690358))) (node (node (node (lf 2483200005) (lf 8855274908481676066840) (lf 2483200005) (lf 2483200005)) (node (lf 11437260579116744491030) (lf 9371981927318366765128) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441666201) (lf 720652912501719052) (lf 119311441666201) (lf 119311441666201)) (node (lf 3375413) (lf 7969903271426765963326) (lf 3375413) (lf 3375413))) (node (node (lf 5570224147) (lf 126456320278586) (lf 5570224147) (lf 5570224147)) (node (lf 140200686117023) (lf 134700241125398) (lf 140200686117023) (lf 140200686117023)) (node (lf 2040039) (lf 7453250299084138692628) (lf 2040039) (lf 2040039)) (lf 3457383)) (node (node (lf 1269787) (lf 8855401020266358947884) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 693631310173929480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040053) (lf 891795195900248086) (lf 2040053) (lf 2040053)) (lf 12483354682)) (node (node (lf 1324087979878400006) (lf 8855464076158700388406) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 184725470322766) (lf 108856349081608) (lf 184725470322766) (lf 184725470322766)) (node (lf 3260675) (lf 909835981346619428) (lf 3260675) (lf 3260675)) (lf 963880280480464968))) (node (node (node (lf 9740205143286557491204) (lf 1144034162321113112) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581237) (lf 1144050659424714872) (lf 1581237) (lf 1581237)) (node (lf 12913288357382309134366) (lf 891789698342109196) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211583) (lf 972886377472131142) (lf 3211583) (lf 3211583))) (node (node (lf 10182836929063844724740) (lf 125357748158536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 175926222913568) (lf 134703328296996) (lf 175926222913568) (lf 175926222913568)) (node (lf 1957999) (lf 7969885233938512265236) (lf 1957999) (lf 1957999)) (lf 3424633)) (node (node (lf 6375612447) (lf 7084387492795500675124) (lf 6375612447) (lf 6375612447)) (node (lf 12101460473106039095304) (lf 765693303332175880) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114783975) (lf 7969849208440028119066) (lf 17114783975) (lf 17114783975)) (lf 15436144742)) (node (node (lf 26941055131661) (lf 8486403096093294919738) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 882809985133166600) (lf 5839151171) (lf 5839151171)) (node (lf 3195149) (lf 936856480001851430) (lf 3195149) (lf 3195149)) (lf 1144031962157006934)))) (node (node (node (node (lf 286731) (lf 14630977560) (lf 286731) (lf 286731)) (node (lf 1466419) (lf 1026940574693621824) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 118753564753928) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293467) (lf 7969903260431649685546) (lf 3293467) (lf 3293467))) (node (node (lf 253963) (lf 136350985551916) (lf 253963) (lf 253963)) (node (lf 102816351084699) (lf 134704133701640) (lf 102816351084699) (lf 102816351084699)) (node (lf 15504007331) (lf 7969687075554907602964) (lf 15504007331) (lf 15504007331)) (lf 3195211)) (node (node (lf 100615985488019) (lf 126459138850916) (lf 100615985488019) (lf 100615985488019)) (node (lf 8338874188302428700867) (lf 134704133701680) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203773452495) (lf 7453205264187376533526) (lf 140203773452495) (lf 140203773452495)) (lf 15033491467)) (node (node (lf 123705863954585) (lf 7379535399074901999670) (lf 123705863954585) (lf 123705863954585)) (node (lf 14027415749) (lf 972859988789870600) (lf 14027415749) (lf 14027415749)) (node (lf 17181868220) (lf 909815090625511456) (lf 17181868220) (lf 17181868220)) (lf 1035926879402246196))) (node (node (node (lf 1335443) (lf 9371720692151699734552) (lf 1335443) (lf 1335443)) (node (lf 169328347856932) (lf 8855401035659521736776) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120901719) (lf 8781316788803793485836) (lf 8120901719) (lf 8120901719)) (node (lf 3195179) (lf 111056983244848) (lf 3195179) (lf 3195179))) (node (node (lf 1695919) (lf 14631223350) (lf 1695919) (lf 1695919)) (node (lf 69823350956091) (lf 134700106809364) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400238163494748198) (lf 936830091722522644) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3277151)) (node (node (lf 48929945329673) (lf 981884785868062764) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687899719) (lf 1103500669249847366) (lf 56630687899719) (lf 56630687899719)) (node (lf 1666396739890462770) (lf 909809593067372566) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116976279532273688)) (node (node (lf 3422871587) (lf 8855337975369133785142) (lf 3422871587) (lf 3422871587)) (node (lf 6375989319) (lf 936836688792256520) (lf 6375989319) (lf 6375989319)) (node (lf 17249018097) (lf 936836689732173856) (lf 17249018097) (lf 17249018097)) (lf 123157785034759))) (node (node (node (lf 13221601413) (lf 8412580072309605793816) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503480342) (lf 1117015867252473942) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1117015867454570696) (lf 909804095509151756) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3506485) (lf 972881979425620030) (lf 3506485) (lf 3506485))) (node (node (lf 12013707411) (lf 109964048269376) (lf 12013707411) (lf 12013707411)) (node (lf 140200551833775) (lf 1103500666028621846) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876169) (lf 936830091722620948) (lf 1876169) (lf 1876169)) (lf 3342703)) (node (node (lf 120407194820755) (lf 1035947772606201900) (lf 120407194820755) (lf 120407194820755)) (node (lf 1646665) (lf 76969035268104) (lf 1646665) (lf 1646665)) (node (lf 8523817079) (lf 7969930271034297679894) (lf 8523817079) (lf 8523817079)) (lf 13422878792)) (node (node (lf 1400875) (lf 9150666024534118629430) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 93461709930504) (lf 15101206735) (lf 15101206735)) (node (lf 3449251) (lf 972888576092618788) (lf 3449251) (lf 3449251)) (lf 1035937874518523976))) (node (node (node (lf 221195) (lf 1144037460855996440) (lf 221195) (lf 221195)) (node (lf 2040001) (lf 1144050659827368056) (lf 2040001) (lf 2040001)) (node (lf 141302345441441) (lf 972854491634925580) (lf 141302345441441) (lf 141302345441441)) (lf 3350935)) (node (node (lf 810731505810817156) (lf 139651399532616) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953559201) (lf 134704670638116) (lf 12953559201) (lf 12953559201)) (node (lf 69826438291535) (lf 7969903248337021779988) (lf 69826438291535) (lf 69826438291535)) (lf 3539321)) (node (node (lf 4228112407) (lf 7379562419573154644020) (lf 4228112407) (lf 4228112407)) (node (lf 13490512069) (lf 891794094777597960) (lf 13490512069) (lf 13490512069)) (node (lf 16577781943) (lf 7969885237237047148570) (lf 16577781943) (lf 16577781943)) (lf 16644104312)) (node (node (lf 1351106279510458380) (lf 1026940574290968634) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430134419) (lf 972881979022753800) (lf 14430134419) (lf 14430134419)) (node (lf 3211535) (lf 936857579513495590) (lf 3211535) (lf 3211535)) (lf 136354475212807)))) (node (node (node (node (lf 548899) (lf 131951596797976) (lf 548899) (lf 548899)) (node (lf 3691405347) (lf 1117015865776078912) (lf 3691405347) (lf 3691405347)) (node (lf 135804250415303) (lf 5903624713299868942348) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277089) (lf 891817184522125360) (lf 3277089) (lf 3277089))) (node (node (lf 1187975) (lf 105565196386356) (lf 1187975) (lf 1187975)) (node (lf 846779546229620890) (lf 1103463281961631756) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 195719848542276) (lf 7231844334202947633172) (lf 195719848542276) (lf 195719848542276)) (lf 3342667)) (node (node (lf 7895918115861830975622) (lf 131956831289446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6778593349) (lf 1103489673596534846) (lf 6778593349) (lf 6778593349)) (node (lf 202317723713616) (lf 891795194289356822) (lf 202317723713616) (lf 202317723713616)) (lf 139647037456395)) (node (node (lf 123708011454617) (lf 8486340043499488362550) (lf 123708011454617) (lf 123708011454617)) (node (lf 13960298692) (lf 882790193923571720) (lf 13960298692) (lf 13960298692)) (node (lf 1720444884563640414) (lf 7305793446681575456800) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 963870384875814966))) (node (node (node (lf 1089541) (lf 1008906382290108440) (lf 1089541) (lf 1089541)) (node (lf 12685058227) (lf 1035947774485250120) (lf 12685058227) (lf 12685058227)) (node (lf 66526426882073) (lf 7674521151578461880332) (lf 66526426882073) (lf 66526426882073)) (node (lf 3391789) (lf 7453367415764194721854) (lf 3391789) (lf 3391789))) (node (node (lf 14027071633) (lf 131953610063926) (lf 14027071633) (lf 14027071633)) (node (lf 69823216705567) (lf 1103486372243030036) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577781959) (lf 81367081992212) (lf 16577781959) (lf 16577781959)) (lf 3375461)) (node (node (lf 119307280507029) (lf 981886984891351084) (lf 119307280507029) (lf 119307280507029)) (node (lf 98530627489893313900199942) (lf 1103512764146368586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007219) (lf 855766398881218582) (lf 2007219) (lf 2007219)) (lf 11543863340)) (node (node (lf 124256760709283) (lf 9150548930943806783542) (lf 124256760709283) (lf 124256760709283)) (node (lf 14027448519) (lf 3221520392) (lf 14027448519) (lf 14027448519)) (node (lf 17248952513) (lf 118753161691172) (lf 17248952513) (lf 17248952513)) (lf 1080966172666970119))) (node (node (node (lf 73735) (lf 7896107267041817853976) (lf 73735) (lf 73735)) (node (lf 135802505322647) (lf 125359359737956) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454455960) (lf 891789696731316236) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3424567) (lf 7969885260326791331908) (lf 3424567) (lf 3424567))) (node (node (lf 14161207443) (lf 125357211287616) (lf 14161207443) (lf 14161207443)) (node (lf 9371810785588751548574) (lf 134700912132128) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1117024664420122824) (lf 7969849205141493235732) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3457393)) (node (node (lf 981871590588432522) (lf 9150666019036560490540) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933703852103) (lf 936825693675814920) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523800679) (lf 7453205266386399789082) (lf 8523800679) (lf 8523800679)) (lf 1785995)) (node (node (lf 1342104577679573002) (lf 1008911882130030650) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 16175079633) (lf 936842186350477320) (lf 16175079633) (lf 16175079633)) (node (lf 3383707) (lf 909820588183601190) (lf 3383707) (lf 3383707)) (lf 1144024264971190279))) (node (node (node (lf 1269899) (lf 9150666008041444212760) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 134699569741832) (lf 1531963) (lf 1531963)) (node (lf 140752589619360) (lf 675621311187435540) (lf 140752589619360) (lf 140752589619360)) (lf 3473729)) (node (node (lf 30238247673875) (lf 136353804124246) (lf 30238247673875) (lf 30238247673875)) (node (lf 4765294659) (lf 134702925594662) (lf 4765294659) (lf 4765294659)) (node (lf 1648386740300070990) (lf 936830092662407188) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 3359103)) (node (node (lf 10805829783) (lf 8486367063997741006900) (lf 10805829783) (lf 10805829783)) (node (lf 119311039013061) (lf 81370168852488) (lf 119311039013061) (lf 119311039013061)) (node (lf 206716307161176) (lf 87963480653856) (lf 206716307161176) (lf 206716307161176)) (lf 900814492534374444)) (node (node (lf 12617883818) (lf 1144037463137697850) (lf 12617883818) (lf 12617883818)) (node (lf 680005) (lf 936856480001851400) (lf 680005) (lf 680005)) (node (lf 3326223) (lf 972888576092618790) (lf 3326223) (lf 3326223)) (lf 1080989263955099748)))) (node (node (node (node (lf 1204357) (lf 7084324427007554584600) (lf 1204357) (lf 1204357)) (node (lf 12550856883) (lf 9371972915721065496640) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 666609713886167052) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309861) (lf 909834881834975280) (lf 3309861) (lf 3309861))) (node (node (lf 1302667) (lf 125356405981236) (lf 1302667) (lf 1302667)) (node (lf 12685107373) (lf 134699570036748) (lf 12685107373) (lf 12685107373)) (node (lf 15369789637) (lf 720657310548230164) (lf 15369789637) (lf 15369789637)) (lf 3342673)) (node (node (lf 1253401) (lf 139654083887216) (lf 1253401) (lf 1253401)) (node (lf 13490495621) (lf 1103512763341062206) (lf 13490495621) (lf 13490495621)) (node (lf 16175194321) (lf 82469680611350) (lf 16175194321) (lf 16175194321)) (lf 864774700399067160)) (node (node (lf 1008911880453079192) (lf 981890284097372214) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1695823) (lf 972862187813158920) (lf 1695823) (lf 1695823)) (node (lf 140754603131118) (lf 7453376406470775062560) (lf 140754603131118) (lf 140754603131118)) (lf 1035927976698888199))) (node (node (node (lf 4630585349) (lf 9371765728147973521432) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 1117015866312949832) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 7305631306099873546252) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211569) (lf 7674737351848366751806) (lf 3211569) (lf 3211569))) (node (node (lf 1812111379) (lf 109963645616186) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405471) (lf 134700107284500) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 936830091722539028) (lf 1892581) (lf 1892581)) (lf 3506533)) (node (node (lf 10805780629) (lf 9371810775139363586092) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821735768159698950) (lf 1103512765085892696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 7969876227838769135638) (lf 1859795) (lf 1859795)) (lf 12080734260)) (node (node (lf 10773132750418740527108) (lf 1117012566570106934) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16040714439) (lf 118753161674760) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 909831583300042788) (lf 3187075) (lf 3187075)) (lf 963875882433953856))) (node (node (node (lf 1237127) (lf 8855401009271242670104) (lf 1237127) (lf 1237127)) (node (lf 1581239) (lf 1117018066544164964) (lf 1581239) (lf 1581239)) (node (lf 120410617757850) (lf 7969876222341210996748) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391803) (lf 972885277960503364) (lf 3391803) (lf 3391803))) (node (node (lf 1677893651) (lf 139650862661696) (lf 1677893651) (lf 1677893651)) (node (lf 1581121) (lf 134700912590880) (lf 1581121) (lf 1581121)) (node (lf 15973761226) (lf 882786897133862932) (lf 15973761226) (lf 15973761226)) (lf 3473779)) (node (node (lf 1302559) (lf 981884786404933684) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 693635708220506120) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798647) (lf 7453250302382673575962) (lf 7986798647) (lf 7986798647)) (lf 1835147)) (node (node (lf 12550758563) (lf 9150449853951027707962) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 111055640854536) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 909831583300042790) (lf 3260681) (lf 3260681)) (lf 1026938371845161046))) (node (node (node (lf 1206988890263601156) (lf 102266124582956) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1414164371814629402) (lf 16441966600) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 7453160227091591118868) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 47832447000599) (lf 16107913328) (lf 47832447000599) (lf 47832447000599)) (node (lf 6644359235) (lf 134704133701670) (lf 6644359235) (lf 6644359235)) (node (lf 16175194287) (lf 7453178242589612261398) (lf 16175194287) (lf 16175194287)) (lf 3473791)) (node (node (lf 12819095703) (lf 8855401024664405458996) (lf 12819095703) (lf 12819095703)) (node (lf 972891882211819716) (lf 82465788182536) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2040055) (lf 972865486348124192) (lf 2040055) (lf 2040055)) (lf 1026915279751708683)) (node (node (lf 12617883788) (lf 9372026955618059157562) (lf 12617883788) (lf 12617883788)) (node (lf 565269) (lf 936857579513495560) (lf 565269) (lf 565269)) (node (lf 3227927) (lf 118753564753958) (lf 3227927) (lf 3227927)) (lf 1080990363466727526))))) (node (node (node (node (node (lf 286725) (lf 102264782405656) (lf 286725) (lf 286725)) (node (lf 167130062790700) (lf 8855337980866691924032) (lf 167130062790700) (lf 167130062790700)) (node (lf 48934106488855) (lf 111056983244808) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195163) (lf 7453376411968333201450) (lf 3195163) (lf 3195163))) (node (node (lf 11611021453) (lf 125355869110316) (lf 11611021453) (lf 11611021453)) (node (lf 103916399648939) (lf 134703328296968) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876195) (lf 693635709025861652) (lf 1876195) (lf 1876195)) (lf 3457353)) (node (node (lf 100615582834835) (lf 16107962480) (lf 100615582834835) (lf 100615582834835)) (node (lf 13624729795) (lf 134702925594672) (lf 13624729795) (lf 13624729795)) (node (lf 16040911023) (lf 7010483406417541988374) (lf 16040911023) (lf 16040911023)) (lf 100064618266635)) (node (node (lf 158331889238040) (lf 8855473082258443518004) (lf 158331889238040) (lf 158331889238040)) (node (lf 1663171) (lf 891795194289242120) (lf 1663171) (lf 1663171)) (node (lf 2105589) (lf 936836688792305696) (lf 2105589) (lf 2105589)) (lf 963869285364187188))) (node (node (node (lf 1597575) (lf 8486276976612030644248) (lf 1597575) (lf 1597575)) (node (lf 6863008549520194945170) (lf 9372026958916594040896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108003719927611542) (lf 7674512144379207122956) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309863) (lf 108857959956528) (lf 3309863) (lf 3309863))) (node (node (lf 1695879) (lf 102266795671606) (lf 1695879) (lf 1695879)) (node (lf 1564735) (lf 1103512759985618956) (lf 1564735) (lf 1564735)) (node (lf 65427854647335) (lf 882786895388770324) (lf 65427854647335) (lf 65427854647335)) (lf 3490135)) (node (node (lf 48930482233367) (lf 8486313016404165951532) (lf 48930482233367) (lf 48930482233367)) (node (lf 56629748359235) (lf 1103512763743715396) (lf 56629748359235) (lf 56629748359235)) (node (lf 974899) (lf 7453250300183650320406) (lf 974899) (lf 974899)) (lf 1026904286984699928)) (node (node (lf 2617548835) (lf 9150449851752004452406) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 882793492458504200) (lf 5302214727) (lf 5302214727)) (node (lf 17249067249) (lf 7969903254934091546656) (lf 17249067249) (lf 17249067249)) (lf 1144014369366392843))) (node (node (node (lf 4630683653) (lf 9371783742546483036184) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 9150666034429723279432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930377) (lf 909804095509135372) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391797) (lf 909831584642318398) (lf 3391797) (lf 3391797))) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (node (lf 140200551866551) (lf 1103489670912180246) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892553) (lf 7969759133148945661972) (lf 1892553) (lf 1892553)) (lf 3260783)) (node (node (lf 10404224882845061103626) (lf 9150548925446248644652) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8486466154191170060422) (lf 720652908340805640) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007269) (lf 8781541974282720559126) (lf 2007269) (lf 2007269)) (lf 12482723851)) (node (node (lf 1324114368157466630) (lf 9371972910223507357750) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1513271052884099144) (lf 111055640772616) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 3293443) (lf 936857579513495588) (lf 3293443) (lf 3293443)) (lf 119860189790215))) (node (node (node (lf 1188989884648439812) (lf 1026943870544150552) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1482905) (lf 1080989269927788644) (lf 1482905) (lf 1482905)) (node (lf 12913288357382309134366) (lf 7674755338759085572108) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244351) (lf 8781623065464292442182) (lf 3244351) (lf 3244351))) (node (node (lf 810731505810817156) (lf 126457259802696) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575613) (lf 134703462531108) (lf 12953575613) (lf 12953575613)) (node (lf 69826572574823) (lf 891794096388620308) (lf 69826572574823) (lf 69826572574823)) (lf 3449251)) (node (node (lf 2080595991) (lf 1008908583192444980) (lf 2080595991) (lf 2080595991)) (node (lf 12101460473106039078920) (lf 81367081844744) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114783959) (lf 855768597904474138) (lf 17114783959) (lf 17114783959)) (lf 15435874315)) (node (node (lf 24741897609229) (lf 9150485882748046737466) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 891817184522125320) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 972885277557686310) (lf 3244301) (lf 3244301)) (lf 125358956118023)))) (node (node (node (node (lf 548875) (lf 15033630744) (lf 548875) (lf 548875)) (node (lf 3691421747) (lf 1035947773948379200) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 1071975465952673800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178785) (lf 909820589526040618) (lf 3178785) (lf 3178785))) (node (node (lf 647199) (lf 139649520484396) (lf 647199) (lf 647199)) (node (lf 855787295844221098) (lf 134704670638088) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1859779) (lf 720657306655916052) (lf 1859779) (lf 1859779)) (lf 3244363)) (node (node (lf 118209782145171) (lf 131956697071716) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 134704670638128) (lf 1613893) (lf 1613893)) (node (lf 9372026984762097385646) (lf 7674566193072293806102) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 126452897726475)) (node (node (lf 123708011454623) (lf 981886985562439734) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027415693) (lf 82469680496648) (lf 14027415693) (lf 14027415693)) (node (lf 2089087) (lf 972865486348222496) (lf 2089087) (lf 2089087)) (lf 1144013269854748683))) (node (node (node (lf 1597587) (lf 6863008534118911098904) (lf 1597587) (lf 1597587)) (node (lf 169328347856916) (lf 9150548940839411433544) (lf 169328347856916) (lf 169328347856916)) (node (lf 5973401625) (lf 5903633720499123699724) (lf 5973401625) (lf 5973401625)) (node (lf 3244331) (lf 118753564753968) (lf 3244331) (lf 3244331))) (node (node (lf 7600842271574581133446) (lf 15033876534) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356211743) (lf 134700106825748) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007367) (lf 972858889278357524) (lf 15504007367) (lf 15504007367)) (lf 3318163)) (node (node (lf 48930482233353) (lf 9371765739143089799212) (lf 48930482233353) (lf 48930482233353)) (node (lf 56630151012419) (lf 134703462727750) (lf 56630151012419) (lf 56630151012419)) (node (lf 2023669) (lf 972859988790083606) (lf 2023669) (lf 2023669)) (lf 1143997877296545816)) (node (node (lf 6644097059) (lf 9150485880549023481910) (lf 6644097059) (lf 6644097059)) (node (lf 7449731143) (lf 972865486348091400) (lf 7449731143) (lf 7449731143)) (node (lf 17249018081) (lf 972865486751203360) (lf 17249018081) (lf 17249018081)) (lf 123157785034763))) (node (node (node (lf 13221666949) (lf 8855301930079440338968) (lf 13221666949) (lf 13221666949)) (node (lf 12282388631) (lf 9371981935014948159574) (lf 12282388631) (lf 12282388631)) (node (lf 1008925627905540248) (lf 972854491231862796) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3522869) (lf 8781623061066245931070) (lf 3522869) (lf 3522869))) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833759) (lf 134700241502230) (lf 140200551833759) (lf 140200551833759)) (node (lf 2040049) (lf 972858889278455828) (lf 2040049) (lf 2040049)) (lf 3375473)) (node (node (lf 120409073901723) (lf 1117012565899018284) (lf 120409073901723) (lf 120409073901723)) (node (lf 44535120453701) (lf 882782497342062600) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147495) (lf 972859989193064470) (lf 8121147495) (lf 8121147495)) (lf 14362402902)) (node (node (lf 10994520700901422022666) (lf 9372026953419035902006) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16174948559) (lf 882798990016725000) (lf 16174948559) (lf 16174948559)) (node (lf 3482023) (lf 111056983244836) (lf 3482023) (lf 3482023)) (lf 1080973870792310856))) (node (node (node (lf 352267) (lf 9371972893730832941080) (lf 352267) (lf 352267)) (node (lf 16711688345) (lf 9150666049822886068324) (lf 16711688345) (lf 16711688345)) (node (lf 141302345375905) (lf 5903633724897170210836) (lf 141302345375905) (lf 141302345375905)) (lf 3375425)) (node (node (lf 98966046916740) (lf 14631485526) (lf 98966046916740) (lf 98966046916740)) (node (lf 17248559265) (lf 16442441764) (lf 17248559265) (lf 17248559265)) (node (lf 1648379043718676558) (lf 909808494898135060) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 3187075)) (node (node (lf 6375596055) (lf 981890283963154484) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013063) (lf 909808493555515400) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577650871) (lf 7674755346455666966554) (lf 16577650871) (lf 16577650871)) (lf 16643981323)) (node (node (lf 1351104630041640972) (lf 1117012566838542394) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569923) (lf 104459913379848) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 972886377069330470) (lf 3244303) (lf 3244303)) (lf 136354475335800)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349643374616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550840499) (lf 1144037463540351040) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 666609713080860684) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178789) (lf 909831583300042800) (lf 3178789) (lf 3178789))) (node (node (lf 1302673) (lf 109963242962996) (lf 1302673) (lf 1302673)) (node (lf 855786745484361882) (lf 1103464381473275916) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 195719848542244) (lf 7305631310497920057364) (lf 195719848542244) (lf 195719848542244)) (lf 3178833)) (node (node (lf 7896026202252887867526) (lf 136354877866086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13490495683) (lf 1103490773108179006) (lf 13490495683) (lf 13490495683)) (node (lf 202317723713584) (lf 909809593067274262) (lf 202317723713584) (lf 202317723713584)) (lf 10201653272)) (node (node (lf 123708011454609) (lf 8855274924974350483510) (lf 123708011454609) (lf 123708011454609)) (node (lf 13960298636) (lf 891797393312530440) (lf 13960298636) (lf 13960298636)) (node (lf 1720444884563640382) (lf 7674728328156437577760) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 963870381587218443))) (node (node (node (lf 872488965) (lf 8412535036313332006936) (lf 872488965) (lf 872488965)) (node (lf 12148170901) (lf 1117012567778066504) (lf 12148170901) (lf 12148170901)) (node (lf 8120901705) (lf 7969669056758351577100) (lf 8120901705) (lf 8120901705)) (node (lf 3457325) (lf 7674728344649111994430) (lf 3457325) (lf 3457325))) (node (node (lf 114359947894924) (lf 136351656640566) (lf 114359947894924) (lf 114359947894924)) (node (lf 11732417495893935570974) (lf 1103489670777962516) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 131407143526599) (lf 882786895388786708) (lf 131407143526599) (lf 131407143526599)) (lf 3391845)) (node (node (lf 10805780631) (lf 9371783753541599313964) (lf 10805780631) (lf 10805780631)) (node (lf 98531217785703672605851654) (lf 1103500669920936016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 7305793441184017317910) (lf 2023651) (lf 2023651)) (lf 12080021511)) (node (node (lf 55528894275619) (lf 123159933534262) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040730831) (lf 104457765683208) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 909820588183601188) (lf 17248821441) (lf 17248821441)) (lf 1080966172666970123))) (node (node (node (lf 188423) (lf 1008916277894905880) (lf 188423) (lf 188423)) (node (lf 1107989974220161174) (lf 126458871365734) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14698561738) (lf 909804095509233676) (lf 14698561738) (lf 14698561738)) (node (lf 3473719) (lf 891820484667686980) (lf 3473719) (lf 3473719))) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (node (lf 9371810785588751483038) (lf 134700912214048) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16040878283) (lf 7305793440084505690132) (lf 16040878283) (lf 16040878283)) (lf 3482023)) (node (node (lf 981886983952621706) (lf 6863008549512073887796) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 44535120453641) (lf 972854491231649800) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800663) (lf 7969714100451206758426) (lf 8523800663) (lf 8523800663)) (lf 1835015)) (node (node (lf 11745468587) (lf 8412580091001303466042) (lf 11745468587) (lf 11745468587)) (node (lf 15101206673) (lf 104457765781512) (lf 15101206673) (lf 15101206673)) (node (lf 3178761) (lf 108856349163558) (lf 3178761) (lf 3178761)) (lf 1144024265575612488))) (node (node (node (lf 1400971) (lf 9372026936926361485336) (lf 1400971) (lf 1400971)) (node (lf 34638576050203) (lf 134700106678280) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589553824) (lf 7010438369321756573716) (lf 140752589553824) (lf 140752589553824)) (lf 3522881)) (node (node (lf 47830433718291) (lf 1835226) (lf 47830433718291) (lf 47830433718291)) (node (lf 5033730115) (lf 134703328296998) (lf 5033730115) (lf 5033730115)) (node (lf 16175194343) (lf 972858889681436692) (lf 16175194343) (lf 16175194343)) (lf 3383707)) (node (node (lf 12819112095) (lf 8855301945472603127860) (lf 12819112095) (lf 12819112095)) (node (lf 14027399365) (lf 1071938082556772360) (lf 14027399365) (lf 14027399365)) (node (lf 25233924214) (lf 891800691847495712) (lf 25233924214) (lf 25233924214)) (lf 963864887317676076)) (node (node (lf 11611226252) (lf 9371972912422530613306) (lf 11611226252) (lf 11611226252)) (node (lf 679957) (lf 972885277557686280) (lf 679957) (lf 679957)) (node (lf 3195157) (lf 111056983244838) (lf 3195157) (lf 3195157)) (lf 1080989262411497483)))) (node (node (node (node (lf 1335429) (lf 7379472332187444281368) (lf 1335429) (lf 1335429)) (node (lf 12282388643) (lf 8855473088855513284672) (lf 12282388643) (lf 12282388643)) (node (lf 1108004270019068102) (lf 7010429357724455305228) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162407) (lf 972885277557686320) (lf 3162407) (lf 3162407))) (node (node (lf 1433739) (lf 126455917625396) (lf 1433739) (lf 1433739)) (node (lf 12953559221) (lf 1103489670241091596) (lf 12953559221) (lf 12953559221)) (node (lf 134155788370116) (lf 8781370836397368541204) (lf 134155788370116) (lf 134155788370116)) (lf 3391829)) (node (node (lf 18143619768341) (lf 139654620758136) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369543813) (lf 1103490773510832196) (lf 15369543813) (lf 15369543813)) (node (lf 141303419363537) (lf 891795194289373206) (lf 141303419363537) (lf 141303419363537)) (lf 900803497418096664)) (node (node (lf 1008911880453079184) (lf 1008911881861595190) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436465227) (lf 87963346403336) (lf 5436465227) (lf 5436465227)) (node (lf 1153061708850118846) (lf 7674737335355692335136) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 1035927978913873974))) (node (node (node (lf 1409392645) (lf 7084387477402337886232) (lf 1409392645) (lf 1409392645)) (node (lf 30239992635415) (lf 1144037464077221960) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509769) (lf 7453205258689818394636) (lf 123709622509769) (lf 123709622509769)) (node (lf 3244337) (lf 7969885257028256448574) (lf 3244337) (lf 3244337))) (node (node (lf 5570207763) (lf 14631256122) (lf 5570207763) (lf 5570207763)) (node (lf 140200686117051) (lf 1103469879702585366) (lf 140200686117051) (lf 140200686117051)) (node (lf 16712081639) (lf 972858889278373908) (lf 16712081639) (lf 16712081639)) (lf 3539301)) (node (node (lf 14563877013) (lf 981894681472860204) (lf 14563877013) (lf 14563877013)) (node (lf 127008023060679) (lf 134706147213406) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859763) (lf 7453376400973216923670) (lf 1859763) (lf 1859763)) (lf 12214255623)) (node (node (lf 10773348923200854310916) (lf 1144034164334379062) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712209) (lf 3221536776) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 972881979022753828) (lf 3195139) (lf 3195139)) (lf 1080969471201902599))) (node (node (node (lf 1630343) (lf 9150548914451132366872) (lf 1630343) (lf 1630343)) (node (lf 16711688375) (lf 1144039664308437092) (lf 16711688375) (lf 16711688375)) (node (lf 69825364418639) (lf 7453376395475658784780) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440955) (lf 7674755370644922777670) (lf 3440955) (lf 3440955))) (node (node (lf 3556941843) (lf 117661166649416) (lf 3556941843) (lf 3556941843)) (node (lf 35738356162593) (lf 16441983012) (lf 35738356162593) (lf 35738356162593)) (node (lf 15973761194) (lf 8781532965983954173972) (lf 15973761194) (lf 15973761194)) (lf 3252619)) (node (node (lf 2214846491) (lf 1008906384169156660) (lf 2214846491) (lf 2214846491)) (node (lf 48933166948361) (lf 720657306387382280) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986667575) (lf 909811792090628122) (lf 7986667575) (lf 7986667575)) (lf 15301927012)) (node (node (lf 6862972516324592599178) (lf 9371810782835944980538) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 712787) (lf 114354578391048) (lf 712787) (lf 712787)) (node (lf 3293449) (lf 972881979022753830) (lf 3293449) (lf 3293449)) (lf 1035945571099918422))) (node (node (node (lf 147335430619140) (lf 105564659515436) (lf 147335430619140) (lf 147335430619140)) (node (lf 1414164371814563866) (lf 16441982984) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6778806339) (lf 7674521155976508391444) (lf 6778806339) (lf 6778806339)) (lf 3227975)) (node (node (lf 47832447049751) (lf 16644784248) (lf 47832447049751) (lf 47832447049751)) (node (lf 13356277955) (lf 134704670638118) (lf 13356277955) (lf 13356277955)) (node (lf 140203907735783) (lf 7969687076654419230742) (lf 140203907735783) (lf 140203907735783)) (lf 3506559)) (node (node (lf 855771900802187414) (lf 1035947773143072820) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 181424653688842) (lf 82465922400264) (lf 181424653688842) (lf 181424653688842)) (node (lf 16712130777) (lf 87964151758880) (lf 16712130777) (lf 16712130777)) (lf 1035922481355735084)) (node (node (lf 12819226795) (lf 9372062984415078187066) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257321074708) (lf 972886377069330440) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3277079) (lf 909820588183650346) (lf 3277079) (lf 3277079)) (lf 1117019160485757030))))) (node (node (node (node (node (lf 548869) (lf 105563317338136) (lf 548869) (lf 548869)) (node (lf 167133284016172) (lf 9371846814931498893376) (lf 167133284016172) (lf 167133284016172)) (node (lf 52232641470487) (lf 972891874627551240) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244315) (lf 7969885246033140170794) (lf 3244315) (lf 3244315))) (node (node (lf 11610988677) (lf 126455380754476) (lf 11610988677) (lf 11610988677)) (node (lf 103916399583387) (lf 134703462531080) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892579) (lf 693635709696950292) (lf 1892579) (lf 1892579)) (lf 3490121)) (node (node (lf 100615985504407) (lf 16644833400) (lf 100615985504407) (lf 100615985504407)) (node (lf 14161600707) (lf 134703328297008) (lf 14161600707) (lf 14161600707)) (node (lf 17114718415) (lf 7231844335302459260950) (lf 17114718415) (lf 17114718415)) (lf 105562176487435)) (node (node (lf 158333969637406) (lf 9150666023434607001652) (lf 158333969637406) (lf 158333969637406)) (node (lf 1794251) (lf 909809593067159560) (lf 1794251) (lf 1794251)) (node (lf 2105533) (lf 972865486348140576) (lf 2105533) (lf 2105533)) (lf 119858847449099))) (node (node (node (lf 1204363) (lf 8855211858086892765208) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 9372062987713613070400) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 7969660049559096819724) (lf 1777753) (lf 1777753)) (node (lf 3326247) (lf 936859778536783920) (lf 3326247) (lf 3326247))) (node (node (lf 1433759) (lf 105565330604086) (lf 1433759) (lf 1433759)) (node (lf 35738356244535) (lf 1103464382010146836) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012121219142) (lf 891794094777729044) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3162463)) (node (node (lf 48929945346057) (lf 6863008545114027376684) (lf 48929945346057) (lf 48929945346057)) (node (lf 47834058006599) (lf 1103492972668338246) (lf 47834058006599) (lf 47834058006599)) (node (lf 811059) (lf 7969759134248457289750) (lf 811059) (lf 811059)) (lf 1035911486239457304)) (node (node (lf 2885984291) (lf 9371810780636921724982) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 891800691847462920) (lf 6375989323) (lf 6375989323)) (node (lf 17249067233) (lf 909815091967901728) (lf 17249067233) (lf 17249067233)) (lf 900822189115768890))) (node (node (node (lf 4630814725) (lf 7896071238244798824472) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503578646) (lf 9372026963314640552008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622395033) (lf 972854491231846412) (lf 123709622395033) (lf 123709622395033)) (node (lf 3424565) (lf 7969930293024530235454) (lf 3424565) (lf 3424565))) (node (node (lf 10134659219) (lf 136351925076026) (lf 10134659219) (lf 10134659219)) (node (lf 140200551866543) (lf 1103490770423824406) (lf 140200551866543) (lf 140200551866543)) (node (lf 1974501) (lf 882786895388868628) (lf 1974501) (lf 1974501)) (lf 3285391)) (node (node (lf 1270031589404983306) (lf 123159933452332) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 8486466157489772093574) (lf 76968229961736) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2007221) (lf 7674755344256643710998) (lf 2007221) (lf 2007221)) (lf 12886007872)) (node (node (lf 1324114369164140550) (lf 8855473083357955145782) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 184725470322760) (lf 118753161691144) (lf 184725470322760) (lf 184725470322760)) (node (lf 3318163) (lf 972886377069330468) (lf 3318163) (lf 3318163)) (lf 123158725189704))) (node (node (node (lf 1188989885655097350) (lf 1080987066072694808) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 2039989) (lf 1144040764222718054) (lf 2039989) (lf 2039989)) (node (lf 141302345441489) (lf 7969903243938975268876) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277119) (lf 972888576495386698) (lf 3277119) (lf 3277119))) (node (node (lf 83572884127876) (lf 131954818023496) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115691421857) (lf 134703730999332) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129856897103) (lf 8781541973183208931348) (lf 62129856897103) (lf 62129856897103)) (lf 3473785)) (node (node (lf 4228112411) (lf 8855274923874838855732) (lf 4228112411) (lf 4228112411)) (node (lf 114912455614661) (lf 855765297221763080) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114783927) (lf 7305793443383040573466) (lf 17114783927) (lf 17114783927)) (lf 16107233392)) (node (node (lf 26941055082509) (lf 9371846811632964010042) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 909831583300042760) (lf 14698602707) (lf 14698602707)) (node (lf 3293453) (lf 107758448312358) (lf 3293453) (lf 3293453)) (lf 125358956118027)))) (node (node (node (node (lf 286739) (lf 125354526933016) (lf 286739) (lf 286739)) (node (lf 3959857203) (lf 1080983770222166080) (lf 3959857203) (lf 3959857203)) (node (lf 119311441748167) (lf 5534689831825006821388) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211553) (lf 8781559999676346351658) (lf 3211553) (lf 3211553))) (node (node (lf 1216014782356865030) (lf 100067638165556) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 855787295844221082) (lf 16442441736) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1859747) (lf 720657306790133780) (lf 1859747) (lf 1859747)) (lf 3260747)) (node (node (lf 118209782210711) (lf 136354743648356) (lf 118209782210711) (lf 118209782210711)) (node (lf 4899512387) (lf 16442441776) (lf 4899512387) (lf 4899512387)) (node (lf 1974385) (lf 7969714098252183502870) (lf 1974385) (lf 1974385)) (lf 131950455947275)) (node (node (lf 106113677861009) (lf 1008908583326662710) (lf 106113677861009) (lf 106113677861009)) (node (lf 13624713357) (lf 1071939182068416520) (lf 13624713357) (lf 13624713357)) (node (lf 69826975096895) (lf 7453340377673756033056) (lf 69826975096895) (lf 69826975096895)) (lf 837769590141796363))) (node (node (node (lf 1597603) (lf 7084369463003828371480) (lf 1597603) (lf 1597603)) (node (lf 1387137825643986964) (lf 9371909869724328706120) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882121) (lf 7305586270103599759372) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260715) (lf 1071975465952673840) (lf 3260715) (lf 3260715))) (node (node (lf 10805715085) (lf 125356540198966) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956087) (lf 1103475377126588436) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577847527) (lf 81370168983572) (lf 16577847527) (lf 16577847527)) (lf 3342687)) (node (node (lf 88520954929301) (lf 7084387488397454164012) (lf 88520954929301) (lf 88520954929301)) (node (lf 56630687883331) (lf 1103496271471706186) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007267) (lf 7453340372176197894166) (lf 2007267) (lf 2007267)) (lf 11543830572)) (node (node (lf 12013887651) (lf 9371846809433940754486) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 87967238717448) (lf 7449862223) (lf 7449862223)) (node (lf 17249018049) (lf 108856349081636) (lf 17249018049) (lf 17249018049)) (lf 1026922976333217803))) (node (node (node (lf 107762072780933) (lf 9150449835259330035736) (lf 107762072780933) (lf 107762072780933)) (node (lf 12819292311) (lf 9150666042126304673878) (lf 12819292311) (lf 12819292311)) (node (lf 1117015867454570648) (lf 76972122488844) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3359031) (lf 7453376426261984362564) (lf 3359031) (lf 3359031))) (node (node (lf 10403111059) (lf 14631305280) (lf 10403111059) (lf 10403111059)) (node (lf 7084410014100092207262) (lf 134700509478938) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1974473) (lf 7305766418486741418004) (lf 1974473) (lf 1974473)) (lf 3408241)) (node (node (lf 120409073868947) (lf 1026943871886327852) (lf 120409073868947) (lf 120409073868947)) (node (lf 48933166964805) (lf 891789696731021320) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147479) (lf 8781623039076013375510) (lf 8121147479) (lf 8121147479)) (lf 1785991)) (node (node (lf 1342096881098178570) (lf 9372062982216054931510) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 15101206729) (lf 891806189405683720) (lf 15101206729) (lf 15101206729)) (node (lf 3514795) (lf 972891874627551268) (lf 3514795) (lf 3514795)) (lf 1080973871060746312))) (node (node (node (lf 614411) (lf 8855473066865280729112) (lf 614411) (lf 614411)) (node (lf 2039961) (lf 9372026978707803340900) (lf 2039961) (lf 2039961)) (node (lf 140752589619408) (lf 675621310382129172) (lf 140752589619408) (lf 140752589619408)) (lf 3408193)) (node (node (lf 98966248267908) (lf 15034138710) (lf 98966248267908) (lf 98966248267908)) (node (lf 1153027620231151776) (lf 134706147213348) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1648386740367253582) (lf 8781559987581718446100) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3219847)) (node (node (lf 6375858207) (lf 1008911881727377460) (lf 6375858207) (lf 6375858207)) (node (lf 14027399367) (lf 936830091722391560) (lf 14027399367) (lf 14027399367)) (node (lf 9372063017957162926262) (lf 7969903251635556663322) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 16644137080)) (node (node (lf 1351106279510409228) (lf 1144034164602814522) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569875) (lf 891820483057057800) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 108857959956518) (lf 3260687) (lf 3260687)) (lf 136354475212811)))) (node (node (node (node (lf 1106053) (lf 139648178307096) (lf 1106053) (lf 1106053)) (node (lf 12148170915) (lf 8855464081656258527296) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 666609713215078412) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195173) (lf 972881979022753840) (lf 3195173) (lf 3195173))) (node (node (lf 1433745) (lf 14631206964) (lf 1433745) (lf 1433745)) (node (lf 12953559227) (lf 134699569938444) (lf 12953559227) (lf 12953559227)) (node (lf 1603336999258325028) (lf 7453205263087864905748) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3211601)) (node (node (lf 7896026205551489900678) (lf 139653412798566) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15369543875) (lf 1103496270666399806) (lf 15369543875) (lf 15369543875)) (node (lf 202317723467824) (lf 936831191234150422) (lf 202317723467824) (lf 202317723467824)) (lf 774702707851493400)) (node (node (lf 864779649745617040) (lf 9150422830154240180278) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13557596300) (lf 909811792090447880) (lf 13557596300) (lf 13557596300)) (node (lf 1720444884563509310) (lf 7969876233336327274528) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 123157516566535))) (node (node (node (lf 1409359877) (lf 8855256894083166552088) (lf 1409359877) (lf 1409359877)) (node (lf 12685058197) (lf 1144034165542338632) (lf 12685058197) (lf 12685058197)) (node (lf 5973286937) (lf 7453178237092054122508) (lf 5973286937) (lf 5973286937)) (node (lf 3522861) (lf 7969876249829001691198) (lf 3522861) (lf 3522861))) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (node (lf 11732696719620923932702) (lf 1103490770289606676) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 135805726941383) (lf 891794094777745428) (lf 135805726941383) (lf 135805726941383)) (lf 3424613)) (node (node (lf 119307817394327) (lf 8486367059599694495788) (lf 119307817394327) (lf 119307817394327)) (node (lf 98531217821732469624815622) (lf 134704133816400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023635) (lf 7453367393773962166294) (lf 2023635) (lf 2023635)) (lf 12080701492)) (node (node (lf 55528894341157) (lf 1026940574022533174) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 107756703219720) (lf 13893198023) (lf 13893198023)) (node (lf 9482770504547611443392) (lf 111055640854564) (lf 9482770504547611443392) (lf 9482770504547611443392)) (lf 900825483422728199))) (node (node (node (lf 319495) (lf 9150485864056349065240) (lf 319495) (lf 319495)) (node (lf 12953510069) (lf 136354476015736) (lf 12953510069) (lf 12953510069)) (node (lf 14698561690) (lf 7453340366678639755276) (lf 14698561690) (lf 14698561690)) (node (lf 3522871) (lf 7969930296323065118788) (lf 3522871) (lf 3522871))) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (node (lf 9371810785588483047582) (lf 1103489671583268896) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040878251) (lf 7453367392674450538516) (lf 16040878251) (lf 16040878251)) (lf 3359091)) (node (node (lf 981886983751221386) (lf 7084369478396991160372) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 48933166964745) (lf 76972122275848) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523800631) (lf 909811792090529818) (lf 8523800631) (lf 8523800631)) (lf 1835143)) (node (node (lf 11611234467) (lf 8486367067296275890234) (lf 11611234467) (lf 11611234467)) (node (lf 16174948497) (lf 107756703318024) (lf 16174948497) (lf 16174948497)) (node (lf 3211529) (lf 111055640854566) (lf 3211529) (lf 3211529)) (lf 1144024264971190283))) (node (node (node (lf 1663115) (lf 98967589650476) (lf 1663115) (lf 1663115)) (node (lf 32439015923739) (lf 134700240912392) (lf 32439015923739) (lf 32439015923739)) (node (lf 1153045214162190496) (lf 7231799298206673846292) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3547567)) (node (node (lf 30238650343447) (lf 15302606948) (lf 30238650343447) (lf 30238650343447)) (node (lf 5033746499) (lf 134703462531110) (lf 5033746499) (lf 5033746499)) (node (lf 17114734831) (lf 5903651740395191353366) (lf 17114734831) (lf 17114734831)) (lf 3408255)) (node (node (lf 10671579287) (lf 9371810779537410097204) (lf 10671579287) (lf 10671579287)) (node (lf 14564270277) (lf 693636807732150280) (lf 14564270277) (lf 14564270277)) (node (lf 206716307161176) (lf 909815090625413152) (lf 206716307161176) (lf 206716307161176)) (lf 119858311290924)) (node (node (lf 103365704237196) (lf 8855473085556978401338) (lf 103365704237196) (lf 103365704237196)) (node (lf 729109) (lf 107758448312328) (lf 729109) (lf 729109)) (node (lf 3162391) (lf 972891874627551270) (lf 3162391) (lf 3162391)) (lf 1144039658738401380)))) (node (node (node (node (lf 1597573) (lf 7895981166252251250712) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 9150620994035402981440) (lf 12282388627) (lf 12282388627)) (node (lf 972895731106496662) (lf 7231790286609372577804) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211559) (lf 909835981346619440) (lf 3211559) (lf 3211559))) (node (node (lf 1695883) (lf 131953475846196) (lf 1695883) (lf 1695883)) (node (lf 12953559213) (lf 1103490769752735756) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 81366410887188) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 13745439023113) (lf 6715425585324827770924) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026930679425286276) (lf 1103496271069052996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17248952529) (lf 909809593067290646) (lf 17248952529) (lf 17248952529)) (lf 963853892201398296)) (node (node (lf 8265006124671624741008) (lf 8412580088802280210486) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5436465223) (lf 87963480621064) (lf 5436465223) (lf 5436465223)) (node (lf 140754603131070) (lf 7969885240535582031904) (lf 140754603131070) (lf 140754603131070)) (lf 1080963973643681799))) (node (node (node (lf 2483134469) (lf 7896044216647034552344) (lf 2483134469) (lf 2483134469)) (node (lf 34638307581975) (lf 9371972920119112007752) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 7674566187574735667212) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260721) (lf 891817186132803646) (lf 3260721) (lf 3260721))) (node (node (lf 1812127763) (lf 15033909306) (lf 1812127763) (lf 1812127763)) (node (lf 140200686117047) (lf 134700241027094) (lf 140200686117047) (lf 140200686117047)) (node (lf 1974503) (lf 765693303735009300) (lf 1974503) (lf 1974503)) (lf 3359079)) (node (node (lf 14563942553) (lf 9371846803936382615596) (lf 14563942553) (lf 14563942553)) (node (lf 127008023044291) (lf 666609712007053320) (lf 127008023044291) (lf 127008023044291)) (node (lf 1728691) (lf 7674737329858134196246) (lf 1728691) (lf 1728691)) (lf 12214919222)) (node (node (lf 10773348927598900822020) (lf 1117015865104990262) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 62127843434569) (lf 104457765699592) (lf 62127843434569) (lf 62127843434569)) (node (lf 3227907) (lf 909834881834975268) (lf 3227907) (lf 3227907)) (lf 1080969471201902603))) (node (node (node (lf 40133852209157) (lf 1026940572009267224) (lf 40133852209157) (lf 40133852209157)) (node (lf 1499289) (lf 1144040763820064870) (lf 1499289) (lf 1499289)) (node (lf 1576312102153994270) (lf 7674737324360576057356) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3473723) (lf 7969903275824812474438) (lf 3473723) (lf 3473723))) (node (node (lf 1677893637) (lf 14631370824) (lf 1677893637) (lf 1677893637)) (node (lf 175926223028272) (lf 16442064932) (lf 175926223028272) (lf 175926223028272)) (node (lf 15973564586) (lf 7453376399873705295892) (lf 15973564586) (lf 15973564586)) (lf 3375481)) (node (node (lf 2214846487) (lf 8855256909476329340980) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852041) (lf 81366276538376) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114800375) (lf 972862187813339162) (lf 17114800375) (lf 17114800375)) (lf 15301640203)) (node (node (lf 1417261) (lf 7896107285733515526202) (lf 1417261) (lf 1417261)) (node (lf 680003) (lf 118753161773064) (lf 680003) (lf 680003)) (node (lf 3326217) (lf 891820483057057830) (lf 3326217) (lf 3326217)) (lf 1080981567373705302))) (node (node (node (lf 1206988890263601156) (lf 109962706092076) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1414162721943142426) (lf 134701583253512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806307) (lf 7969669061156398088212) (lf 6778806307) (lf 6778806307)) (lf 3260743)) (node (node (lf 84022336846697872777953286) (lf 17047437438) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624713411) (lf 16442441766) (lf 13624713411) (lf 13624713411)) (node (lf 140203907735759) (lf 693636812295585814) (lf 140203907735759) (lf 140203907735759)) (lf 3539327)) (node (node (lf 1318945) (lf 1117012566435889204) (lf 1318945) (lf 1318945)) (node (lf 1486230763019452426) (lf 82466593488904) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2105593) (lf 882793492458553376) (lf 2105593) (lf 2105593)) (lf 1116987274648551468)) (node (node (lf 16040452267) (lf 7896107289032050409536) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 108857959956488) (lf 1761367) (lf 1761367)) (node (lf 3293463) (lf 7453340383171314171946) (lf 3293463) (lf 3293463)) (lf 1117024658043895920))))))
set_option maxRecDepth 524288 in
private def p26842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a405f89b982923d840e9499b82ce266c16d8f230cca26e47bc8ed91b12049c08f858f85d60a441768e0d08b22634131826b12b626ec7aa864d0cee1bac2c789bd0b3e15242bb458f8b1e15da791c16700d62f445c382751f0602fc7b781489373015c0358d25186209d476681e31e4607424cdcfc508b2266c7e489b9040624ac27081f70a6a161c2cf4fc989ee16942d04f5d9eba356411f8cfa9ebb01ac0b38f5d1f8f375c6e98d1f189609d405f81e31edb05240e88f619ec218227aec06b047e34ac5c38d25186209d40d4803503c63d740e946698d5a19a2332c05702ce3e0c3328ecc8c4b3db431246658c421b743324fc588b2266c4de82ab131a0a5429e84e08d2719ac3494fc38dda180a7e0c3b507291bf600a86fd0c493efe05c811d01fd3ef623983d89f7705cc0564fb985fa0c7a7a1cf4303a53b1e04785111d8d071602b81c49f6f0e840474fb58bde023a30ec44708ed01fe30e807e9f67229415788b89f63047c0304faf8cf2175233dcee70cf53eb609a81969f57065c2394fa983be08127d3c07100ee0e5277ecefd011d1a2e377868a9f43014c04785e90dda175403280051d9d3bfe2c884648cfb023c77f81008bdb023c2f485ed0dda1b742ea867d1f420cca7d2c69507813e8e1ad83c09f3b059c0358f9c9f43001c0324f9f847e3b627cec0bf047e3cda7cdc1d3001e05127ccc1e31f2f00d403f4f959e7218b27c9c05306aa0cd22f9c5f3011d3e4604785e90dda17540324f8f80a6048c0804f8d88123cda7c5c5e9011d3b1e76382089f130d541e04ecf9d9e07122e0c5c10cf93e1e2348e868db31bc436c852a9eb73d6c3124f85827a03927bdc0531ef53e0e13a82b49f033ce431e4f7f82463df602980669ef700e40304f7982463b627bbc0531ddd3c2e16e82089db3014c78586ad0c4a070c00780051db13c2e02985dd0bfe3c2a77ecefd038d199e36386669eeb3c043034ee1802a023c77085bc9ee71ab43184f71818e3d1a341c66b0d053dbe3348f6d8d5a182a30ec61d011d3a0e0478e8307813dae04783c51d073a0c2f44f699eb20b8a79dcf3b03053d9e05f80fe839b01b40e64f6585560b7a7b1c6f70cb71bc432d4f618d8e18ba7afc1cf1ebb01ec3188f5b8d5a179a7acc6e30ce1171e2e3869a8dfb1ab42e245cf8b9e1a7a371c6e50dc517c62f8808e8d4b1a9435886fc8d3b1bc434e4f57823a08b27aac20f04593a663148e9904093c96070822c8cdb06a47928ecc8cb30b7c33686589ea70f4c2904f51841e08aa7a7c54b0ae93d3610882b104f53b060578ef68de71bd43798ec09e97196437a86df0ae93d261da80ac8da7025404d86d29e8f016c0bd824f02213d160e78f43811e3b843154f418dda18a279fc12300c13cf636e86209e77184479cc6dd0bb13cae02b8f2a9e6f01540478eff02053cd637a86589e6702cc234819e9e6301a40f3807e9e5f3ae42ba4f2d8c563c141034f2b806e018275dcebb0ae9178e37785e29d933b241034f298bd6023a769c52b1da61aca793c06d00ae06a47898f25839e3c8e30f8f218dde18aa77ecefd0c413c7e02b8f129e3b01c405880889e37057477cc08f00fa18762f486ed0bc11726443889d036e242a2e3c08f0b9217ca2ddc61d0c4a16ec2e385d50d023be22e0c5c11e3317b40474ef99df2019278bc6dd0cf93c5631286ad0d013c4e0d481c49e23046c787c2e9032d3c3617b840906753c2e030800301fd3c2603d82051e0f178c782c6ef0c753c0e03b83b101593bee77d808e9e031b742fd4eff8bf63bf636e85ec9df717bc74780fe8c83171c3204ef9800e0cd277bc0710da517de37685f69deb015476f4ef380aa3bc601c81231ddf018473bc08f1cee1752776c6c70c113b5676a861c9dd7059407f4ee98dda1872773c6ef0c0919e637686789dcb051c771c08f0c0a3b8637785ea8d1f1824363868e9dbf023c2f485bb1dbb18340c24edb818e04422fec5fd0d8e188a76cc0ff00c23b5e2fb8ed58dda17522fac6ef0be93b4e37a86d69da3171c3124ecf8c4a023c2e385f082ab01cc0aa4ecd8352070a765c2051d93023c763c6391cef1bb42f446d3809202222e6c5cd0da5195e2a585d30b290566039815885a7152c73b42d185a6029c16845d18ba2195a756cead0cb1173e2e786e89d8b3ad42e9c5d30de53b0e2a685729d83152c2cb4ea59d4a196275fc20f1d7b15dc75dc22d1d731b84322c6f10c89172e37185cb0ce20b7a2e9c5d30dbe15da75bc54b0aed19b62e9866c9d6b155c2cb4eb385c2091c758c66d0c9f1bd43274eaf8de63ab637a86429d5708341164ea981f6091a753c55f0b393a9637a86de8c8f1b943234ea383fa0772750c38707253a7e2ab82af04893a7606380e49d37081c30e8e998dda18e274bc29b05253a562d48e93853e162a748c05d068615a41a04e8f8d8e17f2746c05d076e3a2e1a184ad0966150220fc569083e01741db83429d1301741db83409d0f160c09f845287e303341f84e858a6a14ec21046a78dda1a9a0d0c093014206720cdc1a1012a066a741c6ed0d29108e2118537083d3a06236858a9cff0ecc02e836705fa0d0a73ec575092a39ee37086b58de21ad273cc5310b1539de2ba85950dbe39d637a86f29ce7153c21985769ce3035c0a94e6f8aa215da736c2030a2d39ae10882a704f1) (q (ReplayFast.packedGroup 6 0x19ac36546af8cd61aba34dc66b0d351ab635686c88c371ab430d46ab8d8e1aaa309c6c70c2516f637785bc8c2f1bbc30b452b8db614aa2e2c6d70a5500562e280148b87170c00a45bf8b7e00522dec5bd002916e62dc80148c63014c3184d6180a6057409480370c61334602b8ecc98af02fc02a8eea933701d475142398a8e08e20eec07503b90d0e02e83428223016c088411780b6045a08cc05b023102260388088822b016c08a411380b6044a24ec545093918ae0398e7082a701cc0a9415180e605420abc07302ad0d1602e8344868f01741a3434180ba0d022f5c1311ee105161828e88814f169c2c5408f84023d22033c067014e376c70a81451b1e35840ae8dff00d62f9c3058cd10262023a2ecce99039d023e063805b022a391430381a900ae073c793862d0c56127c36e86ef0bb217ac0478fb70756390471c8e7f082a38cc4cd8e428c1705740948f2b0bdf176436e8611030905166ff81a91ac201ac70a812f19a23dbc62b81e3007a3d7a053c067014e05146ae8dd71bfa31540d48dbb03ca36da15bc05b02e6182a0a2c145056e356461b8d5b1aa601a40f181a91e7d0ade03585ef056e2f446288d89006a0b747848e0383ce36d2318cf3b00c10ade02b816700d6016c13a81a9056e3a4c0e981150c5a18ac31886dd0dde1ab42ec85eb0bce380c047806b1e0a3e6461e8c69025a0eac6338f0b882a3172782c0571ef6018476dc0351889380e7828b508bdf01ac6e98bc51eba312a0a2c1451ab604d46e98bd1025e330c0b9805b022e17bc301c1a51b6917be02b816700d600dc05d85ef0256382c20a8e051c1a17a61d5808f1d9e17a42f586ed0dde17542de8065064a00522f7c16700d602ec3014145825e01b40a28c891ab22e5c61b803703523c8a0a2c12f02e6016c0b38275028a17bc305c135022117be0d48e92828b01b46258cb903c602ec7b6412f82e6016c0978eda814f019c0538d5d1bae37f4035816704ea06a40e986310d5a182c0a28cc90262051466480c700b63c2a0a2c06b01760512053c067014e356c6e98bd100d6059c02b8f6f1b120b747cd8cc3026217ba31ac48d006117be063805b022a17bc0968e0b1c0600e46da45ef9c1a0b740c486110c261b7436385d90bde01847db803b0c693e6e0948f3b1e553dbe09a817300b6044400d8fa89c0710547028e0d0756023c2f486ed0baa01941aa83510c6b38241c88e028c073cac2ea86ed0c06051a310c1ed0c0b192436a8634814f019c7cd80a70c0a0adc5cb8d530c4204c464442b7835201b413a82b703a618ac377860f0262059c08d8c971e270b740c44605978a35646c1816704ea0b7430281311971029e02d8fcb014e2e5c6a986211912031c785c111018e18a602480e50da608dc0f94621835201b40948f2b0baa1bb43148fc8814f0adc31080a6933700ec1ae80648c43031c02480e6856f06a405d899a814f01b40d4827503a618ac37786630c7617ac31686dd0c42059c02b805b192e0b740478f131e160adc1cd849f0a1e139c2c68cef0a1a025c0538f6f02213f2e036805b178a35646c1816704ea0b743028cb9018e04546fa8fcb1f9b1bbc31586089f97014c2f5860f011e0eac6f48189082a04b46f94605825218140c14f9b80ce04d40b9805b0222006c7cd4fc9839e3ec60f08d569f5302bc0388089032e0a7c0f94f9b815e01c40448199032e16d414f858b0a5e13827b7c01b04ea01b403881d30c561bbc044863b1f513d9e15081f29e7f073c31586ef0c7634ba782c1e31b753a4e05b899a9b7701b413a81d30c621ab42f3899b000601ea697c2dd040926e60f181cf0c561bbc31d820505b6065a4cdc06d02ce09d44dc460580da184c30786c70dde18bc3028f9a8cdb3c14315458f8b6a3a4a033c66d0b1e376c70a8d611bfe2f9c6978165035201ac02b8dbb1b1e048c3038f27039e127c316862b0dba1bbc2ec85eb0c760184033808f040e00ec194899a9def3edc1d085e90dda183434a818904060f0a6ddc165035201ac02b80af1b76046c093811f1c86334477b81df1c8a073c31586ef0bd618ec7db82051c820b6c234819a9b7706a40358607039e18b436e85d91ef636ea303c1e11b75163e336858f1ba62f146ac8d1f00da09d40b380bf0c0e0512304c06d03a6069c6d8460780a609d403686070c121b7436385d90c5e074c0e8800503be3d9c79f8d829ecf014c7608fb1197117ee05f816704ea01b40a4805300da181c30486dd0d8e17ec3178f6703a2048c08f81df1b063b0465c458f8cda015c2c7823f19f634ac5c38d2500d6059c13a81a903a618b431886dd0d5a176430c860b1edd3f1e28d8fc588d20f627b7c06b029202dc00180bb00c231ec08d804901ca089c68a81e10375163e02b858f172e356c67d806d035205ac7bc8ecd1db2354c310811f0dba32243168ec103be073a2c7c05700d63dbc0b38d2517a23de46c48ed90236049c08f858f03363f142d3859f0a6a13827aec27503c6074431886ad0bce3e5a336c66d1eb90cb6178832d07fe127c1cd8f839c3e0d2602e83489edf09d40d481d30c5a1b743108ecc9ebb376c70a8d611bfe2f9c62b806b035200d4791c1e31ebd266e1df8e331c7239fc720466d9eba266c6ac8d5d186e356c02b806903c619b24cdcf5d00d6059c7e3816700d6266c6fe8d2b04ea) (ReplayFast.packedGroup 6 0x30c40b2812718ce11a46328c69074217c47da8ed11ee61aac0e181d3047603ec1398d7788c616341684d0b835205d44dc8c459dd63112331c5e90c0e347c331811b0352015c0368135027e342c0f18c231862319c05d80371e5605942ea86890bee3ba42dc839b02023c7c17883ff080a127c1a48c5c9a1706a479381cf093e18b479c8dbe937301b44dc46639e1e019a2f4c6071a3e06a403680670cc63d742f48c971b4e02c46d185eb1a1605946bb81a900ae01b40e78f211e223ca26d3c66300ce01b468f81a90c0e3d742f48c97023617ac68581271b4a01240d48da70476334430f8f211d3135de0f08d769b4f01240d4806d0112077c2ec81f305b60a842c182708bd3046c02b80bb006e047c0958d0b1b4a093c0bd8117082a366c6d381690bd13d7633186071dd635da79fc1491ec2074a788c3a11b4d198e3038d1f00ce3c443314f3b8d2a3e8a654c3bb05fa0d0a331cca90cc50f7e1ef80e29d3339040e74dbf9e563df479d8ceb06be0d5c6748e7f19bd32a677580af0352015c036813b026a3a646548d1503be02ec795803702ca02242ea85b90d12007c02585f71dd20e6c6df81011e3e0bcc1ff849f0692370a79dcf2b00c200ec66b4eeb83c23baa787c1751e1d3cb62a3854304e13c8e0d4805700da3a640f08ca901763cac01b85d50bae3ba47a085b90bea070c78f81d30902038c2ad827707bf3d441ef85c50c853a660d48eeb039e32a43168f391e55181e3038b5103c63a645dc46079752181c0338f11815e05d47884f0d85a20b3c2b28efd8402166a303cd1f0c0e3bf45d44f0982f63c1606381109dfb06a402b806d16a2078c79381cf093e18b47b98f011e7a179c0e1823b1dfa04bc5c38165017e04042f883ff06620e6c5fc834905e20bf400a804117e13bf65a88b6d007a01ea303cd1f00ce181c5d481a900da05d40578ec103be176416d8ef58276065a303c60717513bce79681ce862306a40f08f270622073a303cd1f00ce2db43038ea383c22ee2303c2e9017606a40e7862d1e02181c09a813f170e300c0b28db18202100c6024311835218b479e81c30ab618647b9805700da0c426c7ccd10bfa315a188c043002a06ec0de848104520c4424983df1da5360e13982db059d347e6c78d8300ce2f146d88c4b03c600d403d85e51e723a8c0308cb9024617ac68f4e33800a37c679c80609bc300dc3184db19d4632e42f58d1f1bc207846d84de18246014c0ae806d1c66001401d81cf1bc218b47908f390c763ca47be8207077e37c2719c15d024602fc7194eeb834e00e4767c1cf1f2a0182751c15d025202ec01b8e339c6601826c7cd8f18963a8c6d84ecd9dae0182751c1e31d3300fc0d38e93839e3dcc2f3807a860719d4170430186060c042a04e4183be022270ac1690d1137c61c88df09b1f2f1403381751b1e32e46fac13b1c81363e05d80370cc6046c09a813f00c2347c6f985d502ca17dc08084031be9198e1748607815e05d40cb43238b4e07462b2859a80cf019c0e883231aba37f470a81a904ea08ec3314603807e079c6c7432380ce0744303832318a2180c5e84e8d9cee3caa301c6031b6a00d430f85e31e61180e11d86029d17175c744c5e300f939c620a8dff86e20d1a333c3ff068d0c8e0e8806704760c8c33346298246315a191c1d100ce181c6ad8dff17a201ac0b383231b120b746b08cc3047601246ff80571c1a18a4301c603038518a67688ee90be218e41d08d2f1c12077c78e43238c5204d431481731bfe059c035823b1c82330c05d8603064539167958e338baa3f0c0a34ddb9d020f62191c1731c82330c01b80570386187c76885dd0be20e6c6ed812b00ca16f4705834b05e20c8c7198e049c8301247d44ddb80c200cc7d446299bfe059c035823b1a4a02fc76c811b023e330c0248fa91c1a02a4314802d043e09542b5856d069238141d58f8c8c0f0744033823b0352376c668861f1e42181c0e74e33882a0d026edc23b0352334430f8f2103a6073c13a8fb08ccf38546ae8dfd04ea06a4331c1d30c5a182679e81c28bf73c5419a41d19ab2376c6e98dd704ea17ec62581e303a23dcc2f386c1178917ee6ac8ddb02ce374c13a8dd700ce08ec5e285fb1b060b7415a8fcd0cc517ee6ac85fb1a3e04d46ac85fb1a3e05cc0b38275015e065c30482db0c5e199c15a4dbb82d23bd26c7c0691e1101fe034807e8deb015c76746f180ae3bf2377c05d1d1516ee02c85ba8ddb057c779441f883e1082372c3051d191b761d083c48db70ebc77f46d7874e3c3236ac15f1f7d1b2e0af8f8e8d93057c7bc46c7873e3e4a360c0691f2d0196029806480c3014c030406380a6018a0e1c0570385073e03681ce828f01ac0a3414980d6052219bc059066d0cd602c833480f701a403d433380b20cca19dc05906750ce602c83388393015c0e441c780ae071a081c0550205040602a810081ff015407f437d80de0df203ec06900f90206034808083a701b40e9437f80de0dfa0e8c06d03a11ade37286c08d471b9435146538dca194a358c6e50d6d18ce37886328b7f1b742df46198dba1862344c6ed1f1516e637685b88cef1bb434446758cee19d2330c6770cc1193633b864c8c6f19dc31b469f8d621a7a343c6b10d0d1b0e36a86c28d0b1b5434246b98daa1ae22e2c6f50b891afe37a86be8cd7))) (q (q (ReplayFast.packedGroup 6 0x2f440d48b5103c6073c7b985e70101199e0f18e92831f198c188818f1ab630dc0d481e3039e3dcc2f386c1172d063e33180570622019c035818f18a236240ba8bd1006a30f408d8d1f1a4a093c2f58117198604ac70584151c1a38140b483ab0d1217843334d1f82360ba40ba81271c163ccc1ca4c3d97a200d403085d70bc6199e701807a8cc7356468f8dd28623019c1888dd71aba37f45ed86671b1626e43318c3d1c4d35b61d983409aaf08ac322866f05bd30f64dc815d187a01842ea8fc31a6e34ac2f58cc91aa702ec0a34d3780d60cb605f832c987b00ec69b432d8352015c03085d50bee3ba434485b902020cb478f49b98252048c66485eb1a55198e0ae89b91a5617ac664803702ba01ac33149b9817e01ac4dc80391b6d26e60d4805700c217542fb8ee90d1216e40808f1f07360e7c17883ff1aad199e6ae8dfd0cce30f46958cc9023e00dc0358165137202fc17481750352015c6a980630baa17dc7748dbf0b72040478f80ab05e20ffc1978d57893e3e0a6a9c2e902ea354a68acc651a29354e0578197027e0e44714835d1c3534de1c88e1a9a2b02bc6ed4c658a3e162a4dcce270cc7015c03085d513721a22188c0670622374c6ad8bd100d6198c66185eb1a4a059405f8c3d1b1236d40918057034a3dec01c86ed0baa175c2de839b0bee3ba41788101038a0ffc197849f0692381261ec1751be9198e6ad80bb0cc636240ae81291c89198e3318e090162356c035805700e205d43338d2502ca047c79585d50d1230f470783af1c1930f61cd8201015a017470283ab1c19198e6ad806b00ae30f46c4815d02523cac2ea86630d1130f66ad806b00ae198c3338d2502ca047c746466785d202bc0ba8fac862331940588c3d00ce354c1888b971d9e322402485eb19f6048c0af8666862331940588d53187a019c1888d570bd634dc09681231a920de42c18d6d03c234526b6c1a9039e3c9c779862d093e143c30c84d30922345401c81bc9a6f17ac024815d0162199e72081a900ae01b40e78f270c5a3c8424f8f391e023ca40308f7d0736000c01d834b06520e4469b8e4f0cce1b2a6abc15d016206a403680711e46046c094812d024633ac63d805b049e05ec08b841519da337c1d586f50946023c6774d539aae363a632cc65015e30f40338d531ada2e5c77e8095012e06a415281291e5617542ed8ee91e8236fc30981c31e3e074c16d855b042209ec32e8653048e057c0c34d6d98ca02bc6a98095012e30f4033831102ba35b408d8eeb1b6204f46e48dcd0baa176c6df861305b606226e6cf7d06be372a6d8c11b1b9a05740d480571e1636c408d815d00ae01b477b8cec9b9b025404b8d611e560b6c6df85d49adb05740d480571ada17ac76d8d6d0bd63bac72e8dc902ba015c0368ef71b9937267758dc89adb057404a805700da3c2c7918129025a048c6758c7b049e045c20a83ff19be0e7c1aa85ec9aa7063c6a94c6598ca046c61e81a900ae019c6ab8f11172e35b47678c89009217ac67d815f1d453c466328d57023630f403383111e2201247914f1182363c442f58e411cbb05740d4805700da073c7938db10c5a3c8424f8d471e723c0479480bf1efa1b2c1cd832906960ffc1a38e5c9e23046c7914f0b8c1633a26abc11b031e355c5cb4c6580ce363c6328b971d9e3bf664485eb19f6048c6ab4ecf8252355e7758d5698cb363c61e80670622319400d80491e8e3c8c094812318f531960ae81a900ae31942f58ecf1db7048c6a38d1500da078401c81cf1de618b47908f391e520efc0324ecf8352015c775815d1b923a8e7208db09d33160c2284db180da073c779862d1e423ce479483bf1ef931960ae805700da3c8c094812d024633a46758c7b049e05ec08b8c6507fe105434485f319be1754341835500ca001c1994d8f80ce063c7878d52987b347c6ac49b9874238aa331c3a11c191766100850c8623063c68f8311016230040ae86628623019c68f818f062205742ec811b027a300c2f58b87017e012472081a9039e18b47808db08bb3019c68f818f062217ac5c3804902ba06a402b806d0bb204946018d8f0cc630042f58b87017e2ee41cd81a900ae01b40f08f27039e127c3168c0507562fe473f836d17e20d0c02382f10b7d198e0d4805700da30f42f88f730cc517660338d1f031e0c4402b81a902ba26e474c8c3d18020e6c024817f00da02240ef85d91de607cc16d850f0b0e08dc13884d10b063ef274cc04900da363e2f88f731d31319667483a119d930f61d08c04937308ec1278d8f170d198e75181ce8c0f3bf4167431196da02ec1888bb88bd30bf41a4418f9a3e06a430385e9031e31a461e418f8bd2181c68f806702ea198c04b80b318ca046c0c78dbf0baa04ec4dc4c6598ca3b3a634c1e3039e3dcc2f386c098cb3c2c0ba82e90bd636fc2f08edb02ea06a402b806d18ca30c40b28f1104e60b3c11d8cd11da231a42f84f1180da074c7908f2918d30e846344f0b82ea0ba46df85d51e22308c6328037023e04ac0328c3118ce0d541278f0b022d3c462f08edb83c61b02767ceeb02ea0ba46df85d51db601826dfc1a91dd23d046d3c1c303a608ec13982ce93733cac03080351845198e2f486071a3e019c331813b1371342e0f180351d9d26e60ba81a91372342c0ba81a900ae01b417485eb033e) (ReplayFast.packedGroup 6 0x49c0908b608f271c8c3ec84310f8d130621b87c6897b029404984bd09820f62136c05d00b6302c5c6840517fd097602d8b8d04da097438f8793024a2fb41748baea09b008400b80e6a09707242fe8102a093028404981989937047c0918c9a97db016c5c6823f17d9411e1578eb5208b0b7c821c6750dfd4106322822ca07f048c0948c7ca047408c38a503d8d423d5281dc21b04a940e6393871d06561c7a807c0a50126403a81bc5db0cfe0d54199800700c516ee2dd81c49d6705940b38eb2a06b06940e2503387760d0a664c5a519912f4e2b3859c8d230dfc27686ad0d212e66036806b17a60a245cc503182ca02fc081502f80aa05b42f8502d82d6040a1c0c3811b1d40ae7078578a05306541ea8474a04f226c070880ea04b16c41e98476a047038439b50218dc21ad4249501f852e162a27ec4fd203b158c2cd501b8ada15027fbc567057e3fda80cc3e708aa3c8c212501782ea3e8a80ac387072d404e15782e0865b01dc03a832c8d631ac43684f0b9e161af2692cd2500c94046152859ca01f146c1ec500d9cea1652801c07700ea020403880290032400a805cff90ea540262718594a00f1b843228f54a00b10e40708ebca0070e5c1ca83cf063d400624a8fff8d7219227fec2b105a53fee03b807107a60e527fcc07700e61162754c55d1d511a8632686a09fe30a840fc41f780e201d40fb4feb848e3fc42ba409b8136009c08c8feb0ea53fce2a88ff29fef16a42cf4ff59fe2091a7f9c2470aee3fc62e886ea853b151c14e4fef87b20e527f5c07700e63faa7f6c55104220a9c7594feb87ce116a7f4c1af036215027f3c06d0be13f9602b81a50b7131a617e8c689fc70ea417b84a306753f8605f867c9fbf01bc1d386889fbb05bc78c4fdb834a06ea7ecc179051205427ebc5530b293f560ba80ac9fa70eec1a34fd1817e059402a8f291e323cdc2de8f3d065e0722379c6f30dbd3f3e24c8e7b0ae93ec602d8fb09f9b3e8c056807305253f2e28a8fc98b9a1b9a7dfce0f1cdd374e6e983329f7b309c0938c0e9f77047c0958d2c9f630174211424b816602bc6124243848614941254f8b84760ba429c8fb11f16088c15b8fba9f1705d41678f8b012e067a7ddc5390a7e0ba410a819b05d209c421f84209f6f059405f81489e0f144401f8f069f6314e429f813f026a10827d6c03500f93ea676681009f4701d40fe80ac9f370e2c6114f99817202fc6084f978b7a175a7cac66f05c13e4e0308f8f8bae178c360467d80aa19f27c6c0b902ca05247ba81009f170b3c16882011f07169c2cd4f79853e02140fb466d840a19b40e64f71834e07840e74f0783ce01ec78382069edf14441044f6d82ee033c08c4f23876e3c8a7afc179051207f416746478c8e19c2762c2b11d893d7623d84949e871afc3594f3f8b5e162a077c3e708ad03a6077801b01d13c9e0fe82d68b57150c2d5858a9e470c141a14f118a4e125a785c64d04553bf618984929def0e1c6c74ef3842a0a4a775c30d1d413b76155827c9db715b42124ecf8b62162a751c20d055e091a14ec29d0b153a4e1e78ea09d1b0e1c22d4e8b8cba191c7aa4e5d83b23a5a727c48509b539161c3845485ab07f416a4e2b8a8a162a713c29b0b15386e28080ac9c1f3d6417041eb840607aa706c1d909b938260ec828c9c07083c13f4dfd8dc615da6fac0570d023c5c7688ddb9e32002c0e24d6585fa0da41a04cf999f205946ed4cf99bea33e40b68d649beb05ac0b3816f19fd376e0b481671a65375e19a8faf00c919a624384da856b0b742f886690569374e7d780629b9b3724711835d1c3137261a883571c3936de0bb80cf02a136d622384708c630b740b086309b63097c08c4da782d608fc07f4d0b8352342a6c7c3e708a9362e0b8815081af05440aa80d708a936260f081a71de51bf637e81c49aef11ac2c54d59882a0db408a8d591ad9357601c80648c6b123c31a4d5b896a12dc2a04d59849a0944183c309060e150269bc683066534ae03682751e85349676a81c49a3f0ecc1a14cfb88060402664c4ff0b35330e0d28f7b19133b540e14c6986d60d0a62ac4151ad9314602d817b015931162b28c3d8b4e167a61bc5f71db926e627b84de8ccf06a403680571e3217c479e8f731b4d198e02d8fba8c5b11ec24b460b806a018227cc58308a50aee15d80ac87bf1434196c48709c10c4627c80ac811f05ec02d808e8603061403e85e30c1d063e180831e81031214270406780ce0c440408dd71aba37f462a806b07be362c0ae8bdb137200d40c78cc90bd60cb4695418f9372063a1efcdfd1aba01ac62a82e917b600d41ef8cc90bd604ec6958165017e34dc0938e2902ea06a402b819b032e11a404b80991c4e38ac6df83a10baa3c6437a80650b7e127c1a5832505e20d0c70f43df85d205d40d4806b00ae02ec0c7811b0256047c7148d2b049e045c1ff84151c56387c0b483ab1e7e3ed413986ab1aed09de2c68462831f02ec01a81a900d6015c03085d50bae3ba47a085b90bea334478f81cf03a6156c24081e504ee0f7a040c31100ce198c0c780811ab630dc0d481e3039e18b479c860b191217ac67d8b97006a048c030460b807a199a040c0810c16314461881290246330c2f58d24986300d4745806097a3083c13c460b835231a43058c230bd630c40918c448103)) (q (ReplayFast.packedGroup 6 0x346461a8039065130261d5805102da102438487ba8fc70d446438d8c8f771a2433e85d50006018225ec34b0f261f64217826f0fd90be612e8fb10f760be425e84010fb112f602e805b1b590be61a58fb100ba016c5fe8b8b075605b42048709178e016c5c5805d17fa01448078c0d20a61f7425e82f90fc11eee6f7825d00ba016c7128c0917be2ff45c583ab02da10247d88a8d0e122f1c02d8b8b00ba2ff4028858b19e23a042bf85a70f762eb43f087e305ba0be432b4c0984ba37bc7128c090b6211cc09d8cc118c930267128fb100ba016c6048a8717b22e14201858b0146028402e857f0b6a169c23687e10f762e9c21d82dd19e61c7a604c34b1c4a3ec420087df1c5a30242c5857f1c5f10d43f04e2d877a09b41c881fb0eea162c2bf85b50b4e1f843dd87e31cda3f247a74e258b0e33142394def84ba3ec41a5805d00b601445b28b6b14ea2d645b883ab02da10241a78b691b8a1eec3ec83d30fbe0e441018b3f00fe00fc5af4dc59f620294049805b19e20f643c98c6505d60502678c5b50b160bac239467f80ba19fc6788ce306be3382678c35706aa33c233fc05d0cfe2daa6d6cb8508061f626d5cb2b06ba2c72685cb2906b62c7267acfb100b62e2c20487d89973008400b82a101c91ba60d486f484bb1d5c65c825d1a161ba467a4da9836e08c47ff84988dd3331c3744cf586960d441ab8da119ea162a6d0c26d1641342e3ab86e91972342c12e47c18ffe080c3e04d5183ce3e4a685ccf500ba2cb42398cc50b1533d602e8cf51c4a0d5c7164cf580b6014467a835506a20d5c6fd8e5b1cd235342368dd11b5a0e4401c815f065231aa67ac05d1bde342c67a805d1b8e049c6a88d9582d63e7a6a8c5ad0b4e16d405180a100ba38fc16b8d5119de097c3954d5184be1cb2685ccf50b4e16d405180a100ba398c0938cc3047608fc16b8e3e99eb017402d8d4284bb32e43ab825d0dd133ce5f2825f05ad33be3798f4e998b04ec0108017198933b614d815099cb0d3c5ec4329834a079c1944cdd8126005c044432980fe01ec19485e519b73cf40e24c0980ba2a34543834f1509008e051802303be07746048b4703c22d2266bc5511e5e3aaa663c23717c130260f181e717612f86010801701d909b601280170a8a0c7a12ec05d18162ffc7d8826d06a60d3c6048bf704ba161c2da85b10f761f7c5f08391040607ec3ba425d981609b47d88bc90142024c239813b0e3e10ec3f0825d032d331611b80e49983008400b854701d532e665886e8996b364c1aa8d94996739642348d989963008400b813d01cd32be01080170236039a652cdab06aa368264ec56d2075326e37086451d55325e02e8ded20ae37aa5b9cdc706be3712374c05d19ca2dcc1ab835106aa0d2c3748cf30d220672374cb7306a20d5c1aa86e8990312ec18f46e980b633d46798c8119b611a464d838b19da0e9417b837f0d1a3ce47bd8cae8d0f3b5c36542fb80d201bc59f838f16d906b60d681ab0b890be62518f191e2e0cec00882fb05f23cdc120823d0ae6171436f467f96e20d4c5b744a580b62d640af8b6100ba2dac028900f16ea0eb425184a506760034008867c894b19fc78b8e8f1e32002408044a18696114a061c57906ca1a1c37440c180a23ca42f886f50b7a3b4425284a10182030c0e185c50f8e1b7c2b9872a990f016c70e8e2f1a5a36e41c583ad1c5201bc3764c8580b6352c05080930236048c0cc8da8990716cc80f4c7b8c8a08c255ac38d18411b06050809320c51a4601280170a8a0c7c55a419d814a024c1ec851f0a1e403c63d8cdd198e0eb40ce869119ae0e3480f8c1f00d2068464b81e719491a4665a84a3075a029404983d90a1e1a420ceccb519ba128c1d6850f033a1a4466b419d996a331c28780a300460e346328c1f00d206740ee8cc103c63c7c7ad86c098f7143c1c5839118ca320c6428c8719d631ec09f9048990f320c051802300de0e940ce81dd18f6412408d813f199a309c6858cc4833b028404980510042077c14f8151033a325c6488c1b190e00d478d4c9780b6014476482070c76178c3608c1302be303a642c0a10126016c028802118e232e460b83a5006a32140ef829f00fe05440ce816502be3542642c0a30046077426f4c838142024c02d8051052e067463d8c8f196631c465c8c1702be01bc1d2803500fe3c6c0f18c85050e32c263dc05b00a231ec6418c9d19de30ac091815f00de0e9483b4c7b80b601441d69075192e31ec611812302be01a483bc0351ddd41d625183ad0d230bdc34850738982112a838c13b209141be02e805b1a12047c64a506d8a96164a835c38709b541a61ff844aa0cf069437a50658696112a831c13f033d418617b837ea0bf05947f0505d88f6124a803d0070af1416e11f8efaa0b306dc24c44c18b0613026ebc013000a375a827c05d209e0d541ad8cd4a09f01745b5834d16d11f1e07b80f31dc11306260904f0f8e017460583551cc51f1e26887c69cef39dc7bd44c184de13442604d57841a355a82bc05d06a60d7c5e1504f84de413a82acf0b1eb9414e02e8c0d09462ff2828cf81040d413e2c1826b014a0284049805d00b6067c26884c3099a0f642608c071a9639846e78da902461f1c380872706521bb2260c4c10e4535ee68c8bbb024635ea5f6c05b17da2df40958c7097db) (ReplayFast.packedGroup 6 0xd2c02e805b033a171c1ad87df196e34746f58af7027a13e423484671b02048c2c5813d00ba32e466e87171b5e31240f38dd48fbf171c01d819d047a09743ff8ab508d230c40b18cb100ba016c3ef8c78986301746588c94956b067411e834b156a01747438c95181b04f427c4ab58ffe0d2c2e3803b033a08f412e816300ba016c0288cb118f2048c8078ce7075e01842ea8fdf0d12337c0348ab48fff171c1ad819d018208f412e834b00ba016c6708d3f1a1604f40b6858308a6016c02e8d3f014602843968d9d08ea048c36485b50b4e3e7c11d82d71c751f7e09185ef8bde018238dc5d500c11a466898f31185d171e0ce80c1047a017466a8b1d0b8e1a4438d8d930e5b33146bb471b80ba160c7288cd5027a016c69a842702fe048c39584750b6a169c2d8871b0e5a1ca470c87238a220b7432b469180ba04f402d8d35209232d409187228b8f0174060819d047a335409e834b09f203040ce805d00b634d411e84691b26048c1de8cd5027a109c1b085830d0a1cac3738578833b067408d835506a203042e38691033a0d44060823d00b611a43ef8c770246324a3efccaf03391a460ce811b047a0f861a584f8833b09741a5823d01820d441aa87ff084e0f8409e819d088230221f0c34b047a03041a8835507c213e41e985c7a09a33620cec691033a33621f0c25d069608f4060835106aa1ffc20483ab014a024c1f083d919b203041a8834b04ba08f43ff84090e3e0be43ef85c687c31c7c0b68427087e1cac2bc86e10d3a0ff41f0810116eb117c35786008fbf330421385830fbe15fc39547ff80b632c463b47df827a109c010801701d6114411a82f90ad20ff41ed85408b8f160c1a5849d09a51706251870d0de9030611e8cb101810bee02d816302da2de20dfc16d0651030612e81bf047a171c2e08b7508120eac18684270b0603045b782fb06ca0f4c34286e70af21ffc1208b5e818308f42c1825d037e171c2e08b75081205b41d584270fbe30341c8838f018232ea606c051184a0e2c2348c23182601bc61847df87562dd40b6840900a201a43ef8469181a32447788ca2981b00d40348051181a30c609187ba981b0144647832919192dd602d8c7d072211a46078c6d02c631cc02d8b59006a31c4028832918dd17062e381bf069609b4186823d084e097402d85c108122d640ce8c7c8b83171c12e81bf07560d2c136830d047a109c02d85c10b06067463e8cbb02da2dd4612838f018333a417b806f00a21eec78c811b00be3c5c060833b001e070479b4b75869609b4213830d033a1f7e6658035197601441948caa8b830eac02d8b6f16b20bec1c5816d16da2d84028900f16ea17047f145c784ba06fc1d5805b06aa2d6420482fb16be016c5ac816d00a209042e383c284832d840d2805b16b205b402885f30d5e118c37a858d0a1e0294051849f09ca14345ba41bf847a097402e82410cfe338402e8b6b0b06016c63c816d074232dc1a580510fbe3c642f98f390c323cf434d81bf0786143c269849f038a069465341bf8922329c01c81a51ef606fc37681c30236089c64a823b047e09c41748cce8fc706940e147df80ba01a40378c21071e337a33fccb10479173e27284a68aff173c2bc42f980ba016c29d853508490a0627282af1fad090611e8241196201742348c9500ba2dac02d8c79072230840918c3084830d2c02e823d04ba016c1c58cb118f2337c0b683a700ba32c41c88c210b0601745b5806900b631e402884530896046c1ff87ba847b09747d8805b047a19fc12082f907560a045c58bc708121c248178bbb1da206940e1823b047e2fac67a84bd08dd0a0617c8fb108020a0217cc05d1f62016c5fe8b8508060a063ec846f08e215fc09d87e108761c7a120cfb100ba016c120828106be34fc09384030e3e04ec23887d88503017402d8e611a820e845b9828120e2367c38586ec85030284049846f08e216d477a42419f62016c1d5835706aa37dc6a5816d081230246e787090236017c0d28c850dea11bc192857f018108f612e834b00b6014417c8281047a0d441ab8da104821f7c63f8d2d1a7638947408d191a1e00e41c88163065230d23efc25d047a0d2c17c828106a20d5c1208da11f62028404987df1812046c0918cf1032e32623efc40902da0d2c1ab83511b423ec405280511c4a31943ef8e2d1b92302402f81231b2e370468a832918b509066d08fb100b632f46908de51c4a1024120423d84ba0be41408fb10696017402d823d1bda32dc68e8af706ba100c71282411bbd08f612e82f90502017402d8051047a2b1c6a08c7906ba389469a8e811a2634241c58039025a058c69e80611fbe1752120c58b0a3e38b43ef423d84ba0be4140805d047a049c0918ce31656367c7128e80847b0be412e816d05023ec476c8f9f0476090411e87e308061c7c13782650fc23aec3c247e380ba338c5958e3d1c4a162c25ec0a3014216d42d382d685033ec41a580a501460284049805d00b60f6425e900f0fc6338c5958d411bda3994632816d075e33146cf81230d923e7c11d8e3d05ca0b3c14082831c0e35ac0368dba8fc70d2c8078fb1097a029404983d90042005c1a88da118ca067466282370fc6321c606811b01c9321e1d58fb100b634846c384090e121bb46d94c0d86a23ec402d80511812343c69d81630722)))) (q (q (ReplayFast.packedGroup 6 0xe9417b81a10bf21a2c1bf44bd80f6008c071813f023612f43ba872c8ef3057c05c8f2b0baa3ce42fb8ee90d960cac1938dda8eeb160c1a58037017201842ea85f720d21b2a396c35106aa00dc05c805d196a36143ba8c3f0e5a35e23bacd791b0a00dc02881a5071e368c03782f71f2e3caa396c1a500d23dec2ea8ee91fca0c9619281c48c071e14195878a897b046c09f80b9006e01842ea85f703420d546fc81a106aa369c02e8475194a3924364823b0979038e01180b900f6038c1ab8355023e180c6fb8f2b0baa17dc0d08e688e3f09cc0a846038c063ec401180e3023e01ec1a883571812396a301c02300f6038c08f80b907160e44301816d0d830eac204869196ea0682301c07b004600dc1ab8dfb18d6399c03482f71e5617547f28dd081c7008c301812100f610140718fb104de38ba071c05d00b6038a301c60300f5186e2d2858a8c073ec460584090e99147e01e806902be3be2187c61b037906860b68409020101ee03d802300ba016c0d0830f0a3e3eec711835f1c4201741c88c53006e17bc2eb80608bdf00dc744451f861e0d2c0d0802300f600dc02e8093004a005c28f811f0bde0e4464b8f2b0bae185c5b981a5063e124472081bc8bdf147c08f803700ba17bc64b8f2b0bae178c03e8c5f06be31822f7c38b023e00dc03085d50bae178c03e805d00a2318c62e816d1fbd147e01b805d00b635041af812b1a7e01842eb85e307221a42187c34b034209b4011807b061e017402d813f0b06147c08f8d291a26180c2f78c2e8c07016c02e811f1a3a04fc01b81e7034a180c79882db0bca186479e8fdb0386089c11d82708bdf02840498017032e06642c780888a3f0c3c09f871483430c3c03d8023069601740d085ef1d0e01ec02e8023061e06842f78d0b07f311ac2c582eb07f10b8e10182e28343147c02e86c10e0a33c40d0451f80ba1b041a580a501260f640d0851f05d6162a382c13f08d24122360c34b1f0e36aa0d0c05d0146028402d86c11b561c146a08ded023e02e479585d50bee3f0c6d38e3d03423a043ba8e631ad605a462b823b059e09cc0a4470580ba016c095835d1a6a377c05c8f2b0baa17dc0d0805d00b634d46ef8da71c623a043ba8e551ace05a467d46c188d21b022f7c5ef06be0d7472845ef9ca60d6c73043f98142024c09f8196861f008c1fc807b00ba016c68480b901b241bc6c08f2b0baa175c30b85e3006e17bc6ce87051b260c3c03e8c3b1aea3f94037838d1b351c1602e839100fa30ea2f7c05d1b020d2c0498025002e0ef41ad8cb5063e35d424881a500fa06f47208c3a889b04a401b85ee847b08f422645f58142024c010801719da02221fcc3f902be016c02e81631a850fe603d8023025200dc1fc8df10c210fe603d802302520612060c53108a901ee02e802300b62e1405c80c100f62e9c08e815f02023c04308805d00b62e140af811d0309097601e807c80f7017403d8bfd00b62e1405c813f00ba2f0c02d8b850142024c010819703322ffc174846902da2f945fd823f07423e7479b8b950e0a1c2464e815080f7017402d8b85084e04841fc843517de01ec02e805b170a048421380d90282038e211871e80f70174543807b0b160bb40d085ad1f621f8203dc05d00b62e1405c8bc301420084175872d020217e4790807b172a05441398287179e06a40e9407b80ba016c5c280b9020217e42fa85e300d601ec5a7838f07222fe45fd839d1fc101ee05c803d1f1a01ec071827303be089c15140c180ba016c5c280c104b91dd60508021085d1cb602e805b170a0284010816b02ca2f945ca842f85060542060c05d0182008c02d8b85150e10bc08d811d174e1c5e235867f8b16028404984c185d6065a217c42f07fe12961a58e98885f04fc217802300ba030409f8ba700b62e140af80b9178601440c286111e021b546d3823b097a2f92217c0c108ea0174060842f174e1294260842917f91306011805d00b62e1408e83bd084e160c1b186850dce15e4395825f00ba160c233805b170a2f0c54387a3047e2f945ec858b0146028417282cf0f820a6c3bf44a587a60302217c05d00b62e14234825d97fe100c5fe423d84de112a060c0c104de017402d8b85047a2ff41ff9064847b100c0cec42f09821fb2060c34b07fe01743c9844d17f9008e1a5805d04ba08f40ce8023018212946068b6a894b0d2c02d85831d0e30345ac8b5d0812129408d8452818303040ce867f0ef1171e02e8ba517560d345d3424197ae0d345ee4023833a030411e825d00ba171c120877500462e9c3968b6a80471dd40118b690e5a2e92011cb5b08d22e8402d8b5b08d22de42048b5d027a0bec23383ab0eea162c3ff80230e2d2d6e1a687750ef21cb45d54241833a08f402e824119622daa55ac4670b151ffe65c8cdc8fbf016c5c1834d1711090612e80c1033a08f43ba85c70482162c2338cb10ef3413c5b747758042005c2a38f8514e9090602d824119622d62120c40902fe161c23a83ab02c61dd41c68779198e058c0288b5f16ca2db403782411d911de604980171c811dd63ba8cc716c91dd6011871719622da238bc0a100a20084179871705360a845f0815116be2cfc5ad81a5008e01a47e887c71fc11c5e3ba82f9093a0c4c3bc402380460a645f08b5f03ce2cfa2e3c19d047a32c45b0419d847a) (q (ReplayFast.packedGroup 6 0x2dec0d28043004a005c66e8b4103ce0c7c798849105f3179430c81bc847b0e7c02d8b7d084e11ac2d885b50b4e2de45c682fb047a127c37a87110e0e1c3c3918712847b016c5be80a5014614342e08b8e837f0d2c02d8025002e110418f849116f6016c5be81a5008606fc774832501b906fe02d8b7d034a010c04980170bc2185403e81bd1c822d0206ec0511dd2071424f832b0e1216e413280dd0c05038e1a5807b008a030c02d802301b200dc1aa80e31a1a40fc68b8f7b0baa175c33b85e300fa30cc1c78d4703070e9483040e384da0fe2061c05b0fbe0d441aa8d38808b01ec07180c3008a0d441aa8183037e32cc0b6823c837f01ec022835106aa030c0df8de30046047c02887788307038c2c18183094106fe07187050306008c022811f0e0201ec1a880c300a206fc0af823d0ef2379a11ec023008a047c03d80b90d8106fe0288d9902da0eac20487ba808b030c0c180e3004602e403d834b037e04742c183e1094a08f4234846714f22e9417c82f3008a162c3ba83d3093a0c9a11ec0e30306129402e805b047a0c06298852d084908f601180e30306030c0df811d07c20fe42e341bf8306038c0df85830e5506fe0c180e3069615c422880c3004602e403d81bf069a0e7c1ff8bf702da1a420dfc0e3084e060c06185790dce1a141b283130e4a0be424e40c38306038c2138023061a06fc2c1823d023a1cac061823d004600dc0718583030604740af834b017211441ff8fa8847b0d2c012801719020d2c071826d0602160c0c180a1012608f4229430181c6160c0df830d0306109c03d802306960c0439590390e4e15342b986e70d0a0d94396838b1b1e1c82180c051023e2e7c5d58391168a2e8401e83008483174c2c941bf81c6160c0c18023037e04740af80b9069611441ff8240837f0d2c0c180e309f206fc03d834b0306038c01184bd08d609b433f44bd86aa12f40218b9c897b0d545a2838f17520bdc0378b9f0696160c1cf80b900a211445ce83ff034a17bc2de87c70c3e070a193cb9f00a2134c24f851f173906fe03d818301c606fc0114301973a069479883290bca03dc30441bf807a0d541a5826d00a20f8438b8b9f173a2ebc0df8ba0847b11ac260858a830701ec01180e3097a060c09f8b9f02be046c05c823d048330dc080423d88122f220c1c02300f6038c25e818304820c9c09f811b0172014411e8ba90bde01bc17b832b173a010c28f423d8306038c11e802300f612f4120832708820e7c08d80b90e161024180806f18090c060af83008e17057c384867c847b01ec01180e3097a060c1208327073e04fc08d80b9047a0ffc2f7815f0e1619f237ec5cb0af117be1cf80b9175201bc3ff867c847b038c1a5823c8b7f08fc16f451f834a1bf2193c327027e046c02885bf0ffe014401e80690172147a2dfc03d00d202e40af851f8a3e01f2193c11b01720c9c1c88b5100de0e943c24327827e2eac0af8c0100de046c180c0b900a21dfa120c1830696038c03d8025002e09043858441063e1c2419584bb0e1909060c1838f01c60e2c25e813f00f6008c1208bab17422d141cf87ff007a014403f81e7173909060c1838f071612f408d8023017201ec1208b53073e1e12120c15f0236008c01e8300830712f4071813f0236008c05c807b00a209043c581830b7e057c1c68327169a097428fc5e30bdd0c9e1c6804500a21e8c20483270a3e2d5a3d1c15f017204042fc85e300fa2d5c1d58b428f0b1fb45ab45bf81722ebc0b683ab0f81060e03d80e3097a09043c5813f0236008c05c80510f0a1e8c1d282f703062f045d28be302be416a0c1c0b900a201140c18b9f1746369c2fc85bd034a2e720c1c045017201440c18bd5177a369c2fc85bd034a2eca0c1c15f008a02e402885bf03062efa2dfc15f0172014478c8efb0b7e08fc0d28bb48f4701445d48bdb17ce057c0c1c2dd03051e1603d80e3097a09043c5813f0236008c05c80510f0a2ea45e28bf102be0bcc02285ef0b7a06945dc4785814602843d182e5072e1e140498017053602225a1c15f0cf91e8e03d80e3097a09043c5813f02361e8c01147ff82da2eba3d1c3a501721e8c55a8a8f0fdb05b43e0c4090cf91e8e1a580a501260f643e0815f0f451f0653c8c648f470d2c1d2867d07fe1024839478b8f461dd4037834b014a024c1c68a890f151e8e3ba8069069602940498a730f17319455a83d88eeb01ac034806d014200843ba8b4316920a1c0a8477580d601bc2fa838d172d17be2fc85ef1e51090603d84bd01c6008c120813f0b8e046c134815f0172014438381838eea060a120c4bd00f60904071813f0b8e0b7416d815f0236008c3c5834d17c606140af80b900a218443ba8f0100da01ac36a8bcd17261e4e11d8f5e8f1704fc2e382dd02be046c05c805117d21dfc16d80a301422e643c2c25f059d1dfe0c287758c22183478086890bdf0c9c08044bd81c604fc08d807b00460d4425e87750bde0e446bf80b91e5617542fb81a11b3117be3ba8023006e038c09f811b0bde30e46b98d511af917be3ba80e300f6008c09f811b01723cac2ea85f70342310c79585ef0bad1dd603d8023023601443bc84bd00f60d440118037023602e43ba8ecd03420e446f3477582be008c05c807b0eea379c61b81a08eeb057c01180b900f60e2c1808c4b189e) (ReplayFast.packedGroup 6 0x862639c0d30a8131c62b6870a98db138427d81dc8433085c10c803098c708746314c6b849a1502632c41708221502631c21f00611eee02b87ba987f276c15889a4908f211c61f4a3d94d610d451e49978f46265c2ca4c5f937a39ac4f74c5798ae34c262ec2ab04f12116153884498af047c5f54c53855e265e1558996989f194c37c4c4b85561e9a065c0cb019a15022f0c1a90bc1312615586c09887255c1588962945b1b5483642bb855e195a15cc2b90575211e2158439108d215e42b8437085a28b261fca09085a213a61dc2af05a5207621a8439103921762158439103d215e42b842910b925164a2842d105130e604b809505ad30de08f8cc298670f3c1bd4c31855e0b7a617c30d007930b62d3846e92a7254c0db898685eb0c4c17a4c0d879e11425d3c203174d30268218594973b0abc18187a28d4b0f541e580ac8a4b06dc5ce44898a4a1252141c5690a821224141440b8d4a102a379c54b0de5301680686cc98033ed4355845e89431af435a86750d9e0b7c250851497ff083479246378c6e1af25fcc2031cda2f9e5f382de97ef191c11643d1803a00ac07543c987920f425f8c04901d52f9e2e6867297c3158c2ce44a189c60a942504bdd87d215025edc2931e4e0a3a5ecc2030a292f3e0708230979b1b9c36184a88b873bb42e14bc98406172a51dca3b10d1215621a843910a92f162ab8594947710dc51d40898aae02222bfc57f07f92efe03880770122027c7f7471d80461c72525c221051928a6525842b086a28a2525ca3b0852292a5dec54b0aa215344e44bb987722d6a111c07300ea0a42110c221044600c25d7c5a9057a167a5d5c5450c352ea62a58ebc974f41142ca4ba59f963d3a5d1c4e50a252e861dd8340971f06dc2a58b9c96b7168c5ad45a1852e16842d48b8e973f080c0db8d56973b2dcc7a745258a4a3c2a5ccc53d05192e5e73d85728b97172c2ba4b9584360a525c9c2af1aad2e3e15e8466971b1afc36f4b89836e11ec5c3d00116a52e0e23d854d1cf92dee106855b0b892dce37086450456149c73e4b6f89c614825b6cfff0461120e241901896d71ad4322823104560fec7884b6987a611d25b0c3d308dd2d762b4833d08392d6e2af859a96b315342ba4b57836e2d4e106822a8e0f0a5c3834b51877a11ba5a7c3ef029e115a5a6c2c50ace167a181c3030dfd119e233859e968b15942a04b418ad212e2565c29f03f51ffe32e854b1bf91fb61538fbe8cff168c33f47e180461f423efc2af1f7d1f66016801f01d508be106822e87a30f4405647c78a8616b42c547c19ed215ca3d1c557055e16523c5c5510ae91e162d3901c8eff0f4c2d885208ef30ef428947759d5a2f42396c2ab1e9e3a945e8472b9eaa3ae47a747238ac612e2390c5930dab1b5437c471789ca195a2d0c2bd0b411c4e1e7846e8b27154c27285928e23038440b470f98f61b82386c03104461c2e1f585408e13038440345a18b521682383c5431e7d1bce37985768e0339d436046e38632127236dcc9b1cdd1b5e18e849c8dab1b8c7a746c189ca3f5a348c08503f51a3e011874a8b4313642d0467f8abe167a33bc2b11e9a3d8c2ca463189ca3ff2304c5290459180e2a5855112c117d62ab8ec48bdf04e46ac45e182ce34aa2e7c5530b9d174e02b8fdc8b8f0e8423145c1807e3cc22dec169029116ee01c8fda8b73169c239451f82de1b6a27ec0590dad13e61ce81be89830abc75a44bd80aa1b5215fc5a9057d12962d284fc8943168c753449988d61eba245c4a3064911ae035806d1c05119e29c828c83db06dc0f6444d8dc615d215fc2bf17a5110e2218422885f006c016831e87f3145c7e4857887c33b5c0314365825200dc3184327842a0a6414743259bae16ea17dc809086a205217ac4990d621452141c48b006109062a5824084db0bf46b6423d8b6614820dfc2f506fd067616c82d7052e0a4a0ccc4b12065038e246838509b5037601b8060818707640f9408989ca165437c86530d6e091429384a880f7012c04440458332163c0cb403d8a9a11ec8108574804b128c0e2402380b60d2c011807b008a009401e8357006e0d441aa8d211a76352c1c88c351a5a030c8078d4f094634647988f5b2069030e012804500f6008c02d803d06ae036406181411a1e04a438a40c3807a0d5c02d8acb19e20284049819700b600f41ab8d2106a234ec68c81a51f620d546a5838b1a920bdc01b811b1e5603742ea403d80b603641a580a1012629dc5c58353171200f47d88dc5171a100406187e10b5a11cc13781968187016c21a8b8a807b3ec43ec8401033900963ab804500f6008c1a58025007a0d440618ab500b609b456240c388d2028c050805b0186038c094815d02c2058c67f8d331a460a0c17282cf1a3608ec66140e380b602840108d1102d205bc67b842f1a09030e1a8803708d2016c028844d1a0e34441c883ab185a340c0348f290bc63cc4680403d804a11a402d804500f6008c53b8b8d05f62ad40618775007a2d02061c3ab00b60e442fa8b83071a2ddc1798b8701760dfc3478146807b016c022802500f611a45c682fb0756008c01e805b00a22dfc79485e31e622dea012c05b008a038c5c4834b00f6030c1368583004606fc5bf8b7d16f6069411e858b004a0a848114025808a038c1a5807b0186016c0118b7f16fa))) (q (q (ReplayFast.packedGroup 6 0x37e62048c289bef0d5459f4df1828a30826f7c0570be61bd4349801306fd1ba603686e89bd73d7c608471b838e1bc477480010e35379e00980249bc70d542454ddb8716307a6ebd06718293496000800b1a4937566078fbd1f3d374e09c8b3f06ae309a6e8cbf518260adc664c0cf187f3044603c16918512fd60b18c288d8b0e8c1a0834307fe127c614859102de13c42e386ab0d8928ee25182f3075a0cea28fc3ff0a3e30a24fad0311eea3eda4eac36b0331271666480ac934326845fa83551cad26861a68351180d215642a8a3a932726844fc82a7139126464e28a1b054e27d249ac935133e0ac44ea4935855e0aac4c8492993420abc15589928827104c2078540924f2144494892f056224ea428c927125a0a9c49a4845905a2114428482d905a20ea4e7cc3f139d373e73789c49b93267415889d29b5f0a6c6d746b18d6225426e2c41b0a81200640080e110ed36ee13a81d29b27364c59a4db387ee29d26d8c46908a5355e0258d569b5f3a5c0bc828c90232044070889c905b20b441747118e22228a6d6c53d09ae06726d5c2ab117d34ae15582af131d054606a815098f30abc63c4ca3809a3a725fbcdb102812f2e7378ea51cd52efe03880751fe11d6e7fd875a976734ac2604b4b80e201d42c381f883cb07940f18ca287bf0f7c26f4b49841e2fda18ccbbf0632326a5a3cb4917662d1c0f08b4a9767078c0f28bb2976301dc03a84e08cf701d403982991de513f627e867b0b792d265a48bb103ce2f2a6d1c07700e20f3c1ca4da19e46347c1ca4d9d805e00b41124c0991ae236c36088d48c6f01d403b8080892f0aac6048c7c83df07bc31b8496930f0ee42ec48738a86151c43989869b330d545724d978972134a6c9c355165506ae0d281ab045536160d281c89b0315447978b529aff3b4c2494d7d836e4152691c1931a4535e61ae835f163d35de00981c484bb175c2f1825c9aeb0e7c1e04b7b88f62dea6b9c16b190935ae0c584729acf154464e4d59854a167a6abc5451f71354e07088a090e703844394d518ad609526a5c48709b9336666c8e6a8a2b080c28a82df09c640426a3c1b709110afe28182be9a870d6c70e4c7198e200c269fc0531a7d24de49d89370d8224e269fc05500b22e125bcc16502ba2de269ec0531f6934466888f7a8817155420585969a770ac410882789a73187c2f185c0995713d433449d780ea07fc65549a19442275c15889a089170eb42454d3582c217ca699c3b3068d196673582a70cb11a8e2d482c10b3d103632986a3048e14a42064d2ba086404a694c46f016611ca691c5b508e5145e674851685f300fc0f382f90b8118fe309863e96ff2dfc09681231a592dfe5bf812517bd347605f81009a3702fc0a34d179fd2077268ac1790512035a689c69b0781266e7f4899a9a233e041024d0785ee0e9419a427b842209ea336c1a703c219b2682c49f206932360678c8c9a070edc182834896e700344a2c0130de921761d784f28493015402b82489047038482044899046148c244482396e615d23acd05100c91d5614c82388e5714fc29c84208d6310e441146a990ba2512292c45f028e3b9c35442b38a261ac4249425791a209ac48385251202095c4688d05117e0acc14b8485093a1b7c73a854b0b2a0a943ad8757062e0c74110828d11ea2d3c0ed803084af1494480890704ae0b4c159c4c70566241212bc5251202131c48282570567139425d890284af234429289011a0a1b8432282b1115a095c44c8f51098e241410789070e560acc36f8e750dce17343ac875520da341c2898d031749341e32d8513174a0e840f08f2904fe3b9c6a9452591a2241c2a58d070a4a220a687c3ed1a1b0e2422a4d0791a23414370865b053e07cc0e580c3117e34345e88d069a1b2344158825b1159342628a816f1a0514962928d0784c62262682cf4f04d6241a681c3a11d9534060298f9099ff0e9417b833299f702ec0ae8146836307740d884da99ef121426e479d898a1e72031c5db00c533d62438e0c99e70a9c67845fb875a06942fd4cf1841e09ea676c1431e9933a67e4857499cf3e5c0324ce18b4a2f4a66ec211054e091266cc1cb03e5335614d8e08999f38340ec8b989977047465d40c38536030a665c0571ced0ca602c8328998f057475942b582c20ad2662c06b1b7533062518fe31e2a071a2fdc4a30bf6009265dc15f190932e61ad803b00c532de31185db00c200140e24011824640dc1aa8e8f0d9600440018dd2996b01ac82f4cb38b4e11d2658c4e30a2532be150858a995702cc7a44ca58406128482c4c9d9c1e15d227fc4ff1c350b0616182c101592fde5fb8c7c993701c403b839688b701cc03b845a98e3318c6384a5194a210a4524482d855620b264cc04d01d5289e10f8158939f273c513430b87d20c2a5eec56d17b9325e128854093ff10ac21a89fe992b078416f470b8ad21c2a5d6c0771759249e15782ab124d324e155827a99230a9c4b04c8f87ce406a646c177022501f6020807c990f05dc0678110975b0bfc0184b71975a32645b8812318fd321605c8100975b2eb45c581291a1d2eb608e811f175932066af82dd1aa927f62ab8ea2939f27f415389ce98fb0aac1704b43817e2d0a63dc54b1fea3ada62bcc5719a5314e2b58c630a8130fe6298c3e98f30aac4c54c7785fa) (ReplayFast.packedGroup 6 0x67461083b1019e3044035802d093e0d0c634836f1852307c612821f167d094e0678c1102ba01ac1d88c1700ae17cc34d819d18420434615802d0b1a094c24f84e506860d2c1b78c290dba3092129cc1700ae033c608806b00223ed47768375183a02dc378823b04a506760868c2b004e008400883b1015a0dd460e8c1700ae033c608806b016e128c1d6819d182605747da85f10de23bb4356823b09e61634129ca3b029106761258df709162cfa086c01106ea307460b80cf01a603440168a9308360674611859904a613c42a084d71b5a306411d810d19a2187c34583c884a7106c1d885990a1a143c00880cf06ea307460880b704a60b6416b827305b6306c104863b1dce16422ccca930022033c06880d306ea30740ce8c230836127c6ad85991841067626a84d9033a15022ccc01106ea307460b80cf182202dc1d28c2900ae01ac0b486f11f6a08ec776846585b209cc2de441b86ea307460b8057019e304403580d301a200b4549858d0b321504614816909aa308c1d38fb50be61aac349846507fe0f26243837f0d8a0bdc610419d8b32094c0ce43b186ea30741d8824f1ba10ec61cd8c1700ae033c608806b0be23c642f98ed11e2e1a4c1e48c2b08360edc1d88c21184a128c6f386c7167d106e0678c110836305a2c8c5bd1851106e611839b00d6015c2f9869307360df21e4c39b07760ee4610906118450dd61e48eed06ea033c6088167182e01ac06980d11526106c24f8d5b184213e460c84d91852308c1d58dee89f3059c05b82750291106e1ba80cf182201ac0b38c1700ae00b406880d309e217cc34983c91dda02dc5498c2909f2308c2de82751832135c2a0837f05ee308420d86c489f3304402b84d90bc23062278ca9318520eac1d38c2118460f8636284d51b890f261ba80cf1822059c60b805700d6034c068802d0042009c00885db1f6a0e6c0568c2915260e841d58c211ab638b481943759856033c6088167182e015c03583751c923ed478c86ab1e2e0f841ff83c91842128c4a2833a87930ffc0678c1102ce00b40108027002230a42c885c7184a0f2468f43e1819e30440358167182e015c72485f30d2617c4356802d18520f842518c211a060d146b68c2306d6309427c8c1e87c3164442e43759856305c02b80cf1c92127c6158c1102ce01ac2f886ad1cae13ca19ac16f1ba2093c60e421f80a60e843448f3a830f058c7174177843e034c64b4011967e05dc1a58187184a00446108c1701520d7c1ad8c27183e31a46b2849f09620ffc20a8c291856303c0d08335039232d460e8179182105de0c38c251c322cfc2788c13182e0dd40358001001230440bb8179181e307409183e11b4d0dd61ba8c1702b63e82278c375182e056c0b88b3f182201ac7d04375967e127c0088c2102b602a427883431e460bf46118c1f00de0dd2278c49f0022308405484f10c1e35de6348c1e8c1f00ec6dd44f180220dc4610437580763402008c187184a0044607839f02ee3044035815b182e015c34486951f122cfa008cdf9030e30941ba8c13073e004459f4375830e30941cf8c1702e205d46088c29183a10247ce41a1875613c46104187967e305c02b815b030e30740ba817b02f237f46098c0f18223e64614806b03420dd461084f10c1e3a3c36583ff04da307c01d8eee8c1f061c60e8dfd0bb618367bd8c1489e30ebc1d38c2b09e2308a1bac187183a05e4608806b185205ec6078dfd182e056c1d584090f7506861a5837506de307c610803b07c206820c3c187183513c61828198830f061c6ff8c0f02e6304c0ad82dd0312061c6ff8c0f02ee30440358c29182e015c0ad860f0c1a184c7908689196e39241d5849f185635dc61041879bfe303c0b98c1302ee30440358c29182e015c0ad811b09e2160c7348c2107563ed43098c1b05ba061a6ffc0a9012a37fc19a84f1024630ac1bc8fc7182537fe60b823f198630526fec17502f6304c0918c0e9b7713c460b805702b63bbc0358c1102ee05e46ea8c1c9aef305c0ad83a718463c8c1b68dd502ee304426c8c19035236ea19ac33509e3309c7de812d02e6304a19ace4900a60cd4609817302e205d46078c111852307460b8e5b09e10cd660b80a9023639240918c0f0b0639a4610815b00a605dc608806b1e323cf478b8dff1aee0ffc228834b06ee37f419a4d779aee0cea734c3711ccf10542284dff893e128c7388c2089e31644035815b015217cc7ce866b07fe10242788c21093e37fa72dc0a9012a143c60d8511184a39661bc8fc48d8b0eec1a4433d98561444055833d0d89395e2c88c28839305ac02a823f1caa3c6479b8f3d001e072272ac0090016412a362c33f0d8939261d78c289c83360c0c44c7381a231ca71fced500c9360e08d81231a230444607446387fe304c61483a102c6118a0e6c1e11a22360c0e64e2f87423daa716c34b184a092c1b68c13167e309c0968f7c9c4b003c0e24107827204d40834e219daa071a70ec24b17ef0e7c1ce83a31842308c61584b11a05041e0848105020e2fda6b6c36f1ad9386e0e18ed51ef938661d08c289c1f37dc02c803900ca175433c8ee9182e06946f181c3185608ec1dc8c2918463f7c67f816d02d20ffc6078f6d182138261258b3f1bee3572703c3ab185128ee13982d88d0328ec25186811da240d26fec2f3183d)) (q (ReplayFast.packedGroup 6 0x70c08d823f0793044c60743c5873e2cfc1aa8c17004a00440b58c0f078a070c3138ee90baa01947be80070236044c1ff8d36878b05ac607823b1ba10cd619a816d181d0ec61aa80648737360c60943759b0a00e471f434982360442176cc21182a383c59f42d982c6304a167c02500223ce479e8f7d052a046c7de823b022109de17e83c50a222754615421f981e05ac6ea415d86ae0d746108e7f183d0436242849c81ff0ed460d821f18262cfc0298c17182a0434613812d04ee3df42ea8f411ee203fa086cb3f182a00e410f8c130a360ed4012801115260de42c1810d05da30840ae82d9093e019426985d5090a3d041678f71181e3064376830989b201bc61142ed896231a40cc84d30612127216cc583004a0044549815d093e0cac2698485059e303c09186ed1ef6002434342cf8272044c0888411082e31aa0aec1a5004a00440e28ee90baa3dec08d81231b06303c1278113183a0ffc0b08062821b043461440ff985230640ae80fe84a73f64608421f85b2309c10f82cf183217541298c1685b302cc28d83b51cb10b3e59f83b504ee019401c8c1484ef0d741ab8c1f184212c46344253804a00447748cd104760adc607823f183a08041748dbe843f2cfc05983b5002201d40ff89d70cc601740118c0f18421c146138fbd080a3df47d78cff01fd068617e89d482bb058c7ef410d875630841b781a0804f127c65b4025804e30847038c29182e009459f41018946018a012c10d181e05b40138c210812018c2518c2b004a01b40378c1901ff13646114025821a303c0b68027184210240128c1101aa02dc008867d1e6e046c0918fbd047608fc6098583183a0ba413882010eaa0b3a031cdf516e60cea012c02718420434607802500c608ec60b823f183a30a4204816500d6015407f85f30d5e3ca477380b704ee004423240ff804e381c6104063804e018c6104025804a30ac60b810d181e009c6108201183a08fc031ce0700c500960138c21075a305c251810d181e059403580550be217cc768868301fe009459f8013000a0cec07d8eee81ff009c61083ad021a303c0b2806b182e128c3784063804e30840868c0f00d6059405b8df91e6d009e60b810d181e09d460d810d181e03fc11f8c1d167e087c031849f016e00b416c83bb004e0ba46098123196e3a3c08083ff06820d2c6928fa0804f018c16c84b5096e0eec10f849f167e1ba460c810d181e03fc11f8c1d04a608ec016801b0042009c015801115260b3c7af870d18220d04035815c85b3087c031849f0dd230640868c0f01fe08fc60e825304760b646eb82ed00d60b6c6f542d980c612cc2568c2b01fe08ec016801b0042009c0158011152614446128d6d07d61c3416782d91d2a266a176cdd70412002c66d863c84a707f43748c18843f2cfc1cd806301fe08ec0868c0f005a006c010802700560044549821f024639246098c2b096e12d460b823f183a080417480ad059e1c3470e421f843e02341cd8063093e043460780b7005a3df41a5834107fe0f24080421f811a043460780b70baa17dc08083ff043e2fdc612421f805a0e6c05b808d021a303c2ea85f702020ffc1b78340820730747d18c1880c700b4081834304a630a40868c0f02da0e8459f802d02060d0c1a5834907fe043460780b7043e040433e8e8f0002018a10fc02d02060d0c086821e820703fc0868c0f016e02641cd83b71852308c60b816d00de08fc60e81030cfa046c7878b3f0246304a081c3b3184a04346078055073630a40b683b7184601bc34485d501fe00b41ff80fb08060d146138369183e32e459f40ff821a303c05b802d01fe0e6c1db8c29184605b40378f3707fe100c613810306e20d12081c0ff18520434607839b02da0edc611806f00aa17c4768849f038e305a07fcb3f06ea309401680ff06820ffc1a1810d181e02dc0088a9307c230a40b681031d1e0ec408d812318263ccc17582ed0b150ec624f83b087c300b407f834107d63a44086842087933a3c1d8ccb7182d0dd6614802d01fe0d0c24f834107fe043460780b702da0e8479b8e55182d03fe60b8b3f01fe3a3c2ed85ff1da20d2c14ac065000a070a07fc10d181e03fc13ac16d1851094e1b78c2481ff043460780b701fe087e59f83711f79067611f81c2821b02dc0168a93019e03440698c1100d60434664819d185608040ff8c1d1832305c13a8057043e094c6108c2907c2308c2de83a71dc5094e086819d1856306c1008c1d19922cfc129811b1ba604d47be8c130bb60b74309818884a704340ce8c2b182e094c0ff8c19012e306c1008c1d19a208ec0678c1104ea034414a8011022e30540fa81e10cda214416d82dd188a067c6094253821a067461580cf1822080460e81ff183209d466480b70c3e3b9c0a4421f821a06746158c1703fe30640d48201183a033c608849f09f218940e2419d982e30a41d78b3f1992015c0678c1100d63c6478b85f11da200440ce8c21094600943788013000a08ec19d8eef07fe046c08b419d9992033c608806b021a02ac06980d1005a2a4c0ce834b0ddd06767d08d01093e00ec6bb415d86963e82086c0cf1822301c013802100220ec4056815d1826092c0868c2b0746305c0678c1100d606746eb415d821a30ac72480cf182205740ce810d1856305c02b806b0be21ab412984f2833b) (ReplayFast.packedGroup 6 0x3cf478086890baa000404c8013183e305c11f8f9f0de20a540ce800d093e017c00783b1205a30841ff85e880272cfc01d80128013002460a401380e62cfc012801102060184125839a801301bc61180090002001c6078c1d02d601cc59f80271826092c60b823f0fc6087c00986231dd2307c74785d506ee40b470483ff1be1009e59f8007181e05ac012801102460b747bd85db0c263902000c001182d00360038c0f00e62cfc02980250022092c6098c1b0c520ad438f8c108003001c6078c1d02d62cfc7cf823b000e303c60e816b00e6026459f8fbd0246304c125800d0026307c6b28c2106aa0f14000800b19120192009c03b02060d6c68085d500163ba40e1400d967e01cc0038c0f1f7a30740498091004a00441ff856d1f3a072412a8c11093e14fc10d8159001a115480c830506d2013c631400d9db6001e0808b3f1836001c6108415184e30a400685d50d2a004c61283a106be040c13b8c1e802701cc59f80b3182604b4306400d8202001c6108415184e305c59f807300260d7c612824b001a304c0ae8613025a009a009c101000e30846148415167e305c16786110d32003461283a1078100363538101000e30846148415184e306c59f83ff00e602cc609812d02c6062416d82dd183a093c61c858d08c1001e60b810107fe001c2ea86791dd2003408383ad038a004c19b410782020ffc00385d50cf2003460b80731dd2009461280b5073e0ccc00981c304760ada006c0070baa305c08083ff167e0d5461283ad001a30a2003cb3f004a004400381110236374c7be4007982e04041ff823b18522cfc03983ab020e058c609824b1bee0ec414a80071a6e189a083cb3f00a6018c1d68c2506aa17b400083b0801b0eac33c8073167e014c19c833b06aa003412582d90d1104060128011020d01ce03980ff866a30a2039c0ff184a04040398c2100ba306c60b8b3f004a00440e98c1900ea052460f803b06b6040c6808d250baa1774037800b093e3ba435386411846340c0e183b704763e8c0568c1d03fe08fc6158c0f1ede0adc15784628293074c60c807501fe309408080731842017460d8c17167e014c00882fd02923c640378c23076e3e8c0568c1d03fe09d424f833d1a4a0d2c0a2427580e630840378c23076e31a20a4c1d3183201d407f8c2500e6308402e8c1b002209d40a483431f4602b41a08c1d03fe0cf20a4c2751e7a04040398c21182e0edc611806f02920d1424f8dd682932cfc0298c1b0202305c0398c21076e308c0378f291dce30a47ef863901fe30941dd8c2b0a22082416d80ab03a6306400883ff05da3074178858d05ae0b5411d82730512070c608800f02910bc61ff8b3f00a604040398c21076e308c03785f30d5e03fc61285c718510bb659f8053020201cc61083b7184601bc2f986af18520eec77f8c2a83a703fc612810100e6308460d8c17167e014c008806d03521ba47f38f19093e3dcc3568f390206307c17e827520660d0c61580ab0a223b1c0e984ef05b60aac3338c1c84eb2cfc60b80ff184a3ce40818c1f00e630841a58369059d040e01d835b00c903fe07f807318420ecc02e8b3f182e004408183091f463064192849f1cfe307c01d82750d1a3ce479e80610836334213ac2ed00e630841d98325093e0d0c1788275184604041bf432584ea308c0398c210766004402e810306123e8c60c8c1702023c7c30f868b06f9040e13a8c2300de01cc61083b30202017460b801106921ba41928102869309d4611806f167e014c08085f30d2601cc61083b305da127c1a182f106fd0c960808c17167e014c01280110dea1bc4002823b047e3bbc1a48c0e861330740b78c2885db01cc1b78c2084eb01cc610827500e6308424f836f18560bb460e8073184205140808c1707fe07246078419060a0ecc59f8a930dde0c2465b86ab0a3d0c2601280110236093408842ed80e6308418283b30202017459f8c1700223e8c60c836f1ada3c8c24f838b1e3e1ba460f8ee900761754032835d184e1054202427586de3c8a08cc4b11fa5040661483a1075e0c246124073804a0044039808d05da04041ff81078226041c08c4073982e01cc61283ad167e0094008832506ae309c1f083c9047609d46078111026e0b64614427584ea0f8220dc23b004a004408d80f71a210f261f08073184a2cfc60b83ad01fe30ac1928351183e106c1e48cc11f350f2608d802500220ffc07c83c88837305c0398c25075a2cfc0e38ee90baa189c34183e1064a0d5c6138025002201840038bf50676304c1ff83eb080b09d460743eb826e044a1f0cc1700e630941d68b3f004a0044176810107fe0464089823b02361c6a1d6c4a30611040608083a5075a308a080c073184a305c0808308875b01cc6128b3f075a0d446ed43ad80e6309460b8b3f09160c22176c073184a0bb4184c0ff18550bb660b8c0f075a37e408040738642305c59f80111bc60bb41aa839f185601cc60c807503fe02b402d8c0f04ea0c241e2c0530d123c6468085ed0baa3cf40028f7d01f6070a039cc17167e378c615832105da0f1460e820107c209d46078c5100e630fa1f0cc17035201b41cf8b3f06aa014c01280110d123c642f685d51e7a0ffc7be81c3023603ec1e443c5982e06a4036839f167e0d54029802500220f143448f190bda175479e83ff1efa))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc02781d102e2109c46d88d91172224c403820f01c22ea20b8c5890b0e34a423981710089074614d80250b0e1104302404f804a18342208427053603bc0a1815107fe0a8402781d108b6038424141d1809e00943068441084e0a8414d80ef028605441ff845b03a2120e45188910e721cd415585fd096e195c1d781811801074614d8151004a03bc0a1860d084e013c6db843d0b12074480388c883a33adc5d481d10dc214a4105820d11761a741fe88a5062615b464784831181116e40b880303a22012027c5c7053600943068441054210f43f080ef1b6e363c14f83e70b1209c476d804f0dc903566a98814809f009422082a107ce0a6c0778db71b1e3b6c182858701d2116c06a8c630bda0e341c5804e8c1b161c14d8605004917fe15782ab12a9115e6488968876f258c7a68956804b0a8444c829b117e00942b6829b053e171c0a885691212241c4688903115a18c43068905084e17fc1fb8f54804b0f9c22b83e7053636dc212842106e200941f38455053636dc2128305076e0174210842702860a7c0a8845b05421624377820b18c6188c2bc86e10c4a18a445f81d111a118a6213829b02a227cc2bc86e10cb6380c0e5808703e9189632d898312ca324c4b746238b8e241a012c29b02a20f9c6db8421084e050c2e382a1004a26044c1895d0c1a2592012c29f0536171c0a88427004a188c4f98a15138233cc7528e6e8c4722fc0e8860d1339009621383e7004a27c2308c2a704f50096012890703a22422307c2ab054e22da012c8d9004a229a2f4cdab11a1171e14d84d10bd215842619018883f0f9c20f41d18ffe171a0a8c3e70b12161c0e8815109aa115225bc4b71d6d18362ab85770dc203bc32d8cec804b15442bb86e111b6196c012460781c2201220fc41f08a918166878d8f08de0f3c20f45ff855e155c1f385890b0e190c73a864f0b2a27f427180f108aa1484395842306de1b9220fc3e701de36dc20f45fd85561bca0a8c3e701de15942cf8b4502f205422f8c5e9203117b60778d8b08e917a66db80ee8bc324d44c845c7855633c2005c0b3001516f60368d3c8457169411543eb82e60faa176c5a705d90f161e288568b3b16d4814426d828a09b41ca459982ca3472083c10713420d5c1a9834f17e5041e083859906ba0d645fd45999ca20d7c5f74107820e394a2c8c5b116c1147e29b8bae8a370ac438b450b9f9615d227fc4e505a513e608d82d489e713942a983c889e3111c389400b876a002a277c4b507a616c425ec18b032213fc29044b79eb231f225ac5b116d1041e0838e6088cb0c7c025839488c701a4029907688c3058c0b086f288370e1c22a83ef01ce103e0268405809240521f0c4e109b607fc286429d8b6a0a721e4cc050a2503fe27280fe878b10d421c842b10a50eee0368f448763013418f43ad84be0964074439b9b3a0c1a1bfc1db03650df638086b286d33ac4122434989ca2e921a0c2110db10cf62a68ce90a250ce60db8b6a866f11e4291900909b90cd600783258a763a32188c63509c10c2601187e105a61f52178c123024a2d520c2c15f03090bb62b1850b0b350b6602e8c76837f0ea40df42d5809a1f6418f4041806a00fc0208bb68057007401580e6859f01340c742b58b6a407a159c5630b3d0a56303859e84ef2d8c5b281e116bd09d615382b1140d094e01781dd03fe038a125c387137108fe247800e83f3076414d81f8845713dc2ce421f96a63abc3d141e989f60c420e9c2a1043208e20e4c54d033a29542a889b5098a28c40e4843b04be20320e4c19d0a9a295425d8a53098a28c429185790dc21ad477e419d8a9e07240ce832311d907362c38d6a833b06740e4c54b0a9a297c29181cd14ba131451b831309261ae40e441cd8a96153425d8a5e83931b9c21a8578838f0fdc2bc41c382fe40aa0cec54d0a0623e20aec0e1113d0566070889682930f3c1cc41478436289a083c9a106b62ff2080c487090a134a07fc47b056502460f486050455022e2a38cae80e734ec7a681cf00bf3d840a340278562084407d843318f500967a6814308ad004e10688230dc239ca008c1d909c1003e1c384e0801b0e840b78688801708047ea4007905a211415782b11079000e11f84bd0bfa071a000c0730002000c70c824a8007000403980b50016308c6098e071842001c6078b3f182e000c2ea85f71dd20dbc0a28f2307fe127c71286ca80170e9c61440039826305c0038c0f167e048c03980b5001600047038c2100c2004c1b78003183e39fc136849f07fe32dc74786ca8017000411d8c171c32001c6078073167e092c3648c12801308543aa4001982e00040038c0f00e6025c59f8025002230540d2800d0baa3d0477481c30476002c60d81cd183200241748c130dda01ac1294009967e004460a81a500e6025c000800d0baa3ba40e1823b00163d0460d81cd1832001c60780091ebe332c0b28c108017001c6078c15034a00342ea8ee90386000459f80530246106c609868905d2002a006cc15034a2cfc01c8001000e303c0398099152601840328fbd02460d2c609824b02060ec460f8c2101fe359417e8c6907fe103c24f86ef0dea3e2c72a400b80da01ac0058c1918221e4c0e14009800e303c59f806d00d6022c60c8c110f263b62000cc1b00e62cfc0298007181e30740b580091e32) (q (ReplayFast.packedGroup 6 0x2f1c5c5839f01f2419a052c05d00b6014401c806519ce175407a86790d8e3502050c54f0aea1bac33a80930282017427180a506f60c342628727086602842fc84e30aea1b8432d86b50126008c02d8051098a1d943f8877d0886124c06184790a4e11fc23e84dd0f6217ec0e5827f178e348405f803919cd02962a785750dd619d42b880a30282008c02e871d09a6028431284870ee61f5425c80c30ad61e9c01387908147024c01184bf099e1f2a049c0930ed61344347409381260504306871c812716fc0a0809309961c92049c4cb0b7e19f43368093014502863a3805b04062dfc1714093828202840498439014a065c2dc40a582820284049805b0042005c0cf80e716e1028e24f80a501461fdc28684e508063ec43ed467d8b7e008c26784c70f9119b601187cd09961fca331c3f3068118fe1538c951cd51836050809300b610e4826819716e116fe617868f0eae0174619414184be0502201c05d00b628b43068401080635120a0c02302821d2a221cfcf0fe1050602e805b0282110c3a641418eae198c39f842b1cde1bac33a8141088e1d1c02d8dd90b7e34b20a0c2650e7e198c267863f002e0084076805b028205fc3a387670406359c39782a70ccf030c3a1466384de1daa325c5a717c118fe2238756888b11143ab463b88f60cac2498f430b9d18d65eb8ce517bd18a623d8bcc8c4b017424385030e45188e835860f8a763912306c05d00b639942048d4e851715041458d168c0f136c27081ff1a2d181621589408c03161423745fd87463b1a2fcce610a22388a2fbc2b113b10fbe5ee8c7087db0fbc1f6803081bb0374210400b8b4e002a1dcc011077238322f6c1910169171e14f82a10792235c48d88c50e5a227a2dec1a9039d15565bc8b9102be2dda291c11f08c513c60358e1482e3025405483d880cf019c0b888c889070f9c210415d82ba204a216c42d107210ac418442d885a10e44d941e583ca000222fc03702520182181c3030d8110a61ca807b80f60e4a1e4c429122a0f24655838711f910a6214890f0792009447983dd0542228414d88c7041e156423d85c50d66133c77e88e88853131c1e4c02511e60f74150858709e223a421483c90a4615242ac85550aba245448e88b5120e0bb4241845f121d120e3b5876f0626124c35d869f187a166c1fe8201059a035435280ad032211d222fc02511e60f242ac845e8793241c47e891909e223a401288f307ba0a84450829b118e083c14f88d90b7a243c18984831afe11ec48a8479070e003c83581f109c6140c1ca891d077a0f222dec76b0ede16f423c86d71a1e023c1c3800f072a075c0ea80310d4a0fbc0a58e8c8b7b0094479891907ba0a84450829b118e083c2e286cd090a023c1c3906b072a138c3bc4599877a32ca278c90711fa161c150802511e60a6c46383cf09e20f7445080d5102a10b47aa864b0d3e3bac1fe448f90463e52241c2a7090622d20d9c1d7091e06ca241c2a5055624742b38c3c88bf12ec48a445b870e19a21b4c4e320d504d61b482e0811f07c424e838f09c1013e63c89e6808b140c3344025808a009447a4045808a0fdc02740558bee32ea027c45b009e015415382110b0e0a7c14d8045084e04d4183808f004a0ffc150845f12fe08b43218e750c9e3cd413d846b14c6155c5a48997098227f41d781251685117e22d804f00aa161c022842708bd074633781d105c1117e15381d11acd116e02782a1026a0a6c14f8025008a26342c38427060e26f42c3842708e605fc1fb8b4912b50c1e2b2859f0b7205d414a408f808a109c14f85890b0e023a0e6c2a71acd05a65b3812718e9059e03881f482ab0b847ac8f4e826b097c2b68045084e0a7c2c3847302a2043c0ba872b04a9023e237856101ba108c395808e81bb11cc09a817302a1023e183836f0986347a02ac025053622f2022c0450882161c02a846e80cf05c47d94055808a097c022844105360094047815500ce357c08d83ff053e161c7868d6301ba32040c8813b026a3ec46b884231d0a33e46458cfd08b6321402a8d6f1e0201bc1d38f1881bb0ffc0ef811b02ce355409d8135191633f45cd80dd1dae35ca0b3c1610311023e22081cc80cf01142c384411ad63ec42398d2902860a6c14f8167011e108c74281690766116c80b806681370dbc0cc408f8212026c047832305a105a67d8811b07fe108c1d99017090616646a68169074e117c35585bd171516661ff811b0b3217e477381651a35120e7088d2702d20e9c5ba859882cf01142c384411ad63ec42398d2902360ffc0b38e4b02d204d469884231d0a166422d86011c861abc22fc3a708bd116e2c385ec82cf059c0228587088235ac7d884731a52046c1ff813508463a14241845b0b8e17b6781830509e2075426e85051a3d171e6a48c031b2a37ca241cd4d181636546fd445b80d60e9c6008cb500a62e2a0c4c2050c7e06220b8c60f11b60ac44534045804a0a84022889682a334a47d540458b0e162414f829b054200940a8845b101605c4694847302fe01140b9817507fe03a424188cf01c22d22241c8b90c0e31fc6698c8b055e27d222dc7530e9e23fc2b2859b0017167c616800b0b7107460bf847282a300941508897054210fc012829b11fa202c45e81c902b23afa027c025053e233a012c2a105360a7c2e38151004a) (ReplayFast.packedGroup 6 0x324a1f6c2111cde17d415d84b71fe61b841d7865b198a324a19bc17f096903d621c80f4839b072c19b40a18042237c0508a49148a26b44f285570562073433080ee839b1bfc2ca86c109c6116c52040ef9e9a073469d40a191be12e427780210142109c215851b01de107c51540ef8562152c07786610dfe165436084e3094903be7a6814301de0fb228dc427083e26a2277c4270856277c20fc0ef1b1e107c6db83050845028621389e7147a10e40508d2310b112e645d84b9091d12f6243800e897322a447382b10cae138c28d84a588b62392247c02111d5122e15882110a960aec73787ed0dc21b7c2fa81630cb6193c1d78d3b0dd20912050c9af140e10ac2458a2f0dc203bc32d80a0891715d47a78551135d09d61018c30809f013c4cc804f04ea2742027c04f054e31e44d741c3838619a223ec563175d002e005859a822f05cc08b4197813202a40cb444996fe363202ec2030a15008601088e080b700ac11c40218042017402d44458a3e168422a43ed91d210ac46e401380260fb2005c01300150fbe00983ee8623004c18841d38026074a141c013050507a600981e88887004c4e244338026314a201c0130e190dee00989d686eb004c52542c180260b0219ec01317590ae600982b88433004c10c433180261a92176c01318c5088600982208587004c80b40db80263f32056c013015900c6009803080b7238406d84cd0026016c06d8ffb09dd016e01080db0b4a237c1e9846f094a2d3402d41758532151c76740db9196238447381750b46150c0108e2701b50ace009855f087e0cc20bac8e10042238c0ba829b053221fc474824b9a8e22520bac5a70b1614c472288de8043008426688df0042238400985a51ff20f4c2528591096a05d425e845083fb13dc1c3824b20d606c429a81fd0455070e0a284b882eb15942f840ed877a39b2010c8df004203b44708ff9058503b647088e70042237c45d855f187a0a94076844916b6138c2d181c30116232c40481751129070e46580db8abe30f41528b5b09c6036c43f4175841e05d4411817f0d9e0dea0bac20f091d008647481750042237c51c80130f9e070a0bac8bb0042237c51c8175084e10ac0768565145505d60098a050f9e0acc0ba89aa856739bc370865b052b184473581cd8286072c19a402191c2004c46f8ff90042070e2ce82ed03860f2c35185371c89070e7fb85a719660cf423741758ace3e0c61e82a504020b3435281c31965008646f88bb0b4e0084213842b01da11cc2b3856502fe27fc0e689a88043237c45d88e3004215242a68f830a062392010c5a70ae61b9c2e683751152008447285630f0a0acc14a84e302ea0dee2cc851286eb004c7fc85671f0630f41528201059a1a94659817f2056232a176c0130ac60bb435142c38026157c33f859d05861a8c5dc80d781ae116219ec19300b50cce0688f468663002c191408381060e52184c1d91732004213fc4651d4106b6722853b0281067e3678bd882830e1c0078d1508b1049e00983ed1a1a00c207cc53b0a6a115426a8f8281db004c7fc800b1f05036e5ec820317cd01765d7852d052e029a02dc4510aca01460778c872031008e639811280271a3c2688012804311ec76186e10d6a0d041f9905c802f0bcc2fd401381f2004c1bc868e80271dac00984cb0d1d004e0cf80f9077a01440108017004603b402d90230d1e096c26784c502821cdc2ba86e10d6a014412d805d0ece1d7438a87630e7e10e406d905d067a004c3408ce280b709a40284023833e005c01080ed01f20ef4028805d00b61a3c1348023099e13148118b5f193e329c6568c6f024e122c394833d0e4d03e607c819f84c601420a0c5510a9a1e7207cc73701f2014412d873e81f31a3c3b584cb01f2109c2a885750dc21914028875d16ae1cbc13490231d7e199a07cc05d06f60c3426584c50eba00f43b140f581c23afa06fc0f702de3fca06dcbed197902860a1861081270e7c19940518d1e024c028843d0ead0146347809300a211143b5405182821c543a680a10ec6008400b80e70e8e39cc36f80db2046014412c873f01f63fb4004874281b71d340a087151ce61b8434e80930ae2113c1ee868f084e0ff43a780a5861a3a4a028c1410e2a1d1c0c083dd0ab21c0c02e805b00a2037c06d8129023a2e145be8331065e06b477040a18046028405240a3841a155c15787a30dee1be45ce86450ca63d5c12340a18c4a008c05180f900ba028427184871681028626280a08147131404983ff0ae2050422840a18ae2024c21380230e8e016c0cf830905760a9415587a70f22086c6a840938282008c04980a301ea0dd438e87cb014a02841de8fb104fe1f0a1bac0230126028c07a814109a2131439387fd01420ef47d887dd04ff39cc21986e70b9a144c13f805d00b60dd45fe840917150dd602e805b080637b46a08dc701f60dd2201c05b09161024690427f80ba302c6fd848b1cc503d63e684c50ff5029626184c50fa102860118093014a028407a8fb101f1067e26287d481f313143e140f59f621f72052c4bb09961f2a050c7470a9e15d437385cd0ae2028c01180a117b2029426987730c4a030c1848c4b0fa90296050805d06f60c34262854f0aea1b9c2e686e10d6a024c0a0802300ba016c39387650fe2110c21984930a2611fc23e80a517fa))) (q (q (ReplayFast.packedGroup 6 0x29643789f7138e041c50e402b84ce0254071802b04c609940524199934a198c4ed417d93ba08444d341078872122a052c0a511fa241c1c383cf0852025c36281b0814b041c0bd8911122e00f4052890882f7019c0bcc2d302af138c3114107977a041c2ba86e10dd61ad432d86751222233c45589ef122e3d7431f888c820f2ef403388f7119e22ac45e880b0aea0b4c2dc86eb0d96122c33a8b8309ca362416f409581860252079cc8717b605ec14740958056099413382630012085414c85470d4e0f3c07982fb17b60a3c149809501521b4c161847081e70134024814881c71314015405b851a0b5c020c28d02f20a4a015c2670056134a019cf231952136a015c26304ce09942db8033005601042288ef711f9010622885690012019c020853f0416016c2138ef7084a03c47f988aa80b700242288067008212c4004820b090e019c2288ef709ba072c213857904f21b82020c427090e002416885690a8e08e42a0841318ca1c2c2c383e716820cb40ab8505008211d40bf804fa056233a020c46902fa0cc2015c0330b6e098c1338265046e08d42a3844108a200ac168802700ce104c55a866c805708dc11a867b08a200ac22085470cfa01242ce40338b6e098c13382650066002402782330a7a14e429f802700ce0b4424f8547200601040fd80870432016c07184b10d25016e29c839105b2085c36e40418082181a027c0090a8e08e415082d1004e019c24f848704a6010433486af095e066400e818f0d250106013806705a20e1c020843511f901066ee8e171b7a06940e28d3918b20e341c78342806716dc132826704c608dc11a8547044e016c220804105a2009c0338693095a12cc2478541003200cc024804f083623f2027c2d1004e110403386930642183420d83f103f603cc7408419086a0ef40834041846e016c11a8547044e19ec020844111fa2d3c20281268083030c243804f0882162c07983bd08da01040a9c0491e390106061804f0d46110480a843502a60bec5ed815b03760104623803916a9054e061801b0066054c0ad81bb820e0c842fd81bb1b9a0d4462d83291b8106ee5dd8bdf06522d52083c5790dbe193c373868506c6202c6bd82f1089217040f385e50bce24ac30c86410aa216ec0dd8d87042634bc12240f38732041c1c9804901e605122dbc2670b6e134a30bc12919a516de133826304ca16dc2a3849f0c2e0a642c5461790aa114c11382d10336019c6ee8e171b2236f45f581a50072071430f8ee91a72185c2ea8c590376117c7bd81df19a6048c3698f051a6102ae79180ab005e1a922f0c5e10626147c4e780070bc241745de843b172d1a4e37286930d391b967188be306ae38da36ec3c50cfd1b2e46788ab179622f2349c35d069e2f9213cc65b04f11236246825384a61a4a363c9f3142a0a9c4e046c5812e026428646a5891a1a92357c4e103ba136a238c14906ee11c2355c0131c891a9e2db858a8cff391c5f583551c790d0e33f8bea81570d0c8198f23015606c2352cc6d09b5054e0a98bda8d47321c784828e8d3b2fac1a88e3c8d33123434943ef97620fba349c38509c11a3e21c886a8d1b106c47a468788420dc42124681977a15d2097c12f084902061c280808cff391c1ad8e36882712b4209466d8cfe19b41a8835b1c7519fe71a8be306aa38c233ec48701e71c2c07980308cf3207421b882885e330d41788c408cdb2f941a68be88ccf2f0c1a78bc083bb07fc0ee4647809a123a312ccbd023e34822fdc5fb178d1836016801f01cd17ee6f283511bd900d601b8035000117e60d28d39038917d6264802089070c4c1ee8d7e888301341d8802d01cd04262b684410212120a2f8cb8d0ae90bb668782ec877f0efc0b08ede8b7f0ac436042ad87ee3aaa07ec2ad01fa091a2dcc5510aea1b7c3278211054e091c0928d668ae71f4c6898d348a6f14dc61e441f8aca15ca050c57101410c2614d8308881b169c20f43758aba1032194c03f0651088e11183748b43169c28a459f885610e441f459d956a0e6213cc279117916661f985c48b2310d42158a2e8a2b1bac33a86e70b9a1452164c2031ec90b1e68788f481b70b2416380da8a4b10f42924573887a002a292c3e716b913f64368835055e212a05fc0bf09f9147e494899289df1534277451b887220ca280c43910e1085e29f841c80b7085c02d44ef8a9e15444d844b98cb619d431f44b78a8a029a160cc450b3a0b0215dce6f0dd619d415d83af0fbe30c40b18ec8894b15441069004828f32340a38254832f065c238448f8196039a1ebc2cb0a023382085c3cb08e9008e128810b00450f361eb83cd0159107e2b382cd859a167a0d8c1b109bd0c5618a839287db3d443238f648017169c00543e9991a0952141c29b199d064e5b787a281e70fa414140a1814203cc0c988e3112a2e3c43f42fb8192039a0c9c0c3004d03ce0138021147e02844bc8d47018624fa050c263009f232c01388a9091e239c7a786eb0cea0abc16984e309ca30c4101887f19ea2392013c8e90142009c079842711c210e402782fa81e7123c4548eb70dc222ec32d8f4d1a76050c0e5833511bd013e0c99024804f0284013848f11c200840278427119605540bf9024804f22a4010804f11d622ec46582111cde17d415d84b71fe60fb437083af02c6009c079865b0a4a) (ReplayFast.packedGroup 6 0x764233419584360fa41474189826e11d206bc19503d102a61c3801107c202a406b4181801e05f60eb86aa82f73e3c305415585ba06220a0c18b032207a2092c38720d60f8436283b50851041e21a843910b103e624381c281e7137c073c5090a0e02b2071c55104223faa06fc3dd11d9033628183228013099c00440c5863e326a013c331072900260048259004d00260048907006623f2053c4470015002613285470012096401382a1014e2efc0fd80870d1a0b1c0e940ab83ca3282052c03107120c4204ac54f0a9a23c2045c30d077a3a82015cef711e900260458259004e00ac00481fd11e9022e12c8027005601be2d284f71ea500ae12c82630012009c132802b0a8e169c2b880a7046e00cc0378427060e211c216859f0b72202a037c033117a22ac467880b17961fb4153821103963fcc08e812304ee2202019c0f91c8a050429b402b84c6096400488bf11a222b448282a7006500262a380270532029c14c80270a8e186c10a829900560a94147800904ca0bec20788f4805700ac4828033915a15445e488828057098c46840278056131c1318027014a019a013c06f004e099c48e402784ce01bc45a8033014a01bc015802704ce231c19b8557092e138c31188fc80df00ac01385b1011600ac01980a5097e01bc45b88c91222223448b8b5917061b8425c86ea80df00ac0138033066e0552019c06f04c600ca037c26311b6098c4538263014a22e4037827b028634ec0e58335119d01be2a58f4a804f098c052806f0056009c7b381cb03be099c13180a50a1e099404a8a6b13e226fc3f58a1310d21fbc2ab8e6b0422196432e86610ca61bfc1238eb50f4603dc1d78ec8812b009c7b381cb04c602941328095015627cc43589c10aa2037c5e540ab84c60994052802b004e3d9c0e5809503be143c2a580ab018a033428d80df9cd6084432e865b0ca619bc123812505c103362a588331e9639aa062c0a504ca10e442040ab8de6195c75b83af0dc21bac32d867505be081c31c80ab179609f43cb84f08157263c3d587ad0575025650a89d3133a152c7a58d3a80df1b1c6958dc8804f00ac2678267120e00ac052809501560994133826311ea21541c3802703360b442f084531b2236f471e8e431212118403783a51bba195c2519066814b029414c802b0a8e14642c540a580560a642a38ecf0c4623d204ac4bf005500ce13388d88057099c04a8919012a098c05282d10056132c25d8265177a15d437086eb0cb619d40198a4710ea27ec51289cd08760a9c6b38e6b04220b7c7f98d8902462ed2019c263005612ec5de85750dc2196c04a80a505a2132c086848500660c3413280c503620b4c2718cf70396231473588b2818b15d436f864f1cea1b9c3428a05143a268c4ec87bd109a1efc7fe82b11d6a084421d80df048a128c1b085fd1c2502561338095123a098c13380a5012a00ac26584bb021a099406289cf05a2121401980cd054207ec1c783e10152035c47e40cd9116080c5fc8bd51c260d5447440c5939e12144278a1f134a276c36082110df2194c7548a0914220e041c383e0812b03340628263005612ec5de85750dd619d4370865b014a12140868095054207ec7b3838f03960f8405480d718bd02560338094819b03141318267005612ec05284cb021a09940668bbd0aea1bac33a86df1cea1b9c2e68637090a0c7418b81d301ce2f641b480e281cf249c360888681c7080c7b288bc819b12140198547009a039c3238067018e15bc20d82d309c633dc21181cb084e1b2a062c26311b6098c052817b119d029613380a51232029448d826304ca00ac08684cb0532121410a837f014a099c25d803301e634fc004804d042a0a6406680c505a50336004804d042a0a64242854709c6393c19e80cd0192032c5ed828f1d1a15bc0ad82a507fe33bc1d787e918010296015810d001201341318485042a0dfc06186370976099c13280a5020e038c06680c91d1a298a083c26304ce00ac25d810d01860024242821506fe0294083817d03022f643668e750f4622d20c0c26304ce00ac25d810d01860024242821506fe0294445417d89ca2452083c26304ce00ac25d810d01860024242821506fe029446c40c5854a0bec14740a5809a18dc5de85750dd619d405288db018a085414c80c9051e0a9404a40e38c1a00c2052c04d042a0a6431b80e3177a02942ba86eb0cea013410a829909c61394727833d01920a3c15282df0406221a052c04d042a0a6431b80a501c70b4c152828f0192031618b8030814b139446a409585be080c446402b812a038c13182670056029448a891d139e0a8448c85530d821bdc32d80c5118e336445a40c58d6a286423d819920b9029601582a1012a038c1318bbd014a15d437086df0d6a196c06281071192336445b4107943605f423d859920b9031651089f919b22722052c0e3177a00ac04a8263014a0314272806705a5031613180e3012a00ac1508bbd014a1d9428f857519de0b4c37084e309d2196c083815502c63d9c0e588c319b23b7462e879b018a3b92083c623141902961328263014a041c0d885750dc21bac32d8675030106c615582af1329060615081df04ca0b4c27581b119b23d9463e879f0f4220dc0c08ec8836333bc0ef8265108626543da87b308720aea083c9a313b23ff42718623141d)) (q (ReplayFast.packedGroup 6 0x138c47e85790dce173428988fa811700242a2858b053e09c404581f500e211cc0c581d50159008e26585450b16009426482170a8a162c01284c90996008c12f83c4804708ec24e8071062e1b5c0ef854509220eb40d18215023a00c40118219188e2d546268c371869086610c82211776087468c422185f234b461b8bde842b000410a8cac8347068c01880230442311c0d28c4c844308640d28bbb1a3232b410ec11f02f508665e3862502f5084e038816711e908461088212842f097c228421585f23332109c3831f82393a108c545011e162a0a7c00d1f4902960a780a483b3409c01580d4832719fc0ec819283f3003434a41438a9a18a45ac40ab828602aa0ecc35f06ae38ea0c6c9cb0056270a040c7751ea9004624286d70a8a0a6c11c81d91c1a004404082230442261c72e82371b5e063431581cc83e3155c1228c4f1d69067e19c819e80c315d47a7854d148500d601a8060815302a409241e5836e18b20d9c5b51c5506c62c88a50833304ac305419790d620cc157884883272f941a98be882d30d1c69981968243315c0b4812b02422e020c2c3b50a190606228847282cf121436b81808293138c0a2c48520d502d604280b4828700040f281e7197d047610e81b2813302641c183cb0851038e071905c81e70df482e40e381c61aea033c48d00cd039e80a83871d4202140f8817101e5038e34f83fc81b705141368396818b0e1c75090150d5e007478e408b87aa02142f64029810e0c6c0a44019803200a4062407180ea059a037c3850629019e1c3827e80bf03d441040418b6609da015c00900de017c0338071005615442ba8d470dc21b9c35a85cd0082222410b838701160114186905d110d00ae02f80710056351c03380db01ce22f42a885750dbe193c370865b19ae0a9c66e8e6b01c6359c2de811d0c5e184c0c240e78056233a06dc5510aea1b8432d803311a20a5445f408b9d420ef40ab851280e301c40338551005601bc2ba86e70b9a017c4498897113e0e1c11c804510ee2274736803d811600f2038c0670aa200ac44988910aea1b8432d8295112d010614d81d903f2021c042869900e20884111804101b6039c1c184de80cf017c45580331159017e015806f00be019c0a1802b0186351c2a885750dbe193c73a822b10f9050e2a885750dd619d436f8e751126228c44f8c310f460a0410184e3113a33d443b406780be223c6a380c310f1017e03781930286066401585510aea1b7c3278e750dc2196c66b820d03be019c10881b1052a3364012805e836323244628745036108462a885750dbe39d446d88b9042630220ccc1430326077c03781990dc208420ccc19904233d3c45b41998dd619d432d8645033200ac03388b3114a22dc39e82e119de0b4c5e88f5102c613a40da83ba833300ac45341438326077c015806f0c0615d437086df0cb639d4327819902862244735861119ba0844663805703520eec451889f09d21e8a0a1c97712c60edc4b6821902860c920ccc02b12ae25844aa82ab05a6138c311895a832700ac03781990aea1b7c73a864f0326351c4938879042a08ae4468731111206c614081b0842b24ec49789370427121c10c419380de00ac0cc85750dd619d43708193042625b40158067113e2f2443b42138cb6224c14a8967124209d44b4419392ae25844af89550592247a037c193045601bc47a405f917a23b4735861119ba03f42de80bb00bd064e0c988f50056064c1c38cab177a15d436f8e750dc2196c10a82390426285445682951191084e10988ad02ae1e8a109c02b11a1064e1098bbd0325084e1e985b109ea14820c9c5b107a608540a585750dbe39d401588cf1156064c47f414b9ff60f4c2d8838704263a841ca804b010a07c429083350622052c0f4421584a6085447a822b89ee41ac29a81ad04550856129890904a6085444141998a96154412b860281af0e1c7508d0f08c900ae004802b04ca0a7c06b85a90332099c06b88f50b5209de14f821284cf035c01988bd11561544134817d81ea202a06bc29f01ae23fc7fc8acb03e6021c0be4199857a0662132c265113100ae06b826704ee351c446802b1a8e11144a3402b81ae09dc1338d47111a351c13d802b0c0909ee6a388811dee0e1c02284ef117e240c75f827987f600f213bc89904cf035c1328d47111a00cc440426581ae09664518033112d095e6a3892c84a7124410b8d0f047b0f4c1c38ea1099e119211cc387035a0c2211bc1d919aa0ee47bc82b881af035c16d8256842b2e3c44c42138b1614c472240d781ae16d414f8e791c8a0a7413488ab112e129440540d781ae0a7410984870472085410c823684730a7415a85311c8a085a11bc87b171e224210ccf4f0dc2196c7fe8d3b09c6072c26e421384260a742c682b50a5e049410bc19b112d084e14e82150922085c6c08d470b92084c318887a842f22744488631113d085643c8b8f111d035e7fd80d68427222439980d787a608f406b84b4831b076467a850500b5035e0c680d683a7072c0e941d78b4e075a105c0250545081e2b380a683af10342b380e70b3503e62b38503098a03e20e9c4e31a950736243843283871cb415581cc8377072c39641b19b02083461d89fd09823a7c274816d20cd066e6a38880820b0a6c2e34023820a008a047c485011d049e7fc81268333) (ReplayFast.packedGroup 6 0x27409987f481cb08740728768843b087400486e10cb611ac263889e843b131c3da409f8e92085c04f80090441027e04e802b0dc2196c235809f013a00ac3af850f090a12ec10e409f8fce1ea414b809e844302740158789090a143c25d8787043b00f410cc0330151085e12d8748836704cc04e409f836600f204ec09d0e8209843b6409d80121ce404e8749013e1cc4034806d042e08643108b528433080c3b481b7098e1d7a10bc09f0e62002439c820d0eda01a40368091036e13243af409f8ea2027c0c98770813f02743a482390e8a027c035806d1dba198437f8c490eca130c3b64215829600f204fc769099a1db204ec26b0ed901de745846a80eb01d403b809d013e0f7a109ce9b0fc508467ff905c80970c7c02581fa83fb015c34441f9852e0a4c199829083ef17ec333835d06ae377a0f4c3130c75079646f84cb11ed076e6e68634832700cc01e400783b6001c13585ad0a86389c0f4826105a105a60c586c0800f076c26685430b5a389c130826b03ca07a400388090b06130c0b481930d260ef41c581f708aa14ec05441f7800e2184279886283d300cc40541e5804a1f1a0edc809099a209c0ed881f04d60984261881b103220940f287190d6639d414082b31055076e40484cd104e0c4c4108033105618ec0ed41e5862641740edc4c3104906ee3e3803c8373133447341b585622f120d8c6bf094d068e5b681e4815b15640564195810607f2060c0d10181053e01c8f76824b0d2c33c40fd8aba03f2008c8a90022238a030c0391c7e1f8a008c4c900c2053c26386370022121425d81251469053e31b8485043615140a788dd0ada2f741bf810d063a100a0a7c25b0c6e131c00888e707fe153c25d85750dce1bac2e68675029e1f5c503893f036239b410182e317b21bf41d18572829f153c2ba86df1cea1b9c2e6887f11ca164c27286c1174611745ec83c10f721edc0fc4061899223a403080231696059c46f406184b612ec26388e700c21b8437386df0dd6196c2e68e750cea0654235814f140e24fc52182031cda2f6417184e70ae60b7a0a7c8e703460b4c02e906d0f6e280c0a78ba28347239c27184e519ee06ec501419593ce27444988203069212ec4f1414f8742053a0c5c47b09ca1bdc37c86fb0d6a1adc2e6905d0b9e0d3428941798ab613941578ba682af417435a86cf0d6639d427286c101fe164c1408d08829b04ec0744149801209c20a2c485015104ce12d802a8183093408a408381de030404140a58266328a041c3871ff20cd411f84df014a053427d81e9079a020a060c3870182162c1438458824f0f4c01e40ef8b6200f2072c54519050326004895e8093012406480e481cf15342f884a8815b0cbc24084a6811f0b140ca405d85560b4a022c3cf007901060ab80ac807b00f40208904807b00f42718045121223d4272845b120500f601e805d120200ac4838045121223d445680ad117e08e4441870711a21e8c37b864500ba240401e88ad16ae023a056c557056203ba02ec03d115a0114484855711ea151402e80ad120e16bc80f88bf0562039c077c5950dee196c07740e7829223d2056c045121200f445680ad056222fc47a8b4f021a121400781db063a049a056c03d115a0114484855711ea02b40ab8594815b011436a890880bb0114484803d115a23d446882af0992241c0a284e305a501461018b92808b0104482803d115a23d402280511202151418c858b0b52168c46889070aa2059c0a2888309c60172028c03d0056241c2a180450b46162a022c045007a240401589070abe002444c88f509a2130c00c80ad11de09bc02840ad920611ec01e88ad0ab6083405686490caa197c339852b07c60f940738b571105039e01e88ad041a0a7c14d88d1117e0a9c5a986111d5611ac12482e1037206d42e18cfa815b11ec02088f50d72125424981b7061a039c44140458b0e002444c8041120a00f445688f50046220c25d84cb0992240c47089070ab6335c2ba86e70b9a02b44688d0f1dee0d14477844b14520cac17282eb1c4638f46cf836517f901060bc803d00561334483403d808a00f42d589070082220c0c58909175624046a3808e8317011401e85ab120e0104441800911322e3c0bcc4c71201010647a8045007a16ac483818b121208e402085e902f1062e022803d0eb616942b383d70d220b34221403d84b6241402288f511a200f4101888303ee07ec043811d0d5500f64688261120e241402288f50012097c1d688990316240401e8d471206220c2b584c503f601c4470885508a6021c1fc8bdf161a0bb40c78d4283170984483823b0976132c481885508a615343e08ccd1bb236e45ef812919850116022808f80122262022c0451206023c441802511de156414d88bf041e161c01189010316134448382791d75062e04788830b0e008c480829b117e083c022890308f6009447785590906238201ec8f50a9a00f428b408f811e0984483408f811e0114481854d0aea351c37389010b9a02b42638904815b23d40a48bd8808b0114047c25b11a10116047888305360b6c261890711ea0e1c334804509c624242f482d2811f00242618899120e351c25d8900811710ac21a88dc804712142a2858b011e01c40b3849d0a8a162c004802309920a7c13882110426022c09f8427098e11d41de838b1c9e)))) (q (q (ReplayFast.packedGroup 6 0xac019808d11ed00b601e802d006601da016c06902b2159429a802d0dc6022a016c567007a00cc0ac800b00d2131c08585491156083422684a50aee19c436886df0996193c12488fb1102237c01688ce82b300f4019855f11f9042e01e808d00d300f4019855f11fa00f4019856702a5002e0058159201600f42d48e2b05823114173810a801705642658269007a402c034857108a2002a034c1590b5238ac175803d02e209a403441718b5211d20accff70326054e01588f682a3025434041098f4613041d782af041a19d432685d105c22d4c74f816301d5041e2a984e508f61ae43618f5d0fc612a2073c4e50b1a11ec11d810901ce1c845c182d30dce1f8c36185cd1e7a173c5d1839f01a503e60d6838708b2097c6468d50812b041c08480f90aea041c04a41098af23d3c08385910aea153c2a684c51499041e01e825f020e169c206825b0af2109c0a841078aea15347a7810702a6299a083cf4f020e15e47a7825f0d1d041e47f85791e9e0424292810682a715d42a685791e9e140408488fe829f14bc2a28d9680cf019c0fe414780ce053a08bc0671dbd0036033800c822b019c600411380ce061a088c0671dc103ae033906681cb019c3dd40df80ce40ba069c0670ba503460338f6a819f019c2f940cd80ce3c6200ac0670029030603386f48157019c76440a780ce1bb204fc5f71449017e2c684cd00bd023e0db8b8680bf23ec02f808f00ee09bc017831311fe168c2a18009007a202c3a98159086e0acc71380df117a40f41fe408f8012023c491820311fe0024017831309424174261897c811f00bc189808f013e1aec35e869f0c9a09bc410843701c218241fe409f805e0c4c82e84c31295023e0178313194a23fa02fc26b119d00be47f802f00be008426788fa80bf131c26588e6805f23fc02f802f099628c4046c5a7004500be47f802f00ee008401e88f7011a169c5a6802a811b23fc0ce88f7079e00ac7d38567117a029c0be402f91fe00bc47e405f91fe00bc046808f146a132c017894d1422017c03b8a5b013e26ec1068b9f1afa0a9448a85030c96295a04fc2c5013e2f4c2d38a56813f2534271819e811f01dc04788df0996026e6a388f6811f24f404784cb1291023e47f808d00be00ac49e87770ace086c162803d0b4e107c2068bd304aa097c0478147022616245ca84d702ed017e01780770156017c265894d14b627b40db820f0135017e03b80ab0996017c6a38a0b0406027c52c856303920304529409f93d61f9404f8a0a80bf2524499802b0eee00f40ce820700bd03062d08574815724f450089e1005e28d401082030f8a027c25d8a32813f019c2a685cb0a16145c15484e71d05023647f8077005e237c26588ff011a296c7fb809f04d2217a04fc4a5136d0236046802b137608344a681b7013741542628914811b159c5d7819b129a27b40db820f20aa0afc48a40778012225a017c4d10be900b603382031cda0b8c1df86fc803f0e9c1d5808d003e027c26c802f071a00b2017c3ab074e023400f8077049a04e426a8c6504c200ba03bc3ab074e007c04f813909b2135404d80c11e8e044408a82b7082203342a080cf046601dc2c1814880ef01dc09c838b03f208941c683d1021a02ac13581d8819f033455a80cf0a3a0de40b840cf8b1603362c2858905de3cb2060c0d101a60e340168540813704e42be8417005f3034227402d953e2c0c0f18b08803f04e40168e1f003e034406980cf018e35a466f802f04a2105c08b8d611b3500be593854109ae026a00fc02d1c3e2c9c09c8f471c72007c0178c8d01820fac08a8d691b3608ec1288de91ac2199466f8e0509ae150422c83f0805f00b470f81df005e026e04d8e04805f105c20881391e8e00b459384d703fe05cc68b828b064e35a46cd8d6101d2337a00fc02f005a2c9c09c81df003e026c70284d703ba3194185828506e62ad422985810b15026e0f08dc2803f007c01781391e8e38e464683eb022a35a46cd823b1bd235843328cdf1c0a03ac19381dc805b04e41b6841501ca00b42f7854308a102361d3809b1c52054c675808d1b4a05cc066408d811a04a46f0415383be06040a98c668303079c6e5417382e60dea066ce0b03c2372a04dc3ab074e0334182809a82af12c426940e586da10545d040cd9cbe388c1c68c6103ce371a04fc30506da315204ec25d08bd01de09c8c8680db155c33b406b80ce055a034c5a70aca157c1e7818080cf027403386e100d215d42a6876500d603e4035809d00ce1b842ba854d0eca033401e406b813a019c37085750a9a1d942bc8f4f086a13143eb406980d2019c370809d0f16019c370809d0f4a15d42a7854d0f2a1d94066879880d3019c3708f4f0139019e033875104720024115865b00ee01ac03687831dba0392033c195013e18cc03b806900da1cc401e81ed03d600243c3889f01060f4c2678066832b1cc403480770c6601b40f584c70ed1027e32d863300ee01ac034806d0ef607ac3f387f5032a020c3fc8edd0f5d01de04e809f0aea02743a485510a9601dc0d980091fee1e320d9c0090f0101de04e854d0eca152c2a8874900ee085c3d2847d0f1d01de03b809d013e071a072c1930f19027e3a486e1013e039410e82210012196c0d982228457196c23587448447020c24c87888443027409987e6843b) (q (ReplayFast.packedGroup 6 0x14c08d804f156204ac0948b0d15aa016c0578f0f160a0034587405b953601f41bb8b06809f046c026c54701d100d62a3803500ca3df401b811b01d22ac201ac103160e15141a5835f06aa2c3458482fd1aae0ec406d8ab1006a105408f8ac2808b29dc0af8a78807f3664574401f871e341c5444003807a0f3c2a285430022000c269849f003e2a045468a7b007e2a141a78a8709622a4453e90350bf2187c539868b071a06fc544403f94f62a041c88116803f15142a1800309a6127c008801f007e2bac1ae8ae301420134036403f8a8a150c00184d3093e007c258803f008a02846ab804d07ee042c55840458022000c2a2854309a6127c00f84b1007e0d7457a90351dd2175405d403f961a2cec57e90350bf2187c551868b071a355c59881bf1641007e00880fd020e01fa001c5450a86134c0018045007e127c00f806300ee013c56f8ad516222b0c1d780a6809f014c0278ad115de2b7455f8163075e033406081231c65013e02783af074e2c0459985f9071a2a92027c04f15a62af40b680ea809f058c07580a71581000e04e8045000600fc1da85d904020cb424f85450a86151c04680a5009e04e47848c5101620764558810b1555013e1da85d9093e08042998589009e046c13482d105ae09cc02d828902b613640598ae515ee2c9c1d380ea81670eac0598abf01d62b02059c3ab0812039457c80bf159d029612f824f009d027629685850b3615142a1850309a501160018045007d018e2968543029d011600f85450a862bb456d84d3093e2bfc81a8ee90baa3dec22f8123157617ac566403f803e29e454781630a8a150c269849f14f62a0453e85f901d629cc1d3838d1511007e2a1801e8007150c01f83790006007e2348063026e114a001c00314f62a0c5408045093e29e40b08a7d0bf203ac539838d15120e9c5474003807e0de404e803f008a127c00f80630b121614177852d0a660954796811b016a000c7bd85d50bb63ba4309903515fe2b4c579816f1e25000e5828ad515e2000c56140638a8602cc23483d908960ecc180404f8a860c04228401f8a8e0294074803f0a860294228841508a611a4008809d084e14b4027835116122c5456c8ab7165a058416e812902aa053c00f8146809f00fc2a180a508a210541ff845308d2011424f852d029e013c58e8b1315ae2c8c57a81610756018a027c4e30b12161417785450a8e0e2c1c88d8f03f6013a052c139007d027601f854715c20de4008812515ca0d44571838b07222b9c54b83a502962afc0528aab013a046c09b846302c22b4204ec54308a611a404e8ad0829715142a3816b0a46118c27c8aaa824b0de42a18add00ee2afc6ca8123023636c456840778a8604e4733403f808a131403b8045093e004407e803f151a01fe5868b2b06a22c841c88aa30bf22bf201fc011020e2a045418a8700b20d3c542838b07222a2453983a5007e079c03f816f151d041e00885890a860d741ab8b1d16120e440fd8a9f03ce05ec08d812481fb29ec572835715d501de2a2836f002201dc53d8aeb06ba2b8c17e83b100d901de022836f096201dc0088045093e151407e8a8115e20d7481a8b071dd20e4417e83b10baa2a6c0cc8ab081fb0114008849f0a8a03f406d833f07ee042c1d8810706ba045e53e85f914e5042e55685f90001041e57a85f9153903f61c6852f09b502ee21b8f7a80ef0114258849f161a2c6459d8afd206a17e479e8aa3071a2cc41d480d31671005e5428a8714f6005c53e40458a8a150c02284d2808f01dc542804714f502d608d813d027229d45568ab31b2a2a9a050c54506ce3ee204dce2100c902362a2854306de055a042c15f022101de01d803915c501b61fb8aaa80d700f42c2847480bb29f454384a315210046042801111c90086157820d045a191433782e1055e194437b8ea901fa130422e81168023008400885f511d50046008806d0042002413089588023026c03b88e300ba11ec15880110aa6239c2df80890dee015c1a083f300d501b601084cd011a026c158820d0022154c47384e50b7e01b437b86f90c8a196c3298b531eaa2f4412380bb034e0594039409b802221fc45d8021053606ea046c0a11151022e23d84e51fae13cc37c86fb020e1adc31385cf0d3635d2008c58d0116017447384e5011a026c01080110e0e022c4cc80a184c20082008c08d0116163401080111afa083c130898a8137067c008408d80122252045c08b00ee238c0048021171209ac4b5408b804205e40dc40858986008202ec4cd004323a403b80850142096c04588e900ee021405080090042239c47188eb112a232c45d80e70e5a01740e988e4811701dc47188e90012237c11c824b10fd021603b88e311d200ac03b88e9010a00f443f814b11bd021604a86e10012238c19c889480ef131c01e84850976086446f4027804e00f2025c009005b220404d8896804f00b401988f7004e012c04a86e1001200cc034c89706722202027c881112e233c47b819f11f5012e015803311ee00b6263803311f6009c2d38033001600b40ce8575119e14544404015861e0052013c0330b4e01a400580272006075c01680950dd619d46ac8571009605fc0c8804f05c2211a025c3d50169009e034840d188a00941659003096e107c0eb8331010a0e6401382ff009500666d1801880d3) (ReplayFast.packedGroup 6 0x5c01a8037000a00e409c8b348073000400180010b0a148400b8035006e0014296853106b6007c0d081390839007e5908415003d00de296853115921a1c180801103420d6c56240358002133c01a400d801a1a5201ac017000a00042c285210a86046401a8a77151a11440c4844a806b00442c285431b2611442258475026e2b241aa8ac6802f001400085850a42150c2678011002e046401b8d9308a216142a18034806f005c00084cf000a16142a18a8d08a200d6225813f08e9007e58e8b1f06aa2a1200bc001099e12fc07883011e46161429081a10725001621380488007133c0084001807a0004002813f00061802002c003007e0044000803d0b0a1872000c00300d6000c2a3800100b6000c0008afb002e00fc2a285430a8e2ba4030823b03b1000601f8011098a00d400285110006005c029803f0a8600e403285d500022c045778061047605241748b1b001a2cf2000c001008a15142a18547204e03540a18810800301942ee86410a8a150c2a3804d003e0004555902701aa2e0c40840018a86018411d814905b608140ef81e10a8a150c2a381d900022abc05784d900f5007e03285d70bc63eb2002c01f0a86151c44f8003002e00fc01a85450b12161401d804705b6096c13482ef04120634152863d041a3ce479e8d5d00ca001401b81c5045e156c321864f048e3dfc0748aa8808f00d4001803f002e007c01d85430a8e227c0238f2d047601845748ad1009e288c426809501c21c3a027c547113e08ec03080530022151408986c905ba013c0138cef091229ba027c5430b0a20540968a6908ee10f45278a6107ba00cc2058a70808f000c01f801f002236d401e401f802e00fc01a801f05b609a4104863d1e7235740328037009a2aaa022c54701d22ab200fc17f0006005c01f8011006a131400f87590073151c01b8039029a2aaa00fc5450a86151c0ef803b008a29b44a9801e808b151c44f8545004e05446a386e10dd6285c53786450cea06ac8098061179e386a01dcafb15ba35742ef869b078d007e2a18547113e1514536801f0076019404d85d5011e3ba423f81c4807700dc01d8da8803f15142a18a6d0a8e227c23d8f5d011e1af44e5864d04be21cc1184017802e29d400f813b008d007e00b804d14e9005e2a38045113e29f402b8003151600fc027842700ba21cc013806300da0e8400b865702de034200bc04f003e00fc00b801080db01142a3889f00ba21cc0138063009e109c00f803f0022090400bc371002d018e070887480bb013c09f8046809f000c024c6010079011e01f804500062a2c53e805714f2044c5474045803e000c1c9803f002200d40018a8b0a222a442c485850a86151c26c8a7f14f607cc0f08045008e2a1c1b88a8d0d620fdc23b814d14e9011e022801f00060e6401a8a8b0a222a4426c8a7f14f607842c481f30a8e011c760880114e9011e00f8a8505e6000c545839f008a0e6401a85111522136453f8a7b03c216240f9804714fa06a402b8547009e29d45f88049016e031c2aa8110809f151c4004045803e011c53e803f002200d40018a8b0a222a4426c8a7f03522a1402b804506e204f409f8139150e29d453c8a77073e0bcc05c8084808b097c01a80031516144454884d914fe29ec0f0858903e615142c28543151a0fdc53a813b08ee2544015894e803f000c53e8057151600fc008837706d62a34543839f003e0114027838f15122a342a383f719fe29d478b8c990092053406680c70aa901165468a7b14fa00d4001852d0b1216142a1853103f629cc0f38d390d621aa43f18477047604bc6d9401f807e00441b5801f00ba29f4543800315160e7c1bb8045071e13645a38a7f00c61a5c1e040639e4216f2022c00315160e7c5468a7d00ae00fc54482f700c60fdc0498a751e2e04ec09880450199018e546804f88022a3a00fc03f00220dac5438a7d14f6069401a81c50bf2189c5398683003d00fe01a85450a860d2c01f8a7d009e2a1453d84d3034a127c0e285f90c3e29cc3458d57071e2a1c0c18a88809f000c01f8a8b069a2a1c2a285430696134c2588a910746127c1ac8a8d14fa29ec03b80eb14ee05b4547403f8696000c2a285430a8e00fc57d804f163e35e41a88b351652134c24f807715d22b2481a8ee90baa3dec08d811f00b703a455c404f800600fc1a5804f16520d5c59a85450a86000c269849f009e2ca457d803515d240d42fc86271dd22a8434185d5071e3dec597811b05ee0e9422883ff0675013e0018afb006a0bf46ab8da115422ba424f85f8807f0d2c01a835b06aa00fc57a8af71aae068454c8add1e0e2c0201fc03506be0d6c1a580030a8a150c269804f007e2b8c57582fd1aae068403b83b1152e2bbc5768abf15560e8c0b68522809f127c1aa835f06b60d2c81a861f1e7a3ba476885e30baa3dec0278d0b164212c403b8b25158a0e8c06f8b22809f046c2a28547085e0b542e0804f156e2a7c08f838f158e2c9c7a3839d165a034c58a404f8236151c2a282d51aae036c0008aa3082a047c54a4035800615142a18b0b15022bc401a85d51dd2013c1a584d31a0a2b7a027c04f0006151c0748585027a04ec23b803c809f2ac40018b0b150200440278011007a0fdc2238b0c809f2ac402785430a8e2054013815d0e220d242628810809f00d42eb85e30baa))) (q (q (ReplayFast.packedGroup 6 0x1de01184fc80eb16b400540718af6002a037c02311a901b601188cc80d7008c46b406980460b42033c0231095017e011884c80bb008c4b9405b804625d2029c02312e101460118976809b008c417404b8046267a024c5830015011e0118938808b09bc0054041804617fc621403f89360122006c00b004610fc2b085ad001a037201bc261001500ce268800a80531324005402384d6002a00ec033003a2f940118e3c803b00740148bea806738dc5f180251c6100c6261800a805f1334005402d841a155c09a402b86ea1be2008c353002100a61a88010804f0d54008402586ae0042011c35d0021007e21b8010803b0d3c008401b86be004200cc4310021003e1958010801b0f9c00f400b807a00ac00d800f007e009c01280450016008c11c801d00820aac006803700590036015801b001e00f411c801d0082003401f80230556006400484bd0396020412f8028804f00f4007802700b5003e01e802b008a343c007823d0049003e0078019008a002c01881b7003600ac00e8041001a096c0178022801f0064022800b008e00c40158083004a00f412d8023040606dc019801b1dee0e1c04c800f009600441e78ea108520e54186809700f20f7c0f781cb0a4e0242025c2f503d2138c334802c808f00ac0418025003201140058031036e006c01e800d00a60144011401980120062022c4c7004a12ec022401b807a00ac019801a808b143c01e802b00660512000c0012065002e005890e8063002c445402d80162452015c00b11f900a600580d4804f002c1e4402580162462011c00b11b1007600588c68037002c48e401980162282007c00b11e5003645a800b8036002c0118b4b02ce007a005c00b001e203c00e801b0032003c2a580f501862302005c00b00190076013800f1221002e12f800a8037007c013801b090a131c022401b8036003612f800f115e09a4006401b801e006c21c880e803700640078009204e009c36d88f71222203c2a58eb7110a22bc07a8ba90dce230429485cd010615fc486830d04b63a8407688d280330024007889b004e002425d84c7090a02a444b40139dee007a007c02b04be004c248800f01ae007a007c00f0032009c03a803d002600ac2b8811d003a0754198802500360e1c00f4025804a043c0fd80470e563a14043805c803715c4007802b0026006400e81cb004e0ef404a86e70b9a1244228801b03f6134c33484e30a26041200dc3bd00320e440098011003600ac04a86e70b9a1b84322800f03be12442b884d3093e19a425884e303ee076c28981ab1d36071200ec1f5071a04042704019801e01c400c803d0efe050425a40198266006c113800f0186004c2b8803d07a616c402d820b08a211ba009c01304be00aa009c013007a0f3c007802b012a1b8435a8645003608b42938493061a0e4c7aa80c3070e22f2009c00f0922133c01e80190052009c00d82270056025436f8e7502ba1c44073854b1022007402f803f07b61c242448229023a030c2e28013038622f200ec3cf00dd006e007801b042a007a00dc0090e76002444f802b001e047400e801b0d56225a00ec095003a1b9c2e68031010e225c1c38e45072a14ec1de8cb120d500766878896801f04cc01e802d00120a8c01580950dc21ad42488027003e016c1c3804b061a124c23c800f01521abc2b5801d035e1314026404b8c1e0312016c03d004e00b4248804a805b3bdc034802d0056086c00f80f900cd00b603480090056025437083390436124444f802d01f2228c073889c80d300ac04a86e102ea020c03440678056223444380e7111101960db81a280c7018401e400b8996002a030c033003d0006000839a80bf00040e6405d80020fba02dc0011d9d014e00082b4809f0004167404d8002063a024c0010195011e0008ab4807f00042c7400b801600fc00f8485004e011625d80a8807f131c005c02b00160034457400b8022098c01f8269005610d400580450dc219148138eab115d011675b8dce807f098c015889a805f080c1f6401f803e00bc47e403b855e19140e8402f84de00bc40540398626004200fc02f1016097c00f88cf02a6131c01388ff115623ec15784ff097623e2017c02f00720792017c009112e00ec01c802f171e22040e480f5018622f201dc8fd007213440084039807223f40e480090876225c0708ebb0a5215fc1868313021a23da01cc01f119e130c47c84c911ee017c47f84cd04c223ec455818b050100de0b4808a806b0004713401f84b6007c13588fc803f00040a9800b11fe152c01e88ab089a0ad432e86f9117a34ec0da81cb09c633da006c23b0056234c006823b0056009c488400d847600ac2a8800d001215d436f86eb1cea042444d40178cd61ab406780df00ae090a006c03d055e13fc2a88c9d02fe12d411d802b121900160b180aa80073d4c01e40018002049c0068035002e29dc0028a8d082a2a1c5458001003e2a141a68002803f00140068a8d002e29dc09c8a8b151e0e84000850f0a8a0ddc2178f4707862a0c34a8a7d02de019a006c035002e001400085850a42143c2a28053006e00e401d800306960d541ad801f085e06845968f4707422c5400683c280772cd420a8b2900062cdc1d585450b0a150c1a5835108a62c7c23a842f1e8e0adc57d8b170476034c79e87e315d100e600085850a42) (ReplayFast.packedGroup 5 0xdc00088af007a00fc024803b17fd003600580330052000400680631221003601c800d001f0384071852900e500360318045102d002e0178033006e0114000801f00160034007803920ba1af43268063055a20ea007c029008a2194030886c801b00cc00f8029006e01142c68553000600340338077106a2e9c1818015043d00360018553007211ec82e80ff0d6600440d8400b806e0114000805f106e219c030887502ba004a000c0330002011400f8802800300642c68049002e002c01b802f006201040348e17001a000449282031309000600580190b1a00dc020804900d22fac02288030062005c038803300063f5c72686ff000219d400e82e10046185a006c00b0032163401b8041009201a46ee8dbd034a2fac018802f00e200cc0ef85bb0c2a3d0477481c500063934000801b039e06140ea8e008017002c0228802801700bc01e8031006e00642c68033004a0324005800d001d00960188037002e006401f803510ee22740bc888e8033096401e40178052014c01e807500c2014400b802f00b60124018805d16a203fa00bc02900a600cc01c4015855e000c04486c100ae069437b86f90c8a194c35b8eab13fa010c05c81bd002a1854056805480270abc75586431cea193c3d184c113fa000c1d7816d002e13b2007c989130a25ec001800f01f600ac7eb400b81920abc02d40059d56190c3278e7513fa13043d180f7075e0452001c0370006139401788b280070024002800309ca00bc02d40058026000c0048045100600cc15784e5005e25ec01e80fb0032003c1ba867105c205fc0248024800713ac2728553041a000c23d806d009201c400582af004e015c00289fd01e20164016866f0db20f6c2038421009d002e024806d000611ec106823b09ca154c2c684e300fa2dec36c86430ca200bc023800b048e01ec07880c31d5601a406c812080fb000c106807280f70114017805e80e70fd41f982110459002e15280470506002a036cb89000700a427184e5121a03bc001402d85c200b416f4059976600b4823404f80da0abc10684e5009e0b7c3378645045a00bc02280e110b5013e036855309ca13ac1578b89004e015c00289fd038211ec106802d05c22ecc337816d0c8a196c36c822d017a00bc4a180c300e627a2016c15f015500162e886530dfe19c42cb82e1000a0b7a013c47b041a0abc2a9802d048a07c40b186550ca61b0c33884ab05be0164055402580ea11ca00dc025004e006c0088be4804b2fa471d80251c8d0106020845700a1009e5f580271c7900fe03a803c8047008c01f8c9880470b5411a804e8017008c04f4007800e002a03cc023032d)) (q (ReplayFast.packedGroup 3 0x1c48b876111620084002400b800600c40374003805200dc0228001009200cc017800b001a003c00189c301c200e403280e9199a32b41098cbc8007003c006800b005e00cc014800100d60834001801101c22ffc350803900e60ff2008ca6f00c22992001c0030145003e006802f008a204a006c033005200dc0228001001a000c0078011009a20d40cf800700790046007800d000616340198029006e0114000801100ce01dc10f8179002a0c0a008c58d006e011401c8b8901e6001c03c400f801600cc00080110072003a008c00d000600fc0248029006e000401e801100962ffc32485cd16a2144a008c00d0052) (ReplayFast.packedGroup 1 0xcc0048029000200c4001890a8003002c0018001005e00f40188037008a00e44088da91226000c40880610002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26842 : (runProg 6 (evenMask 217) (s26842,get4 s26842 0) p26842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116 h117
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26842 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4734 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1175 71),(R Z5590 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,(R Z6869 u68 68),Z2194,Z2194⟩,⟨Z3430,Z7656,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z4929 u14 14) u45 45) u78 78),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1475,(R (R Z5986 u68 68) u88 88),Z1475,Z1475⟩,⟨(R u57 Z2521 57),(R Z7050 u111 111),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3649⟩,⟨⟨Z515,(R (R (R Z5036 u14 14) u48 48) u78 78),Z515,Z515⟩,⟨(R u65 Z1694 65),(R Z6446 u83 83),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2860,(R Z7188 u82 82),Z2860,Z2860⟩,Z3895⟩,⟨⟨Z764,(R Z5401 u48 48),Z764,Z764⟩,⟨(R u102 Z1899 102),(R Z6755 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u92 Z3116 92),(R Z7416 u83 83),(R u92 Z3116 92),(R u92 Z3116 92)⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4776 u45 45),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1279 121),Z5646,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u111 111),Z6894,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3501,(R Z7713 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4950 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u126 Z1544 126),Z6082,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2629,(R Z7083 u82 82),Z2629,Z2629⟩,Z3715⟩,⟨⟨Z550,Z5194,Z550,Z550⟩,⟨Z1765,Z6614,Z1765,Z1765⟩,⟨(R (R Z2928 u88 88) u118 118),(R Z7223 u83 83),(R (R Z2928 u88 88) u118 118),(R (R Z2928 u88 88) u118 118)⟩,(R Z4018 u45 45)⟩,⟨⟨(R Z810 u78 78),Z5438,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u7 Z1986 7),(R (R Z6782 u68 68) u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z7471 u111 111),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩,Z4359⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4819 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1361,Z5700,Z1361,Z1361⟩,⟨Z2275,Z6942,Z2275,Z2275⟩,⟨Z3550,Z7782,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4973 u14 14) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1588,(R Z6182 u83 83),Z1588,Z1588⟩,⟨(R u116 Z2700 116),Z7110,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3787⟩,⟨⟨(R Z594 u68 68),(R Z5278 u48 48),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨Z1813,(R Z6714 u68 68),Z1813,Z1813⟩,⟨(R (R u121 Z2964 121) u125 125),Z7274,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4063 u14 14) u78 78)⟩,⟨⟨Z932,(R Z5493 u48 48),Z932,Z932⟩,⟨(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R Z6810 u68 68) u83 83),(R (R (R Z2052 u8 8) u38 38) u48 48),(R (R (R Z2052 u8 8) u38 38) u48 48)⟩,⟨Z3322,(R Z7542 u82 82),Z3322,Z3322⟩,Z4462⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4878 u45 45),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5835 u45 45),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2424 u45 45) u48 48),Z7018,(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩,⟨Z3596,Z7823,Z3596,Z3596⟩⟩,⟨⟨(R u42 Z456 42),(R (R (R Z4995 u14 14) u48 48) u78 78),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6366 u82 82),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7153,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3859⟩,⟨⟨(R u7 Z713 7),Z5326,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1839 u52 52),(R (R Z6735 u68 68) u83 83),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z3047 121),Z7364,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4101 u14 14) u78 78)⟩,⟨⟨Z1077,(R Z5524 u45 45),Z1077,Z1077⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R (R Z6836 u68 68) u88 88) u111 111),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3372,(R Z7606 u83 83),Z3372,Z3372⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4739 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5623,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2207,(R (R Z6875 u68 68) u111 111),Z2207,Z2207⟩,⟨Z3446,Z7673,Z3446,Z3446⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4934 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1487,(R Z6006 u68 68),Z1487,Z1487⟩,⟨(R u121 Z2547 121),Z7062,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3661⟩,⟨⟨Z529,(R (R (R Z5041 u14 14) u48 48) u78 78),Z529,Z529⟩,⟨(R u65 Z1701 65),(R Z6506 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2866 117),Z7195,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3939⟩,⟨⟨(R (R Z783 u8 8) u48 48),Z5416,(R (R Z783 u8 8) u48 48),(R (R Z783 u8 8) u48 48)⟩,⟨(R u117 Z1914 117),(R Z6759 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z3206 126),Z7428,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1296,(R Z5673 u48 48),Z1296,Z1296⟩,⟨(R u42 Z2244 42),(R Z6898 u111 111),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3517,(R Z7719 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4954 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1556,Z6110,Z1556,Z1556⟩,⟨(R Z2635 u52 52),(R Z7089 u82 82),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3752⟩,⟨⟨Z557,Z5209,Z557,Z557⟩,⟨Z1771,Z6634,Z1771,Z1771⟩,⟨(R u57 Z2947 57),(R Z7241 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4038⟩,⟨⟨(R u1 Z823 1),Z5445,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),(R Z6787 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3294 126),Z7479,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4391 u45 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4831 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1365 u28 28),Z5707,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2287,(R Z6964 u83 83),Z2287,Z2287⟩,⟨Z3568,(R Z7788 u111 111),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4978 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1595,Z6214,Z1595,Z1595⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7122 u88 88),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3824⟩,⟨⟨(R Z625 u45 45),(R Z5286 u45 45),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1817,(R Z6719 u68 68),Z1817,Z1817⟩,⟨Z3018,Z7279,Z3018,Z3018⟩,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨(R Z943 u23 23),Z5502,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u102 Z2057 102),(R (R (R Z6815 u68 68) u83 83) u111 111),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3328,(R Z7552 u82 82),Z3328,Z3328⟩,Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4887 u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5850 u48 48),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2498,(R Z7024 u111 111),Z2498,Z2498⟩,⟨Z3611,(R Z7843 u111 111),Z3611,Z3611⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z5000 u14 14) u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u92 Z1638 92),(R Z6382 u82 82),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2833,Z7158,Z2833,Z2833⟩,Z3863⟩,⟨⟨(R u7 Z720 7),Z5339,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1846,(R Z6740 u68 68),Z1846,Z1846⟩,⟨(R u121 Z3058 121),Z7377,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4111 u14 14) u78 78)⟩,⟨⟨(R Z1097 u30 30),Z5556,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2123 121),(R Z6851 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3382,(R Z7612 u83 83),Z3382,Z3382⟩,(R Z4639 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4746 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1248 57),(R Z5630 u45 45),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z6885,Z2219,Z2219⟩,⟨Z3471,(R Z7682 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4938 u14 14) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1497 u125 125),(R Z6026 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2560,(R Z7071 u88 88),Z2560,Z2560⟩,Z3668⟩,⟨⟨Z540,(R (R Z5046 u14 14) u78 78),Z540,Z540⟩,⟨(R u42 Z1720 42),(R Z6530 u88 88),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2888,(R Z7199 u111 111),Z2888,Z2888⟩,Z3967⟩,⟨⟨Z802,Z5425,Z802,Z802⟩,⟨(R u102 Z1963 102),(R Z6764 u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3231,Z7457,Z3231,Z3231⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4804,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5680 u45 45) u48 48),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2251,Z6911,Z2251,Z2251⟩,⟨Z3524,Z7769,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4961 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1566,(R Z6126 u88 88),Z1566,Z1566⟩,⟨(R u116 Z2645 116),(R Z7095 u83 83),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3763⟩,⟨⟨(R u92 Z575 92),Z5223,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1782,Z6658,Z1782,Z1782⟩,⟨(R u121 Z2952 121),Z7261,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R u65 Z856 65),Z5476,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),(R (R Z6794 u68 68) u82 82),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3304 126),(R (R Z7495 u82 82) u83 83),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4402⟩⟩,⟨⟨⟨Z88,Z4837,Z88,Z88⟩,⟨(R u92 Z1377 92),Z5816,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2292 u106 106),Z6976,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3574,Z7798,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4984 u14 14) u48 48) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1601,(R Z6294 u82 82),Z1601,Z1601⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7139,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3828⟩,⟨⟨(R Z646 u78 78),(R Z5296 u48 48),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1822,(R Z6725 u68 68),Z1822,Z1822⟩,⟨(R u57 Z3022 57),(R Z7294 u83 83),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4091 u14 14) u45 45) u78 78)⟩,⟨⟨(R (R Z1047 u23 23) u53 53),Z5509,(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨(R u102 Z2069 102),(R Z6823 u68 68),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3339,(R (R Z7561 u82 82) u111 111),Z3339,Z3339⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4897,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 Z1443 92),Z5872,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7040 u83 83),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3616⟩,⟨⟨Z493,(R (R Z5024 u14 14) u78 78),Z493,Z493⟩,⟨Z1659,(R (R Z6406 u83 83) u88 88),Z1659,Z1659⟩,⟨(R Z2850 u23 23),Z7163,(R Z2850 u23 23),(R Z2850 u23 23)⟩,Z3875⟩,⟨⟨(R u71 Z733 71),Z5346,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u116 Z1852 116),(R Z6744 u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3071,(R Z7392 u111 111),Z3071,Z3071⟩,(R (R Z4119 u14 14) u78 78)⟩,⟨⟨Z1110,(R Z5570 u48 48),Z1110,Z1110⟩,⟨(R Z2131 u106 106),(R Z6857 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3388,(R Z7618 u83 83),Z3388,Z3388⟩,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4769,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1271 121),Z5641,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z6889,Z2230,Z2230⟩,⟨Z3491,(R Z7705 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4945 u14 14) u48 48) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1533 126),(R Z6050 u83 83),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7078,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3691⟩,⟨⟨Z545,(R (R Z5054 u14 14) u78 78),Z545,Z545⟩,⟨(R u102 Z1750 102),Z6586,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 Z2909 116),(R Z7211 u82 82),(R u116 Z2909 116),(R u116 Z2909 116)⟩,Z3984⟩,⟨⟨(R Z806 u78 78),Z5431,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z6774 u68 68),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨Z3255,(R Z7465 u111 111),Z3255,Z3255⟩,(R Z4343 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1339 u82 82),(R Z5690 u48 48),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u42 Z2258 42),(R Z6933 u83 83),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3545,Z7776,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4966 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1581,Z6150,Z1581,Z1581⟩,⟨(R Z2665 u83 83),(R Z7101 u83 83),(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z3780⟩,⟨⟨(R u92 Z582 92),Z5244,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1790,(R Z6690 u111 111),Z1790,Z1790⟩,⟨(R u121 Z2957 121),Z7267,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4059 u14 14) u78 78)⟩,⟨⟨Z884,(R Z5485 u45 45),Z884,Z884⟩,⟨(R u71 Z2019 71),(R (R Z6800 u68 68) u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,(R (R Z7518 u82 82) u88 88),Z3317,Z3317⟩,Z4423⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4848,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5823 u45 45),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7005,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3589,(R Z7809 u111 111),Z3589,Z3589⟩⟩,⟨⟨Z440,(R (R Z4989 u14 14) u78 78),Z440,Z440⟩,⟨Z1605,Z6322,Z1605,Z1605⟩,⟨(R u117 Z2761 117),Z7147,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3835⟩,⟨⟨Z651,Z5315,Z651,Z651⟩,⟨Z1829,(R Z6731 u68 68),Z1829,Z1829⟩,⟨(R u57 Z3032 57),(R Z7326 u83 83),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4095 u14 14) u48 48) u78 78)⟩,⟨⟨(R u117 Z1058 117),Z5518,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2081,(R (R Z6832 u68 68) u88 88),Z2081,Z2081⟩,⟨Z3353,(R (R Z7584 u83 83) u88 88),Z3353,Z3353⟩,(R Z4594 u48 48)⟩⟩,⟨⟨⟨Z247,(R (R Z4922 u14 14) u78 78),Z247,Z247⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5970 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,Z7046,Z2507,Z2507⟩,Z3642⟩,⟨⟨Z500,(R (R (R Z5031 u14 14) u45 45) u78 78),Z500,Z500⟩,⟨(R u1 Z1674 1),(R Z6426 u83 83),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2854 117),Z7179,(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z3883⟩,⟨⟨(R u71 Z745 71),Z5362,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1861 116),(R Z6749 u68 68),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7406 u82 82),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4230⟩,⟨⟨(R (R Z1127 u82 82) u118 118),Z5580,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u42 Z2151 42),(R Z6863 u68 68),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3424,(R (R Z7624 u83 83) u111 111),Z3424,Z3424⟩,Z4691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4735 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1197,Z5593,Z1197,Z1197⟩,⟨Z2196,(R Z6870 u68 68),Z2196,Z2196⟩,⟨Z3441,Z7661,Z3441,Z3441⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4930 u14 14) u48 48) u78 78),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1476,(R Z5994 u68 68),Z1476,Z1476⟩,⟨(R u121 Z2535 121),Z7052,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩,⟨⟨Z519,(R (R (R Z5037 u14 14) u48 48) u78 78),Z519,Z519⟩,⟨(R u65 Z1695 65),Z6466,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2862 117),(R Z7191 u88 88),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R (R Z3899 u14 14) u78 78)⟩,⟨⟨(R (R Z779 u8 8) u14 14),(R Z5402 u48 48),(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z6756 u68 68),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u116 (R u92 Z3117 92) 116),(R Z7417 u83 83),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩,Z4259⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4777 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1280 121),Z5650,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2240 u111 111),Z6895,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3503,(R Z7714 u88 88),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4951 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1547 u78 78),Z6086,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2632,(R (R Z7084 u82 82) u88 88),Z2632,Z2632⟩,Z3719⟩,⟨⟨Z551,(R Z5200 u45 45),Z551,Z551⟩,⟨Z1766,(R Z6618 u111 111),Z1766,Z1766⟩,⟨(R u57 Z2939 57),(R (R Z7224 u83 83) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4022 u48 48)⟩,⟨⟨Z811,Z5440,Z811,Z811⟩,⟨(R u7 Z1987 7),(R Z6784 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3291 126),Z7474,(R u126 Z3291 126),(R u126 Z3291 126)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1362 u28 28),Z5701,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2277,(R Z6943 u111 111),Z2277,Z2277⟩,⟨Z3563,Z7783,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4974 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1589,(R Z6190 u88 88),Z1589,Z1589⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7112,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3789⟩,⟨⟨Z599,Z5282,Z599,Z599⟩,⟨Z1814,(R Z6715 u68 68),Z1814,Z1814⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7275 u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4066 u14 14) u78 78)⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5496,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R (R (R Z2054 u8 8) u38 38) u48 48),(R (R Z6811 u68 68) u83 83),(R (R (R Z2054 u8 8) u38 38) u48 48),(R (R (R Z2054 u8 8) u38 38) u48 48)⟩,⟨Z3323,(R Z7546 u82 82),Z3323,Z3323⟩,Z4478⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4882 u45 45),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5837 u45 45),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2426 u48 48),(R Z7019 u111 111),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3608,(R Z7827 u111 111),Z3608,Z3608⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4996 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6370 u82 82),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2825,Z7154,Z2825,Z2825⟩,Z3860⟩,⟨⟨(R u7 Z714 7),Z5327,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1843 u52 52),(R Z6736 u68 68),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z3055 121),Z7366,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4102 u14 14) u78 78)⟩,⟨⟨Z1079,Z5527,Z1079,Z1079⟩,⟨(R u57 Z2097 57),(R Z6848 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3373,(R Z7607 u83 83),Z3373,Z3373⟩,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4743 u14 14) u45 45) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1235,(R Z5626 u45 45),Z1235,Z1235⟩,⟨Z2212,(R (R Z6878 u68 68) u111 111),Z2212,Z2212⟩,⟨Z3447,Z7674,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4935 u14 14) u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1490,(R Z6010 u68 68),Z1490,Z1490⟩,⟨(R u121 Z2548 121),Z7064,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3663⟩,⟨⟨Z531,(R (R Z5042 u14 14) u78 78),Z531,Z531⟩,⟨Z1706,(R Z6514 u88 88),Z1706,Z1706⟩,⟨Z2868,Z7196,Z2868,Z2868⟩,(R Z3947 u48 48)⟩,⟨⟨Z791,Z5419,Z791,Z791⟩,⟨(R u102 Z1951 102),(R Z6760 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R Z7438 u88 88),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5677,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2245 42),Z6900,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3519,(R (R Z7720 u88 88) u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4958 u14 14) u45 45) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1557,(R Z6114 u82 82),Z1557,Z1557⟩,⟨(R Z2637 u52 52),(R Z7090 u82 82),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3754⟩,⟨⟨Z561,(R Z5214 u45 45),Z561,Z561⟩,⟨Z1773,Z6638,Z1773,Z1773⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7242 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4042⟩,⟨⟨(R u1 Z825 1),Z5451,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1995 7),(R Z6788 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3301 126),(R Z7480 u111 111),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R Z4393 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1366 u28 28),(R Z5800 u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2289 u106 106),(R Z6965 u83 83),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3569,(R Z7791 u111 111),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4979 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1597,Z6218,Z1597,Z1597⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7123 u88 88),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3825⟩,⟨⟨Z638,(R Z5287 u45 45),Z638,Z638⟩,⟨Z1818,(R (R Z6720 u68 68) u88 88),Z1818,Z1818⟩,⟨(R u57 Z3019 57),Z7283,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨Z1023,Z5506,Z1023,Z1023⟩,⟨(R u102 Z2058 102),(R (R Z6818 u68 68) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3333,(R Z7553 u82 82),Z3333,Z3333⟩,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4888 u48 48),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5852 u48 48),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2499,(R Z7031 u111 111),Z2499,Z2499⟩,Z3613⟩,⟨⟨(R Z490 u106 106),(R (R Z5001 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u92 Z1644 92),(R Z6386 u82 82),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2842,Z7159,Z2842,Z2842⟩,Z3864⟩,⟨⟨(R u7 Z722 7),Z5340,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1847 116),(R Z6741 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z3059 121),Z7379,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5560 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R Z6852 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3384,(R Z7613 u83 83),Z3384,Z3384⟩,(R Z4665 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4748 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1250 57),(R Z5636 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2223,Z6886,Z2223,Z2223⟩,⟨Z3472,(R Z7698 u88 88),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4939 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1498 u125 125),Z6030,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7074,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3670⟩,⟨⟨Z541,(R (R Z5048 u14 14) u78 78),Z541,Z541⟩,⟨(R u42 Z1726 42),Z6570,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7208 u82 82),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3971⟩,⟨⟨Z803,Z5426,Z803,Z803⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z6771 u68 68),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7461,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4334⟩⟩,⟨⟨⟨Z35,(R Z4806 u48 48),Z35,Z35⟩,⟨(R u92 Z1315 92),(R Z5682 u45 45),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2252,Z6912,Z2252,Z2252⟩,⟨Z3528,Z7770,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4963 u14 14) u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1569,Z6134,Z1569,Z1569⟩,⟨(R u116 Z2647 116),(R (R Z7096 u83 83) u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3775⟩,⟨⟨Z576,(R Z5227 u45 45),Z576,Z576⟩,⟨Z1787,Z6670,Z1787,Z1787⟩,⟨(R u121 Z2953 121),(R Z7262 u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4056 u14 14) u78 78)⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z5479,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u71 Z2010 71),(R (R (R Z6795 u68 68) u82 82) u88 88),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3305 126),(R (R Z7497 u82 82) u83 83),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4409⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1386,(R (R Z5817 u45 45) u48 48),Z1386,Z1386⟩,⟨(R Z2294 u106 106),(R Z6985 u88 88),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3575,Z7799,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4985 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1602,(R Z6298 u83 83),Z1602,Z1602⟩,⟨(R u116 Z2713 116),Z7141,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3829⟩,⟨⟨(R Z647 u78 78),Z5310,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1823,(R Z6726 u68 68),Z1823,Z1823⟩,⟨(R u57 Z3029 57),Z7301,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4092 u14 14) u45 45) u78 78)⟩,⟨⟨(R (R Z1049 u23 23) u53 53),(R Z5514 u48 48),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R u102 Z2070 102),(R Z6824 u68 68),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3341,(R Z7572 u83 83),Z3341,Z3341⟩,Z4509⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4901,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1447,(R Z5954 u68 68),Z1447,Z1447⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7042 u88 88),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3617⟩,⟨⟨Z496,(R (R Z5027 u14 14) u78 78),Z496,Z496⟩,⟨(R u1 Z1663 1),(R Z6414 u83 83),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2851 u23 23) u53 53),(R Z7164 u111 111),(R (R Z2851 u23 23) u53 53),(R (R Z2851 u23 23) u53 53)⟩,Z3880⟩,⟨⟨(R u71 Z736 71),Z5347,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1855,(R (R Z6745 u68 68) u111 111),Z1855,Z1855⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7398 u82 82) u83 83),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4206⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5571 u48 48),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z6858 u68 68),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3390,(R Z7619 u83 83),Z3390,Z3390⟩,Z4682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4771,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1274 121),Z5642,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2235,(R Z6890 u88 88),Z2235,Z2235⟩,⟨Z3495,(R Z7706 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4946 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 Z1535 126),(R Z6058 u88 88),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2589 116),(R Z7079 u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3696⟩,⟨⟨Z546,(R (R Z5055 u14 14) u78 78),Z546,Z546⟩,⟨(R u102 Z1751 102),Z6598,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2910 116),(R (R Z7212 u82 82) u111 111),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z3998⟩,⟨⟨(R Z807 u78 78),(R Z5435 u45 45),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1977,(R Z6775 u68 68),Z1977,Z1977⟩,⟨(R (R Z3258 u111 111) u125 125),Z7468,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩,Z4349⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4812,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,(R Z5691 u48 48),Z1341,Z1341⟩,⟨Z2262,Z6939,Z2262,Z2262⟩,⟨Z3546,Z7777,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4967 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1582,(R Z6158 u111 111),Z1582,Z1582⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7102 u83 83),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3782⟩,⟨⟨(R u92 Z584 92),Z5246,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1791,Z6698,Z1791,Z1791⟩,⟨(R u121 Z2961 121),Z7268,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4060 u14 14) u78 78)⟩,⟨⟨(R Z885 u20 20),(R Z5486 u45 45),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u71 Z2022 71),(R (R Z6802 u68 68) u82 82),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R Z7533 u82 82),Z3318,Z3318⟩,Z4434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5826 u45 45),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2347 u111 111) u125 125),Z7012,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3591,(R Z7812 u111 111),Z3591,Z3591⟩⟩,⟨⟨(R u42 Z444 42),(R (R Z4990 u14 14) u78 78),(R u42 Z444 42),(R u42 Z444 42)⟩,⟨Z1606,(R Z6338 u111 111),Z1606,Z1606⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7149 u111 111),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3839⟩,⟨⟨Z705,(R Z5319 u45 45),Z705,Z705⟩,⟨Z1831,(R Z6732 u68 68),Z1831,Z1831⟩,⟨(R u57 Z3033 57),Z7337,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4096 u14 14) u48 48) u78 78)⟩,⟨⟨(R u117 Z1067 117),Z5519,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,(R (R Z6833 u68 68) u88 88),Z2083,Z2083⟩,⟨Z3355,(R Z7599 u83 83),Z3355,Z3355⟩,Z4598⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4923 u14 14) u78 78),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5974 u68 68) u82 82),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7047,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨Z503,(R (R (R Z5033 u14 14) u45 45) u78 78),Z503,Z503⟩,⟨(R u1 Z1675 1),(R Z6430 u83 83),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2855 117),Z7182,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z3884⟩,⟨⟨(R u71 Z748 71),Z5387,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1866 u68 68),(R (R Z6750 u68 68) u82 82),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u116 (R u92 Z3106 92) 116),(R Z7407 u82 82),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,Z4231⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5585,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6864 u68 68),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3425,(R (R Z7627 u83 83) u111 111),Z3425,Z3425⟩,Z4698⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4737 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5595,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2198,(R (R Z6871 u68 68) u111 111),Z2198,Z2198⟩,⟨Z3443,Z7667,Z3443,Z3443⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4931 u14 14) u78 78),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1478,(R Z5998 u68 68),Z1478,Z1478⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7055 u83 83),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3656⟩,⟨⟨Z522,(R (R (R Z5039 u14 14) u48 48) u78 78),Z522,Z522⟩,⟨(R u65 Z1698 65),(R Z6498 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2864 117),Z7193,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3915⟩,⟨⟨(R (R (R Z780 u8 8) u14 14) u48 48),Z5409,(R (R (R Z780 u8 8) u14 14) u48 48),(R (R (R Z780 u8 8) u14 14) u48 48)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6757 u68 68),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u126 Z3200 126),(R Z7418 u83 83),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4779,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1282,Z5651,Z1282,Z1282⟩,⟨(R Z2241 u111 111),Z6896,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3505,(R (R Z7715 u88 88) u111 111),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4952 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1553,Z6098,Z1553,Z1553⟩,⟨Z2633,(R Z7087 u82 82),Z2633,Z2633⟩,Z3722⟩,⟨⟨Z553,Z5203,Z553,Z553⟩,⟨Z1768,Z6626,Z1768,Z1768⟩,⟨(R u57 Z2941 57),Z7232,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4026⟩,⟨⟨(R u1 Z814 1),Z5441,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),(R Z6785 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3292 126),Z7475,(R u126 Z3292 126),(R u126 Z3292 126)⟩,Z4367⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1363 u28 28),Z5705,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2285,(R Z6953 u82 82),Z2285,Z2285⟩,⟨Z3564,(R Z7784 u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4976 u14 14) u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1592,Z6202,Z1592,Z1592⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7114,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3822⟩,⟨⟨(R Z620 u14 14),Z5283,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1815,(R Z6716 u68 68),Z1815,Z1815⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7277,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5498,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R (R Z2055 u8 8) u48 48),(R (R Z6812 u68 68) u83 83),(R (R Z2055 u8 8) u48 48),(R (R Z2055 u8 8) u48 48)⟩,⟨Z3325,(R Z7547 u82 82),Z3325,Z3325⟩,(R Z4481 u45 45)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4883 u48 48),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5840 u48 48),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2427 u45 45),Z7022,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3609,Z7829,Z3609,Z3609⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4997 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 Z1633 92),(R Z6374 u82 82),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2830,(R Z7155 u111 111),Z2830,Z2830⟩,Z3861⟩,⟨⟨(R u7 Z716 7),(R Z5333 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1844 u52 52),(R (R Z6737 u68 68) u88 88),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z3056 121),(R Z7367 u111 111),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R Z4103 u14 14) u78 78)⟩,⟨⟨Z1082,Z5530,Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R Z6849 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3375,(R Z7608 u83 83),Z3375,Z3375⟩,(R Z4625 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4744 u14 14) u48 48) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z1239 57),(R Z5627 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,(R Z6880 u68 68),Z2213,Z2213⟩,⟨Z3469,(R Z7675 u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4936 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1495 u125 125),(R Z6014 u68 68),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7068 u82 82),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3665⟩,⟨⟨Z535,(R (R Z5044 u14 14) u78 78),Z535,Z535⟩,⟨Z1712,(R Z6518 u88 88),Z1712,Z1712⟩,⟨Z2876,Z7197,Z2876,Z2876⟩,Z3955⟩,⟨⟨Z794,(R Z5423 u45 45),Z794,Z794⟩,⟨(R u102 Z1954 102),(R (R Z6761 u68 68) u111 111),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3211,(R Z7440 u88 88),Z3211,Z3211⟩,Z4311⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5678,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2246 42),Z6902,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3521,(R (R Z7727 u88 88) u111 111),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4959 u14 14) u48 48) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1559,(R Z6118 u83 83),Z1559,Z1559⟩,⟨(R u116 Z2642 116),(R Z7091 u82 82),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3756⟩,⟨⟨Z564,Z5221,Z564,Z564⟩,⟨Z1777,(R Z6642 u111 111),Z1777,Z1777⟩,⟨(R u121 Z2949 121),(R Z7244 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4046⟩,⟨⟨(R u1 Z827 1),Z5452,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1996 7),(R Z6789 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3302 126),(R Z7483 u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4395 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1370 92),Z5810,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2290 u106 106),(R Z6967 u83 83),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3570,Z7793,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4982 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1598,(R Z6222 u111 111),Z1598,Z1598⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7124 u88 88),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3826⟩,⟨⟨Z641,(R Z5290 u45 45),Z641,Z641⟩,⟨Z1819,(R Z6723 u68 68),Z1819,Z1819⟩,⟨(R u57 Z3020 57),(R Z7287 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4086 u14 14) u78 78)⟩,⟨⟨(R Z1044 u23 23),Z5507,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u102 Z2059 102),(R Z6821 u68 68),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3335,(R (R Z7554 u82 82) u111 111),Z3335,Z3335⟩,Z4502⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4893,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 Z1439 92),Z5860,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2500,Z7038,Z2500,Z2500⟩,Z3614⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z5021 u14 14) u45 45) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u92 Z1651 92),(R (R Z6390 u82 82) u111 111),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R (R Z2848 u23 23) u53 53),(R Z7160 u111 111),(R (R Z2848 u23 23) u53 53),(R (R Z2848 u23 23) u53 53)⟩,Z3866⟩,⟨⟨(R u7 Z723 7),(R Z5344 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1849,(R Z6742 u68 68),Z1849,Z1849⟩,⟨(R u121 Z3060 121),Z7383,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5564 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R (R Z6853 u68 68) u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,(R Z7614 u83 83),Z3385,Z3385⟩,(R Z4666 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4749 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1268 121),(R Z5637 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,(R Z6887 u82 82),Z2224,Z2224⟩,⟨Z3488,(R Z7699 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4940 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1499 u125 125),Z6034,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7075,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3689⟩,⟨⟨Z543,(R (R Z5049 u14 14) u78 78),Z543,Z543⟩,⟨(R u102 Z1739 102),Z6574,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7209 u82 82),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨Z804,Z5428,Z804,Z804⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z6772 u68 68),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7463,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4335⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4807,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1317 92),(R Z5685 u45 45),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u42 Z2256 42),Z6913,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3531,Z7771,Z3531,Z3531⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z4964 u14 14) u78 78),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨(R Z1574 u23 23),Z6138,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2651,(R Z7099 u83 83),Z2651,Z2651⟩,Z3776⟩,⟨⟨(R u92 Z578 92),Z5234,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1788,Z6674,Z1788,Z1788⟩,⟨(R u121 Z2955 121),Z7265,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4057 u14 14) u78 78)⟩,⟨⟨Z873,(R (R Z5481 u45 45) u48 48),Z873,Z873⟩,⟨(R u71 Z2013 71),(R (R Z6797 u68 68) u82 82),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),(R Z7506 u82 82),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4411⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4842 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1393 u83 83),(R (R Z5818 u45 45) u48 48),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6986 u88 88),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3577,(R Z7800 u111 111),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4986 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1603,(R Z6306 u88 88),Z1603,Z1603⟩,⟨(R u117 Z2757 117),Z7145,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3830⟩,⟨⟨(R Z649 u78 78),Z5313,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1825,(R Z6727 u68 68),Z1825,Z1825⟩,⟨(R u57 Z3030 57),Z7303,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4093 u14 14) u48 48) u78 78)⟩,⟨⟨(R u117 Z1053 117),Z5515,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z2071 102),(R (R Z6830 u68 68) u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3351,(R (R Z7581 u83 83) u88 88),Z3351,Z3351⟩,Z4510⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4902,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1461,(R Z5958 u68 68),Z1461,Z1461⟩,⟨(R (R Z2504 u110 110) u111 111),Z7044,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3619⟩,⟨⟨Z497,(R (R (R (R Z5029 u14 14) u45 45) u48 48) u78 78),Z497,Z497⟩,⟨(R u1 Z1666 1),(R Z6418 u83 83),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2852 117),(R Z7167 u111 111),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z3881⟩,⟨⟨(R u71 Z739 71),Z5349,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 Z1856 116),(R Z6747 u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7404 u82 82),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4218⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5576,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6859 u68 68),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3413,(R (R Z7620 u83 83) u111 111),Z3413,Z3413⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4772,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1276 121),Z5644,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2236 u111 111),Z6892,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3498,(R Z7708 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4947 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1539 126),Z6070,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2611 u82 82) u118 118),Z7081,(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,Z3708⟩,⟨⟨Z547,(R (R Z5056 u14 14) u78 78),Z547,Z547⟩,⟨(R u102 Z1757 102),Z6602,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2912,(R Z7220 u83 83),Z2912,Z2912⟩,Z4002⟩,⟨⟨(R Z808 u78 78),(R Z5436 u48 48),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u7 Z1981 7),(R (R Z6779 u68 68) u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3259 u125 125),Z7469,(R Z3259 u125 125),(R Z3259 u125 125)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4813,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1355,(R Z5692 u48 48),Z1355,Z1355⟩,⟨Z2273,Z6940,Z2273,Z2273⟩,⟨Z3547,Z7778,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4971 u14 14) u45 45) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1583,Z6174,Z1583,Z1583⟩,⟨(R u116 Z2697 116),(R Z7103 u83 83),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3783⟩,⟨⟨(R u92 Z588 92),(R Z5250 u45 45),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1799,(R Z6706 u111 111),Z1799,Z1799⟩,⟨(R u121 Z2962 121),Z7272,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4061 u14 14) u78 78)⟩,⟨⟨(R Z887 u20 20),(R Z5487 u45 45),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2030,(R (R (R Z6807 u68 68) u83 83) u88 88),Z2030,Z2030⟩,⟨Z3319,(R Z7535 u82 82),Z3319,Z3319⟩,Z4457⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 Z1427 92),(R Z5827 u45 45),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2418,Z7016,Z2418,Z2418⟩,⟨Z3593,Z7818,Z3593,Z3593⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4993 u14 14) u78 78),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1614,(R (R Z6350 u82 82) u83 83),Z1614,Z1614⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7151,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3854⟩,⟨⟨(R u7 Z707 7),(R Z5320 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1833,(R Z6733 u68 68),Z1833,Z1833⟩,⟨(R u57 Z3034 57),(R Z7347 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4098 u14 14) u78 78)⟩,⟨⟨Z1070,Z5520,Z1070,Z1070⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6834 u68 68) u88 88),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3357,(R Z7601 u83 83),Z3357,Z3357⟩,Z4602⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R (R Z4924 u14 14) u78 78),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5978 u68 68) u83 83),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),Z7048,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3645⟩,⟨⟨Z512,(R (R (R Z5034 u14 14) u45 45) u78 78),Z512,Z512⟩,⟨(R u65 Z1689 65),(R Z6434 u83 83),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2856,Z7184,Z2856,Z2856⟩,Z3885⟩,⟨⟨(R Z754 u111 111),(R Z5392 u45 45),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R (R Z1895 u38 38) u45 45) u53 53),(R (R Z6751 u68 68) u83 83),(R (R (R Z1895 u38 38) u45 45) u53 53),(R (R (R Z1895 u38 38) u45 45) u53 53)⟩,⟨(R u92 Z3107 92),(R (R Z7412 u83 83) u88 88),(R u92 Z3107 92),(R u92 Z3107 92)⟩,Z4234⟩,⟨⟨(R u71 Z1169 71),Z5586,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6865 u68 68),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3427,(R Z7637 u88 88),Z3427,Z3427⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4738 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5597,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2202,(R Z6874 u68 68),Z2202,Z2202⟩,⟨Z3445,Z7669,Z3445,Z3445⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4932 u14 14) u78 78),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1481,(R Z6002 u68 68),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7057 u88 88),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3658⟩,⟨⟨Z525,(R (R (R Z5040 u14 14) u48 48) u78 78),Z525,Z525⟩,⟨(R u65 Z1700 65),(R Z6502 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2865 117),Z7194,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3923⟩,⟨⟨(R (R (R Z782 u8 8) u14 14) u48 48),Z5415,(R (R (R Z782 u8 8) u14 14) u48 48),(R (R (R Z782 u8 8) u14 14) u48 48)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6758 u68 68),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u126 Z3203 126),(R Z7419 u83 83),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4283 u45 45)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4781,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1288,Z5652,Z1288,Z1288⟩,⟨Z2242,Z6897,Z2242,Z2242⟩,⟨Z3506,(R Z7718 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4953 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1554,Z6102,Z1554,Z1554⟩,⟨(R Z2634 u52 52),(R Z7088 u82 82),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3750⟩,⟨⟨Z555,Z5208,Z555,Z555⟩,⟨Z1770,Z6630,Z1770,Z1770⟩,⟨(R u57 Z2946 57),Z7234,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4030⟩,⟨⟨(R u1 Z817 1),Z5442,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),(R Z6786 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3293 126),(R Z7476 u111 111),(R u126 Z3293 126),(R u126 Z3293 126)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1364 u28 28),Z5706,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2286,(R Z6955 u82 82),Z2286,Z2286⟩,⟨Z3566,Z7787,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4977 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1594,Z6206,Z1594,Z1594⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7120 u88 88),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3823⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5285 u45 45) u48 48),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1816,(R (R Z6717 u68 68) u82 82),Z1816,Z1816⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7278,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4070 u14 14) u78 78)⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z5500,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R (R (R Z2056 u8 8) u38 38) u48 48),(R (R Z6814 u68 68) u83 83),(R (R (R Z2056 u8 8) u38 38) u48 48),(R (R (R Z2056 u8 8) u38 38) u48 48)⟩,⟨Z3326,(R Z7548 u82 82),Z3326,Z3326⟩,(R Z4486 u48 48)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4886 u48 48),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5846 u48 48),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2497,Z7023,Z2497,Z2497⟩,⟨Z3610,(R Z7837 u111 111),Z3610,Z3610⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4999 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1635,(R Z6378 u82 82),Z1635,Z1635⟩,⟨Z2831,Z7157,Z2831,Z2831⟩,Z3862⟩,⟨⟨(R u7 Z719 7),Z5337,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1845,(R Z6739 u68 68),Z1845,Z1845⟩,⟨(R u121 Z3057 121),Z7370,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4110 u14 14) u78 78)⟩,⟨⟨Z1088,Z5531,Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R Z6850 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3378,(R (R Z7609 u83 83) u111 111),Z3378,Z3378⟩,(R Z4627 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4745 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1242 57),(R Z5629 u45 45),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2217,Z6884,Z2217,Z2217⟩,⟨Z3470,Z7677,Z3470,Z3470⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R Z4937 u14 14) u78 78),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R Z1496 u125 125),(R (R Z6018 u68 68) u111 111),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7069 u83 83),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3666⟩,⟨⟨Z538,(R (R Z5045 u14 14) u78 78),Z538,Z538⟩,⟨(R u42 Z1714 42),(R (R Z6522 u88 88) u111 111),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2878,Z7198,Z2878,Z2878⟩,Z3963⟩,⟨⟨Z801,(R Z5424 u48 48),Z801,Z801⟩,⟨(R u102 Z1957 102),(R Z6763 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3230,Z7455,Z3230,Z3230⟩,Z4315⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4800,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5679,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2250,Z6910,Z2250,Z2250⟩,⟨Z3522,(R Z7729 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4960 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1560,Z6122,Z1560,Z1560⟩,⟨(R u116 Z2644 116),(R (R Z7092 u82 82) u111 111),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3757⟩,⟨⟨Z573,Z5222,Z573,Z573⟩,⟨Z1779,Z6654,Z1779,Z1779⟩,⟨(R u121 Z2951 121),Z7259,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4054 u14 14) u78 78)⟩,⟨⟨(R u65 Z854 65),Z5453,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),(R (R Z6790 u68 68) u111 111),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3303 126),(R (R Z7494 u82 82) u83 83),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4399⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4836,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u92 Z1373 92),Z5814,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2291 u106 106),(R (R Z6968 u83 83) u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3572,Z7797,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4983 u14 14) u45 45) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1600,(R Z6242 u83 83),Z1600,Z1600⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7138,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3827⟩,⟨⟨Z644,(R Z5292 u48 48),Z644,Z644⟩,⟨Z1820,(R Z6724 u68 68),Z1820,Z1820⟩,⟨(R u57 Z3021 57),Z7289,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R (R Z4090 u14 14) u45 45) u78 78)⟩,⟨⟨(R (R Z1046 u23 23) u53 53),Z5508,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u102 Z2067 102),(R Z6822 u68 68),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3337,(R Z7557 u82 82),Z3337,Z3337⟩,Z4504⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4895,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5861,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7039 u82 82),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3615⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z5022 u14 14) u48 48) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1656 u88 88),(R Z6398 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2849 u23 23) u53 53),Z7162,(R (R Z2849 u23 23) u53 53),(R (R Z2849 u23 23) u53 53)⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R Z5345 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u116 Z1850 116),(R Z6743 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z3069,Z7384,Z3069,Z3069⟩,(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5565 u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z6856 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R (R Z7615 u83 83) u111 111),Z3386,Z3386⟩,(R Z4667 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4750 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1270 121),Z5640,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,(R Z6888 u83 83),Z2225,Z2225⟩,⟨Z3489,(R Z7701 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4944 u14 14) u45 45) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1530 126),(R Z6046 u82 82),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7076,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3690⟩,⟨⟨Z544,(R (R Z5050 u14 14) u78 78),Z544,Z544⟩,⟨(R u102 Z1744 102),Z6582,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7210 u82 82),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z3982⟩,⟨⟨(R Z805 u78 78),Z5429,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6773 u68 68),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7464,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4341 u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4810,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1326 92),(R Z5686 u45 45),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u42 Z2257 42),Z6926,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3534,Z7772,Z3534,Z3534⟩⟩,⟨⟨Z387,(R (R Z4965 u14 14) u78 78),Z387,Z387⟩,⟨(R Z1577 u23 23),Z6142,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2656,(R Z7100 u83 83),Z2656,Z2656⟩,Z3778⟩,⟨⟨Z579,Z5242,Z579,Z579⟩,⟨Z1789,(R Z6678 u111 111),Z1789,Z1789⟩,⟨(R u121 Z2956 121),Z7266,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4058 u14 14) u78 78)⟩,⟨⟨Z882,(R Z5482 u45 45),Z882,Z882⟩,⟨(R u71 Z2016 71),(R (R Z6798 u68 68) u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3315,(R (R Z7516 u82 82) u88 88),Z3315,Z3315⟩,Z4421⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4847,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 Z1421 92),(R (R Z5821 u45 45) u48 48),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7003,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3579,Z7808,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4988 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1604,Z6318,Z1604,Z1604⟩,⟨(R u117 Z2758 117),Z7146,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3833⟩,⟨⟨(R Z650 u78 78),Z5314,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1827,(R (R Z6728 u68 68) u111 111),Z1827,Z1827⟩,⟨(R u57 Z3031 57),(R Z7314 u82 82),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4094 u14 14) u48 48) u78 78)⟩,⟨⟨(R u117 Z1056 117),Z5516,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z2072 102),(R (R Z6831 u68 68) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3352,(R (R Z7582 u83 83) u88 88),Z3352,Z3352⟩,Z4511⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4921 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1464,(R Z5962 u68 68),Z1464,Z1464⟩,⟨(R Z2506 u110 110),Z7045,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3620⟩,⟨⟨Z499,(R (R (R Z5030 u14 14) u45 45) u78 78),Z499,Z499⟩,⟨(R u1 Z1672 1),(R Z6422 u83 83),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2853 117),Z7173,(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z3882⟩,⟨⟨(R u71 Z742 71),Z5351,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1858 116),(R Z6748 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7405 u82 82),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4224 u45 45)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z5578,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z6860 u68 68) u111 111),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3422,(R Z7623 u83 83),Z3422,Z3422⟩,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4775,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1277 121),Z5645,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2237 u111 111),Z6893,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3500,(R Z7712 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4949 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1541 126),Z6074,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R (R Z7082 u82 82) u83 83),Z2613,Z2613⟩,Z3713⟩,⟨⟨Z548,Z5193,Z548,Z548⟩,⟨(R Z1762 u106 106),Z6610,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2921 116),(R Z7221 u83 83),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4014⟩,⟨⟨Z809,Z5437,Z809,Z809⟩,⟨(R u7 Z1984 7),(R (R Z6780 u68 68) u83 83),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3260 u111 111) u125 125),Z7470,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩,Z4357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,Z5697,Z1358,Z1358⟩,⟨Z2274,Z6941,Z2274,Z2274⟩,⟨Z3548,(R Z7779 u111 111),Z3548,Z3548⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4972 u14 14) u48 48) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1586,(R Z6178 u82 82),Z1586,Z1586⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7107 u88 88),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3784⟩,⟨⟨(R u92 Z591 92),Z5257,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨Z1805,(R Z6713 u68 68),Z1805,Z1805⟩,⟨(R u121 Z2963 121),Z7273,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4062 u14 14) u78 78)⟩,⟨⟨(R Z888 u20 20),(R Z5492 u48 48),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2036,(R (R Z6809 u68 68) u83 83),Z2036,Z2036⟩,⟨Z3321,(R Z7540 u82 82),Z3321,Z3321⟩,Z4459⟩⟩,⟨⟨⟨Z156,(R Z4877 u45 45),Z156,Z156⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5831 u45 45),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R (R Z2423 u45 45) u48 48),Z7017,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3594,Z7819,Z3594,Z3594⟩⟩,⟨⟨(R u42 Z455 42),(R (R (R Z4994 u14 14) u45 45) u78 78),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6358 u82 82) u88 88),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7152,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3858⟩,⟨⟨(R u7 Z710 7),Z5324,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1836,(R (R Z6734 u68 68) u82 82),Z1836,Z1836⟩,⟨(R u121 Z3045 121),(R Z7349 u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4099 u14 14) u78 78)⟩,⟨⟨Z1076,Z5523,Z1076,Z1076⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6835 u68 68) u88 88),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3359,(R Z7605 u83 83),Z3359,Z3359⟩,Z4610⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4925 u14 14) u78 78),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5982 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2516 57),Z7049,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3647⟩,⟨⟨Z514,(R (R (R Z5035 u14 14) u45 45) u78 78),Z514,Z514⟩,⟨(R u65 Z1692 65),(R (R Z6438 u83 83) u111 111),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2859,(R Z7185 u111 111),Z2859,Z2859⟩,Z3886⟩,⟨⟨Z758,(R Z5395 u45 45),Z758,Z758⟩,⟨(R (R Z1897 u45 45) u53 53),(R (R Z6753 u68 68) u88 88),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u116 (R u92 Z3115 92) 116),(R Z7415 u83 83),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩,Z4246⟩,⟨⟨(R u71 Z1171 71),Z5589,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2189,(R (R Z6866 u68 68) u111 111),Z2189,Z2189⟩,⟨Z3428,Z7654,Z3428,Z3428⟩,Z4722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26842 ok26842)
