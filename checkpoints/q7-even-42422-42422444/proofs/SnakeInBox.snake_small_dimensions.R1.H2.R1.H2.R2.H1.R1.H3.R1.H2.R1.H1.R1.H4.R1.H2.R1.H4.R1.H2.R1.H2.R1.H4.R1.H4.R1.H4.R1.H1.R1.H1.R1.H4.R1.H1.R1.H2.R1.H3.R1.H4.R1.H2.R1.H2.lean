import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s36162 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 7674728330355460833316) (lf 155653)) (node (lf 123705863954589) (lf 1008906378532012056) (lf 123705863954589) (lf 123705863954589)) (node (lf 843847) (lf 9150566945342316298294) (lf 843847) (lf 843847)) (node (lf 15503777959) (lf 6494001586253917896712) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 126452897726475) (lf 909835988728627270) (lf 1663115)) (node (lf 1515687) (lf 7822230220953321111580) (lf 1515687) (lf 1515687)) (node (lf 13893198023) (lf 9150611997831264501844) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994799) (lf 6493929530858903093260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5570207763) (lf 864790088797028359) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 7084369473998944649260) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856315781190) (lf 1103473177297993736) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 16577781943) (lf 7305703368091958116372) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573015638421438472) (lf 1035951068658057312) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1466523) (lf 8043645206227906461748) (lf 1466523) (lf 1466523)) (node (lf 1144037465621479582) (lf 1103512765085892696) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244315) (lf 7969930271034297679894) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3359079) (lf 909828290939273254) (lf 1597579)) (node (lf 2886000675) (lf 981901273039798296) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061658427460) (lf 8043735284817523802176) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 61030076604459) (lf 7231916385199915925512) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 126452897726488) (lf 8781541999571487998020) (lf 647185)) (node (lf 11745468587) (lf 7822284264148849655836) (lf 11745468587) (lf 11745468587)) (node (lf 132506252353743) (lf 9371954915616207143002) (lf 132506252353743) (lf 132506252353743)) (node (lf 1657386792661942320) (lf 828753600296828940) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 29139004497941) (lf 1144013270459334708) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686353) (lf 9150449846254446313516) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332377) (lf 1103500665357533196) (lf 53332287332377) (lf 53332287332377)) (node (lf 210015244632158) (lf 8191246162823429537812) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 15944730714125) (lf 1080990361923141643) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114341551) (lf 8265123228703135580212) (lf 17114341551) (lf 17114341551)) (node (lf 123710025113761) (lf 5534689829625983565832) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 7674737332057157451802) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 8191147095726255112234) (lf 9463472261)) (node (lf 55528894341157) (lf 1053965465221333016) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314768067) (lf 8634085138372831739968) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 7969876220142187741192) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 1035913683047514123) (lf 8781650087062056714310) (lf 1433735)) (node (lf 3288702989) (lf 8412697168098940895260) (lf 3288702989) (lf 3288702989)) (node (lf 14295916739) (lf 9150612004428334268512) (lf 14295916739) (lf 14295916739)) (node (lf 1666396739890462770) (lf 7453376395475658784780) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283269) (lf 954868683179196480) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740181) (lf 8412724198492798189612) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909905995) (lf 1103490771363348516) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 7305649325995941199894) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 864776894657298456) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 9150611980239078457396) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 6124994647185017716744) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 7969786161343779700768) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1237127) (lf 3506553) (lf 7305793455477668479024) (lf 1237127)) (node (lf 125906229502117) (lf 1144046255204073496) (lf 125906229502117) (lf 125906229502117)) (node (lf 129756332327052) (lf 9372062987713613070400) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129856897071) (lf 5682263784414951669772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436219409) (lf 981879282806915079) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 9150638988642703196188) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 9150666049822886068324) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 828747003763834900) (lf 2023543) (lf 2023543))) (node (node (lf 100065692762246) (lf 1008922873824018516) (lf 100065692762246) (lf 100065692762246)) (node (lf 101717107859607) (lf 9150638997438796218412) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338139) (lf 134703463465030) (lf 6510338139) (lf 6510338139)) (node (lf 3260687) (lf 882806692101259286) (lf 3260687) (lf 3260687))) (node (node (lf 1318945) (lf 1035922479140667416) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 8486367065097252634678) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 828750301493461000) (lf 15906676901) (lf 15906676901)) (node (lf 3244363) (lf 7969885240535582031904) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 7969885242734605287460) (lf 286739)) (node (lf 123708011454621) (lf 1080963973643681816) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457663250566) (lf 8634103147273783115830) (lf 126457663250566) (lf 126457663250566)) (node (lf 9076870067985174806694) (lf 7674593206973476683784) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887652990688889487364) (lf 85770966892568) (lf 1071965575314260038) (lf 9887652990688889487364)) (node (lf 12416491657) (lf 8486313007608072929308) (lf 12416491657) (lf 12416491657)) (node (lf 16040714439) (lf 9150621005030519259220) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 7674521151578461880332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422773267) (lf 954862082686615563) (lf 3422773267) (lf 3422773267)) (node (lf 132503030849709) (lf 8412535047308448284716) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288981) (lf 1103489669972656136) (lf 6510288981) (lf 6510288981)) (node (lf 25233924214) (lf 891813891221798932) (lf 25233924214) (lf 25233924214))) (node (node (lf 10404368998033136959498) (lf 1080987064931844192) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 532525) (lf 8633941016587685855284) (lf 532525) (lf 532525)) (node (lf 1843297) (lf 5903588682303826657288) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 6051252716781923729434) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 1053958868151468056) (lf 11476967587) (lf 11476967587)) (node (lf 58829174300739) (lf 8634031095177303195712) (lf 58829174300739) (lf 58829174300739)) (node (lf 1630363545428901930) (lf 7969786148149640167432) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 385055) (lf 136348502523928) (lf 8781587035567761784900) (lf 385055)) (node (lf 11745452195) (lf 8486367050803601473564) (lf 11745452195) (lf 11745452195)) (node (lf 132506252353681) (lf 9150612001129799385178) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194321) (lf 7453250294686092181516) (lf 16175194321) (lf 16175194321))) (node (node (lf 46732801187861) (lf 954863182198259719) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 8412670155297269645356) (lf 3691421747) (lf 3691421747)) (node (lf 8120967257) (lf 1103500665894404116) (lf 8120967257) (lf 8120967257)) (node (lf 17114718431) (lf 7305604289999667413014) (lf 17114718431) (lf 17114718431))) (node (node (lf 1946329101) (lf 1144040758250029158) (lf 1946329101) (lf 1946329101)) (node (lf 2089143) (lf 8855419039062914973748) (lf 2089143) (lf 2089143)) (node (lf 123709957996704) (lf 6493920521460625080328) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326247) (lf 7305649331493499338784) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 972878685991010346) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 1035953265466703896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027415693) (lf 8486529200181396406336) (lf 14027415693) (lf 14027415693)) (node (lf 15906726061) (lf 7969885227341442498568) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 1116978477548142603) (lf 8781623070961850581072) (lf 1695919)) (node (lf 95119232770189) (lf 9150566931048665137180) (lf 95119232770189) (lf 95119232770189)) (node (lf 981901281160872082) (lf 9371981940512506298464) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007219) (lf 7969903243938975268876) (lf 2007219) (lf 2007219))) (node (node (lf 954862087049461892) (lf 981890277923356683) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296319124) (lf 9150593961442522431532) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1558297154224209946) (lf 1103489671985922086) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 7231871356900223533078) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 1035913683047514136) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 9150620987438333214772) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 891813892027105312) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1677795333) (lf 3416479) (lf 7453376415266868084784) (lf 1677795333)) (node (lf 56628540203047) (lf 7084324429206577840156) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 8634058127770183745620) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332567834670) (lf 6272559594774731063308) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14026940557) (lf 1026915282100977708) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 9372062967922403770396) (lf 7449468967) (lf 7449468967)) (node (lf 1098995421161226388) (lf 9150639029324633423974) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147447) (lf 7305631310497920057364) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 1080980467862077524) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 9372062976718496792620) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 1103490773510832196) (lf 8523620447) (lf 8523620447)) (node (lf 3195157) (lf 972878684648833046) (lf 3195157) (lf 3195157))) (node (node (lf 53328528793625) (lf 1144008871808172056) (lf 53328528793625) (lf 53328528793625)) (node (lf 55531042021443) (lf 9371810780636921724982) (lf 55531042021443) (lf 55531042021443)) (node (lf 56631493189671) (lf 7969714090555602108424) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 7969930276531855818784) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 8191291207615796346916) (lf 1204357)) (node (lf 1008911880453079196) (lf 981890277923356696) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4765294601) (lf 8634112154473037873206) (lf 4765294601) (lf 4765294601)) (node (lf 1974503) (lf 6494019600652427411464) (lf 1974503) (lf 1974503))) (node (node (lf 10537279629) (lf 98965375057944) (lf 999913478834339920) (lf 10537279629)) (node (lf 1450121) (lf 9371756723147742019612) (lf 1450121) (lf 1450121)) (node (lf 7583965263) (lf 9371999948313946046548) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762365821102) (lf 7305604284502109274124) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161191059) (lf 1035926877187244043) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 9371765739143089799212) (lf 12953460909) (lf 12953460909)) (node (lf 794713) (lf 1103500665089097736) (lf 794713) (lf 794713)) (node (lf 16711884985) (lf 1071957876316946452) (lf 16711884985) (lf 16711884985))) (node (node (lf 14698127515) (lf 1144037459110920203) (lf 14698127515) (lf 14698127515)) (node (lf 368669) (lf 8043735278220454035508) (lf 368669) (lf 368669)) (node (lf 53332287299617) (lf 6493884492663606050824) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244321) (lf 828753601236353050) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483101701) (lf 3506539) (lf 8191237165519779430438) (lf 2483101701)) (node (lf 12013854883) (lf 1008926169741606936) (lf 12013854883) (lf 12013854883)) (node (lf 12175328513094792527882) (lf 8265123235300205346880) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130307900334251) (lf 909828288926007304) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1187979) (lf 774704900767711243) (lf 7969903275824812474438) (lf 1187979)) (node (lf 1417261) (lf 9371810766343270563868) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 9150639022727563657306) (lf 6107603027) (lf 6107603027)) (node (lf 16174948529) (lf 7969786150348663422988) (lf 16174948529) (lf 16174948529))) (node (node (lf 83418980840614172431630340) (lf 1008906378532012043) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170915) (lf 9150539918246993887276) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930389) (lf 1103496267982045206) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 7231844335302459260950) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 1117021358502264843) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114259615) (lf 8486511179185817124916) (lf 17114259615) (lf 17114259615)) (node (lf 6913040483) (lf 7453151213295266594824) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 7305658338692754096160) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3506547) (lf 7969885246033140170794) (lf 13221666949)) (node (lf 12148056227) (lf 1144039658134208536) (lf 12148056227) (lf 12148056227)) (node (lf 15906513093) (lf 9371972915721065496640) (lf 15906513093) (lf 15906513093)) (node (lf 1941733) (lf 7969903241739952013320) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 810742500255236140) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 8634085118581622439964) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522516036) (lf 9372026976508780085344) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859795) (lf 6051207677487115059220) (lf 1859795) (lf 1859795))) (node (node (lf 30238247673875) (lf 1035933474257109003) (lf 30238247673875) (lf 30238247673875)) (node (lf 30239992635415) (lf 8855464070661142249516) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 1103496269324222506) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 6494019608349008805910) (lf 3195149) (lf 3195149))) (node (node (lf 1319071) (lf 1144000075715018776) (lf 1319071) (lf 1319071)) (node (lf 13624713411) (lf 9371999930721760002100) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 8191029983444245594120) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 1071957877122252832) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3441023) (lf 7969930285327948841008) (lf 1138699)) (node (lf 10847144912193109417990) (lf 8412490002516081475612) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731147) (lf 8412724220483030745172) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735787) (lf 7305577262904345001996) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879587985) (lf 1053936879865249836) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 8043591158634331406380) (lf 16040468655) (lf 16040468655)) (node (lf 5973270551) (lf 9372063008604333998182) (lf 5973270551) (lf 5973270551)) (node (lf 974951) (lf 828752501322055700) (lf 974951) (lf 974951))) (node (node (lf 48929945346057) (lf 1026940568519524363) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184567) (lf 8264961099116549947444) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862875) (lf 1103492972668338246) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 7674728322658879438870) (lf 3227927) (lf 3227927))) (node (node (lf 53328528744465) (lf 1008905279020367896) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295802051) (lf 8486457137089800208438) (lf 14295802051) (lf 14295802051)) (node (lf 13208400242012121219110) (lf 6272631650169745866760) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 7305658340891777351716) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 828759099599880230) (lf 1335431)) (node (lf 1335331) (lf 1053947873035026456) (lf 1335331) (lf 1335331)) (node (lf 5973352517) (lf 9150639002936354357302) (lf 5973352517) (lf 5973352517)) (node (lf 2040049) (lf 7674611221371986198536) (lf 2040049) (lf 2040049))) (node (node (lf 11610988677) (lf 119855827861528) (lf 7453376426261984362564) (lf 11610988677)) (node (lf 58827026571307) (lf 8486322014807327686684) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192721) (lf 8412724223781565628506) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856716849) (lf 7969714092754625363980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 1080962874132037643) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 8412580083304722071596) (lf 132504104607917) (lf 132504104607917)) (node (lf 729113) (lf 1103466580496564236) (lf 729113) (lf 729113)) (node (lf 2089087) (lf 8191237155624174780436) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 1080989262411497483) (lf 1286173) (lf 1286173)) (node (lf 1581215) (lf 8634031088580233429044) (lf 1581215) (lf 1581215)) (node (lf 12986944728738332016672) (lf 7674476113383164837896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227941) (lf 891813891624452122) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 8191291208715307974694) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 1117012562409111576) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772278987) (lf 9150566950839874437184) (lf 15772278987) (lf 15772278987)) (node (lf 131407411765419) (lf 1071957875511640072) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 954848891969896476) (lf 8191291226307494019142) (lf 1695889)) (node (lf 3020251173) (lf 8634031075386093895708) (lf 3020251173) (lf 3020251173)) (node (lf 679955) (lf 9372063002007264231514) (lf 679955) (lf 679955)) (node (lf 974899) (lf 7305793435686459179020) (lf 974899) (lf 974899))) (node (node (lf 117110136283283) (lf 1080963975187660854) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466515) (lf 8634058105779951190060) (lf 1466515) (lf 1466515)) (node (lf 16644776148) (lf 1103492969715548186) (lf 16644776148) (lf 16644776148)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 1144046255808168048) (lf 87971467575436) (lf 87971467575436)) (node (lf 175926222913568) (lf 9371954894725486215220) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 8781316786604770230280) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7305676353091263610912) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3408249) (lf 882806693846089776) (lf 188423)) (node (lf 15369347237) (lf 1080992560946429976) (lf 15369347237) (lf 15369347237)) (node (lf 129756332376260) (lf 9150639008433912496192) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856929895) (lf 8781587002582412951560) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473609) (lf 864785695783780396) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 9371972895929856196636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1531272257522401300) (lf 9150621013826612281444) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040053) (lf 7231799298206673846292) (lf 2040053) (lf 2040053))) (node (node (lf 3691192343) (lf 1116998269764829248) (lf 3691192343) (lf 3691192343)) (node (lf 1396180759362289686) (lf 8855473077860397006892) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122060489179290) (lf 1103490772168654896) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326221) (lf 7231916392896497319958) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 954857684640038936) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 7822284278442500816950) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 7969687068957837836296) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 8191237162221244547104) (lf 3457353) (lf 3457353)))) (node (node (node (lf 614411) (lf 85771235328007) (lf 936856486981271620) (lf 614411)) (node (lf 8486322024707295297670) (lf 9150359765465805717532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448523) (lf 9150593983432754987092) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735759) (lf 8191020978444014092300) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 1080958476085461003) (lf 1204243) (lf 1204243)) (node (lf 1433767) (lf 8633886968994110799916) (lf 1433767) (lf 1433767)) (node (lf 7986733127) (lf 1103458883646619656) (lf 7986733127) (lf 7986733127)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233353) (lf 1117012563415990362) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622837) (lf 8855256909476329340980) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612367) (lf 1103496271471706186) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490073) (lf 7453376400973216923670) (lf 3490073) (lf 3490073))) (node (node (lf 87046201075363972919820304) (lf 1080962874132037656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276495052932) (lf 9371900852629469298742) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 7305649318299359805448) (lf 16577847527) (lf 16577847527)) (node (lf 3408215) (lf 7969786163542802956324) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 7969876235535350530084) (lf 286725)) (node (lf 123708011454623) (lf 1026920777309929496) (lf 123708011454623) (lf 123708011454623)) (node (lf 113263053914246) (lf 9371927874227233570870) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407143526599) (lf 828753600028393480) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 128651921014795) (lf 936857586492899398) (lf 1155085)) (node (lf 1368201) (lf 8043591149838238384156) (lf 1368201) (lf 1368201)) (node (lf 14966972619) (lf 9371972926716181774420) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485263) (lf 828744804203675660) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1812127763) (lf 864790093561856052) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 7822239236948668891180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856315781142) (lf 1103475376321282056) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1144050661371723958) (lf 7674638249566820237332) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1269787) (lf 1035951066443415563) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 8265006135112823734324) (lf 1400987) (lf 1400987)) (node (lf 9371954918371161129118) (lf 1103512765488545886) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277083) (lf 8191291199919214952470) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3408231) (lf 936849888703545382) (lf 1335443)) (node (lf 3422871587) (lf 1008922871206674456) (lf 3422871587) (lf 3422871587)) (node (lf 1477229060987322376) (lf 8265096213702441074752) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 58830516477995) (lf 7305703361494888349704) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385035) (lf 126450682494987) (lf 7969903274725300846660) (lf 385035)) (node (lf 129204361732267) (lf 8043645193033766928412) (lf 129204361732267) (lf 129204361732267)) (node (lf 16175079633) (lf 8486529214475047567450) (lf 16175079633) (lf 16175079633)) (node (lf 202317723467824) (lf 7305658327697637818380) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 46731190542357) (lf 1144013269854748683) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607889) (lf 9371810775139363586092) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 134702523645972) (lf 8120901717) (lf 8120901717)) (node (lf 140204310388959) (lf 7969930269934786052116) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1946378261) (lf 1117019160485757030) (lf 1946378261) (lf 1946378261)) (node (lf 17114341535) (lf 8412697181293080428596) (lf 17114341535) (lf 17114341535)) (node (lf 123709622460577) (lf 5903624711100845686792) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 7969885237237047148570) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 882806693443436586) (lf 10000343173)) (node (lf 55528357404677) (lf 1080987063388209176) (lf 55528357404677) (lf 55528357404677)) (node (lf 8634058124478159274122) (lf 8855446067257749012544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 8191237149027105013768) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695879) (lf 1080949679992307719) (lf 7969930299621600002122) (lf 1695879)) (node (lf 97318390292645) (lf 8486484144393913319452) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 9371972933313251541088) (lf 14295916691) (lf 14295916691)) (node (lf 2023669) (lf 7674737324360576057356) (lf 2023669) (lf 2023669))) (node (node (lf 810733704834072708) (lf 954868679756480523) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 8486511174787770613804) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1103496268921569316) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7674584207470803320854) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 954848888546885656) (lf 2214846487) (lf 2214846487)) (node (lf 106115221553312) (lf 9371972909123995729972) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789603) (lf 6493929528659879837704) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 8191147090228696973344) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3539321) (lf 7674728336952530599984) (lf 1368199)) (node (lf 8412526040113556504708) (lf 1144050653250650136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 8265123246295321624660) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 5903624713299868942348) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9731940489) (lf 981879285827190828) (lf 9731940489) (lf 9731940489)) (node (lf 7449485359) (lf 9371999917527620468764) (lf 7449485359) (lf 7449485359)) (node (lf 1098997070630109380) (lf 9372026978707803340900) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8523817079) (lf 7305604288900155785236) (lf 8523817079) (lf 8523817079))) (node (node (lf 100066162565254) (lf 1026937269984591883) (lf 100066162565254) (lf 100066162565254)) (node (lf 12282388631) (lf 9371999926323713490988) (lf 12282388631) (lf 12282388631)) (node (lf 53332690034767) (lf 134703731900490) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293455) (lf 891813891356016662) (lf 3293455) (lf 3293455))) (node (node (lf 18144022470681) (lf 1053936877918584856) (lf 18144022470681) (lf 18144022470681)) (node (lf 1613893) (lf 8633941017687197483062) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 7231844327605877866504) (lf 15369543845) (lf 15369543845)) (node (lf 3293515) (lf 8191246169420499304480) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 8191246171619522560036) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 1116992771199516696) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 8855464076158700388406) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175128805) (lf 7969741112153366380552) (lf 16175128805) (lf 16175128805))) (node (node (lf 9887652997285959254020) (lf 94567060045848) (lf 936859785516154954) (lf 9887652997285959254020)) (node (lf 1515685) (lf 8633886960198017777692) (lf 1515685) (lf 1515685)) (node (lf 16040845519) (lf 9371981933915436531796) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 7969669056758351577100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 981883680853491723) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 8633895976193365557292) (lf 12953460911) (lf 12953460911)) (node (lf 729173) (lf 1103490769484300296) (lf 729173) (lf 729173)) (node (lf 206716307161176) (lf 936849887495585812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671595675) (lf 1117015861950873696) (lf 10671595675) (lf 10671595675)) (node (lf 532509) (lf 8855301945472603127860) (lf 532509) (lf 532509)) (node (lf 53332690018385) (lf 6051162634893771505672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522845) (lf 828750302701420570) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1089541) (lf 3391851) (lf 7305793449980110340134) (lf 1089541)) (node (lf 12013838499) (lf 1080980466318344216) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 8855392024062220468288) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 8191147077034557440008) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647199) (lf 136347495104523) (lf 8191327254005001420868) (lf 647199)) (node (lf 15772016811) (lf 8633941003393546321948) (lf 15772016811) (lf 15772016811)) (node (lf 1080987069898670224) (lf 9371972930014716657754) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507191877809) (lf 7969759128750899150860) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122309) (lf 954863182198259723) (lf 46732801122309) (lf 46732801122309)) (node (lf 11289650596080848748562) (lf 8486457131592242069548) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 6510288921) (lf 134702523662358) (lf 6510288921) (lf 6510288921)) (node (lf 140204243271902) (lf 7969687076654419230742) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10477894764999764770828) (lf 1144040757645852683) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 2089135) (lf 9150566944242804670516) (lf 2089135) (lf 2089135)) (node (lf 1013431976446263456) (lf 828743704423596040) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162411) (lf 7674584212968361459744) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 7305793452179133595690) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 1053967664244621336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15906463941) (lf 8634103152771341254720) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 8191246156226359771144) (lf 16175177957) (lf 16175177957))) (node (node (lf 7600842271574581133446) (lf 1144000076319801372) (lf 8781650092559614853200) (lf 7600842271574581133446)) (node (lf 130303739125901) (lf 9371927859933582409756) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 9150639026026098540640) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 7969930265536739541004) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 1008911878707740736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 9371954890327439704108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558295504352788506) (lf 1103490771497566246) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 7305658333195195957270) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 1053928081825431576) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 9371981916323250487348) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 7453160220494521352200) (lf 15772442819) (lf 15772442819)) (node (lf 3277117) (lf 936849888300892192) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1677860873) (lf 3359103) (lf 7674737344151785357360) (lf 1677860873)) (node (lf 10846928735012479320070) (lf 7822194192156302082076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449747535) (lf 8855419056655101018196) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 6493920523659648335884) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715081) (lf 1026915279751708683) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 6715425585324827770924) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070629994644) (lf 9371999958209550696550) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 8523800679) (lf 7674566191972782178324) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346069) (lf 1117009263874179083) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639157) (lf 7084369478396991160372) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701903) (lf 1103496271069052996) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227925) (lf 999900282413105174) (lf 3227925) (lf 3227925))) (node (node (lf 35736342732825) (lf 864790088797028376) (lf 35736342732825) (lf 35736342732825)) (node (lf 6778691653) (lf 8043735279319965663286) (lf 6778691653) (lf 6778691653)) (node (lf 61029808136231) (lf 8191075019440519381000) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 8191327234213792120864) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8781623046772594769956) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1008911876090232856) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973352519) (lf 9150620988537844842550) (lf 5973352519) (lf 5973352519)) (node (lf 2040039) (lf 828755799051681800) (lf 2040039) (lf 2040039))) (node (node (lf 11611021453) (lf 100064618266648) (lf 999917876880851032) (lf 11611021453)) (node (lf 1515657) (lf 7084369465202851627036) (lf 1515657) (lf 1515657)) (node (lf 62128917192783) (lf 9150666041026793046100) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762097385646) (lf 828750301761896460) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10403111059) (lf 1053941277911760948) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 7822284272944942678060) (lf 11879686289) (lf 11879686289)) (node (lf 8120967257) (lf 1103503963624030216) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521802424) (lf 7305793440084505690132) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14698143899) (lf 1035953265466703883) (lf 14698143899) (lf 14698143899)) (node (lf 1423172670111186972) (lf 8265096207105371308084) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1585320401457315920) (lf 7231754255613330292744) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277089) (lf 7305658335394219212826) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 7674737338654227218470) (lf 4630585349)) (node (lf 15235080355) (lf 1026940568519524376) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 8412697187890150195264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307900137643) (lf 936849886690279432) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187975) (lf 810733703893778460) (lf 8191264204709729747014) (lf 1187975)) (node (lf 26941055131685) (lf 8265096193911231774748) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 9371999951612480929882) (lf 5704933395) (lf 5704933395)) (node (lf 1085498367919390896) (lf 891813890684928012) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 83418980840616371454885892) (lf 1026920777309929483) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12148170899) (lf 9371900847131911159852) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 1103500666028621846) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260675) (lf 7305631311597431685142) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 1144042957273284714) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019870683611294) (lf 8634085131775761973300) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 7181475939) (lf 7674512142180183867400) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 7674593220167616217120) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 7969903260431649685546) (lf 13221798021)) (node (lf 99517413499043) (lf 1053968763756265496) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027366541) (lf 8634112159970596012096) (lf 14027366541) (lf 14027366541)) (node (lf 15906676909) (lf 8191264170624869285896) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 819749699509993516) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 8855446047466539712540) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522515988) (lf 9372063005305799114848) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859763) (lf 6124994653782087483412) (lf 1859763) (lf 1859763))) (node (node (lf 1677910035) (lf 1053947873035026443) (lf 1677910035) (lf 1677910035)) (node (lf 65424633159703) (lf 9150611975841031946284) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 1103500667370799146) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 828755799991205910) (lf 3244301) (lf 3244301))) (node (node (lf 14966595743) (lf 810742494416699416) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 9150666023434607001652) (lf 14161584323) (lf 14161584323)) (node (lf 195719848542276) (lf 828747002958528520) (lf 195719848542276) (lf 195719848542276)) (node (lf 3547567) (lf 7305793446681575456800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106507) (lf 3473791) (lf 8191291214212866113584) (lf 106507)) (node (lf 11745419427) (lf 8486276978811053899804) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 8486511196778003169364) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090831) (lf 7453151215494289850380) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027071633) (lf 1053936877918584843) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 8264952087519248678956) (lf 11745452199) (lf 11745452199)) (node (lf 6376022087) (lf 9150666053121420951658) (lf 6376022087) (lf 6376022087)) (node (lf 7986798647) (lf 7305649324896429572116) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 1035947767908483083) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 8412535051706494795828) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195679) (lf 1103496271203270726) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 7969876227838769135638) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293657) (lf 1026919677798285336) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369543875) (lf 8634031089679745056822) (lf 15369543875) (lf 15369543875)) (node (lf 13208400238163494748198) (lf 6493992579054663139336) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490133) (lf 7305676355290286866468) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 7305703377987562766374) (lf 1597575)) (node (lf 2617548835) (lf 1080969471201902616) (lf 2617548835) (lf 2617548835)) (node (lf 5436383241) (lf 9371999931821271629878) (lf 5436383241) (lf 5436383241)) (node (lf 136355549855972) (lf 7969759126551875895304) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 11611119757) (lf 123154362794008) (lf 7674737355146901635140) (lf 11611119757)) (node (lf 10994466657705893576714) (lf 8633895967397272535068) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396716473473078771728) (lf 8634085152666482901082) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 202317723713616) (lf 8191075021639542636556) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 1116991672695062580) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 8486367059599694495788) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901657) (lf 134702523580428) (lf 8120901657) (lf 8120901657)) (node (lf 1720444884563640414) (lf 7453376399873705295892) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236565) (lf 1117018060974129252) (lf 18143888236565) (lf 18143888236565)) (node (lf 2089153) (lf 8855392017465150701620) (lf 2089153) (lf 2089153)) (node (lf 1585320401054597152) (lf 7969624018563054534664) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3260709) (lf 972878684917268506) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 8781623047872106397734) (lf 2483200005)) (node (lf 1351717) (lf 1144034160575987736) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 9371927879724791709760) (lf 14698504387) (lf 14698504387)) (node (lf 1071986469458690250) (lf 7305793433487435923464) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302667) (lf 981870486713761803) (lf 8781587036667273412678) (lf 1302667)) (node (lf 24741897609229) (lf 8855392004271011168284) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 8486529217773582450784) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 7674728317161321299980) (lf 811091) (lf 811091))) (node (node (lf 99516339626117) (lf 1116992772206690358) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 8855419034664868462636) (lf 1482805) (lf 1482805)) (node (lf 16644833497) (lf 134702523744288) (lf 16644833497) (lf 16644833497)) (node (lf 3482023) (lf 6493992586751244533782) (lf 3482023) (lf 3482023))) (node (node (lf 86321998758028) (lf 1144050653250650123) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953526449) (lf 8486529193584326639668) (lf 12953526449) (lf 12953526449)) (node (lf 7181459523) (lf 5682272789415183171592) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 7305703374689027883040) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3424633) (lf 891813893100847152) (lf 319495)) (node (lf 12148056197) (lf 1117021358502264856) (lf 12148056197) (lf 12148056197)) (node (lf 114362766885004) (lf 9371999937318829768768) (lf 114362766885004) (lf 114362766885004)) (node (lf 69826572574827) (lf 8191327221019652587528) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957257) (lf 954857684640038919) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693858444) (lf 8634112140179386712092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307530437) (lf 9371981942711529554020) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007269) (lf 7305586274501646270484) (lf 2007269) (lf 2007269))) (node (node (lf 84022336846697872777953286) (lf 1116998268757737483) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1396180759362191382) (lf 9150620983040286703660) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 120410617757850) (lf 1103496269726875696) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 7305703369191469744150) (lf 3162383) (lf 3162383))) (node (node (lf 1302679) (lf 981879282806915096) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 8043645207327418089526) (lf 15235342531) (lf 15235342531)) (node (lf 195719848296484) (lf 6051252706886319079432) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490121) (lf 8781532972581023940640) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1155211) (lf 85770966892555) (lf 972885284000301124) (lf 1155211)) (node (lf 1368229) (lf 9371720694350722990108) (lf 1368229) (lf 1368229)) (node (lf 14027448519) (lf 9371954912317672259668) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 8781316788803793485836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1543675923) (lf 1080958477897957420) (lf 1543675923) (lf 1543675923)) (node (lf 1958063) (lf 8855247897879028072492) (lf 1958063) (lf 1958063)) (node (lf 6375923735) (lf 1103463281693196296) (lf 6375923735) (lf 6375923735)) (node (lf 16712130743) (lf 7305658332095684329492) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421454868) (lf 1117012562409111563) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16711688377) (lf 9150404814656219037748) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612319) (lf 1103500669518282826) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522841) (lf 7674737329858134196246) (lf 3522841) (lf 3522841))) (node (node (lf 87046201075363972919787536) (lf 1116991671687872536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 581699) (lf 8412697182392592056374) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 7674584199774221926408) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 936849888569327652) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 8191237164420267802660) (lf 548869)) (node (lf 106113677893777) (lf 1035927976698888216) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 9371954895824997842998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 7231871349203642138632) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 80999653353768227677749252) (lf 131950455947275) (lf 972886383511928902) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 8264952078723155656732) (lf 12416589989) (lf 12416589989)) (node (lf 16040714443) (lf 8634112170965712289876) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485231) (lf 7231799293808627335180) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3422740499) (lf 864790088797028363) (lf 3422740499) (lf 3422740499)) (node (lf 11216124835161333678096) (lf 8043600165833586163756) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104419557378146326) (lf 1103478674856214536) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2039929) (lf 7969786154746709934100) (lf 2039929) (lf 2039929))) (node (node (lf 10404098780955983101962) (lf 1035951068926492768) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11946770586) (lf 8412580087702768582708) (lf 11946770586) (lf 11946770586)) (node (lf 1144037465621381278) (lf 5460866824533992112136) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293467) (lf 8191327228716233981974) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3424615) (lf 972878685722574886) (lf 1597587)) (node (lf 6644097059) (lf 1026937269984591896) (lf 6644097059) (lf 6644097059)) (node (lf 1477229061658411016) (lf 8412670166292385923136) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1630363545429098570) (lf 7453277314084833198088) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647179) (lf 128651921014808) (lf 7969930296323065118788) (lf 647179)) (node (lf 11611234467) (lf 8265006121918684200988) (lf 11611234467) (lf 11611234467)) (node (lf 15101206673) (lf 8634103167064992415834) (lf 15101206673) (lf 15101206673)) (node (lf 16175194349) (lf 828755799320117260) (lf 16175194349) (lf 16175194349))) (node (node (lf 46730922074117) (lf 864791193073483830) (lf 46730922074117) (lf 46730922074117)) (node (lf 8855301943827497320592) (lf 8043735273822407524396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973385241) (lf 1103489670777962516) (lf 5973385241) (lf 5973385241)) (node (lf 17114783983) (lf 8191291198819703324692) (lf 17114783983) (lf 17114783983))) (node (node (lf 18143888187405) (lf 1117019159478976523) (lf 18143888187405) (lf 18143888187405)) (node (lf 1499311) (lf 8486484157588052852788) (lf 1499311) (lf 1499311)) (node (lf 123709958062288) (lf 6051198663690790535176) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260711) (lf 8191327230915257237530) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 891813892698193962) (lf 11074084997)) (node (lf 55528894275589) (lf 1117015860944044056) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027415749) (lf 9150593972437638709312) (lf 14027415749) (lf 14027415749)) (node (lf 15906726117) (lf 7453376393276635529224) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433759) (lf 1080949681536499740) (lf 8191291228506517274698) (lf 1433759)) (node (lf 97318390292621) (lf 8634058096983858167836) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 8634112177562782056544) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 7969885229540465754124) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 981890277923356679) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 8634085127377715462188) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558297154224275530) (lf 1103500666968145956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 7969732112650693017622) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 981870486713761816) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 8634112153373526245428) (lf 1597507) (lf 1597507)) (node (lf 15772475619) (lf 828744803935240200) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 8781442900588476366880) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3187075) (lf 7969876242132420296752) (lf 1630343)) (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 8412697198885266473044) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 6051198665889813790732) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 981879282806915083) (lf 10805715085) (lf 10805715085)) (node (lf 3154468903) (lf 9150666010240467468316) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070630109332) (lf 9372063007504822370404) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147495) (lf 828750302298767380) (lf 8121147495) (lf 8121147495))) (node (node (lf 819742003734659206) (lf 1035944469373550603) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16577388695) (lf 9150666019036560490540) (lf 16577388695) (lf 16577388695)) (node (lf 69825498701915) (lf 134704134553680) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 909828289865531414) (lf 3326223) (lf 3326223))) (node (node (lf 35736342749213) (lf 1080958476085461016) (lf 35736342749213) (lf 35736342749213)) (node (lf 5704818755) (lf 8855301946572114755638) (lf 5704818755) (lf 5704818755)) (node (lf 9003074083391570215076) (lf 7305631303900850290696) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 8781541979780278698016) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 7969903257133114802212) (lf 1106053)) (node (lf 864779649745649808) (lf 1144014369366392856) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5436399685) (lf 9150611981338590085174) (lf 5436399685) (lf 5436399685)) (node (lf 1892581) (lf 8191102041038283653128) (lf 1892581) (lf 1892581))) (node (node (lf 9731940485) (lf 94567328481304) (lf 972888582535184458) (lf 9731940485)) (node (lf 1351817) (lf 8855247889082935050268) (lf 1351817) (lf 1351817)) (node (lf 1712209) (lf 8855491114249139077204) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 6272586616372495335436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403094675) (lf 1008905281906409524) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 8855256905078282829868) (lf 16174686383) (lf 16174686383)) (node (lf 8120901717) (lf 1103492968507588616) (lf 8120901717) (lf 8120901717)) (node (lf 25233924184) (lf 972878684514615316) (lf 25233924184) (lf 25233924184))) (node (node (lf 10537361555) (lf 1117015860944044043) (lf 10537361555) (lf 10537361555)) (node (lf 434221) (lf 9150449850652492824628) (lf 434221) (lf 434221)) (node (lf 53332690018337) (lf 6124949611188743929864) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178785) (lf 7305631313796454940698) (lf 3178785) (lf 3178785)))) (node (node (node (lf 872488965) (lf 3441003) (lf 7674728331454972461094) (lf 872488965)) (node (lf 15235063971) (lf 1117009263874179096) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 9150539929242110165056) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355938164155175485482) (lf 882806691161735176) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647215) (lf 136348770959384) (lf 8781623064364780814404) (lf 647215)) (node (lf 15771984035) (lf 8855301932278463594524) (lf 15771984035) (lf 15771984035)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (node (lf 16175177937) (lf 828759097855049740) (lf 16175177937) (lf 16175177937))) (node (node (lf 83417800140907063963435012) (lf 981884783385329718) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282405043) (lf 8634031084182186917932) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769369) (lf 1103489670912180246) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 6051252714582900473878) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397525) (lf 1080992562489983082) (lf 88521223397525) (lf 88521223397525)) (node (lf 2089119) (lf 9371927873127721943092) (lf 2089119) (lf 2089119)) (node (lf 123709555343520) (lf 7231790284410349322248) (lf 123709555343520) (lf 123709555343520)) (node (lf 3195179) (lf 7969732118148251156512) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3424627) (lf 7969876238833885413418) (lf 13221601413)) (node (lf 10773348927599370608644) (lf 1080989262411497496) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 13624713357) (lf 8855464081656258527296) (lf 13624713357) (lf 13624713357)) (node (lf 1974509) (lf 8781541966586139164680) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 810742499986800684) (lf 8781650096957661364312) (lf 1187857)) (node (lf 97318390243469) (lf 8412724189696705167388) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 9371999954911015813216) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 8781623033578455236620) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519248516) (lf 1008911876090232843) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1098979476296204436) (lf 8486529189186280128556) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12765570287405265141786) (lf 1103496269055787046) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 7674593214670058078230) (lf 3326217) (lf 3326217))) (node (node (lf 10805829787) (lf 1080949679992307736) (lf 10805829787) (lf 10805829787)) (node (lf 97322144410151951708749891) (lf 8855491096656953032756) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442787) (lf 7674521149379438624776) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 972878685319921696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 7969885249331675054128) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 8043555121041219354652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 9150566961834990714964) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332299202606) (lf 828743704692031500) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 11879456905) (lf 1035922479140667403) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 7084360466799689891884) (lf 11879702695) (lf 11879702695)) (node (lf 6376071239) (lf 9150666050922397696102) (lf 6376071239) (lf 6376071239)) (node (lf 1040503) (lf 7969714097152671875092) (lf 1040503) (lf 1040503))) (node (node (lf 18143619768329) (lf 1008926169741606923) (lf 18143619768329) (lf 18143619768329)) (node (lf 136901614297269) (lf 7822239241346715402292) (lf 136901614297269) (lf 136901614297269)) (node (lf 8523604059) (lf 1103500669115629636) (lf 8523604059) (lf 8523604059)) (node (lf 3293461) (lf 1071957876451164182) (lf 3293461) (lf 3293461))) (node (node (lf 53328528777241) (lf 954862082686615576) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021381) (lf 8265096208204882935862) (lf 55531042021381) (lf 55531042021381)) (node (lf 65427854647335) (lf 8781370829800298774536) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391829) (lf 8781623044573571514400) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 828755801064947750) (lf 1597573)) (node (lf 1008911880453079184) (lf 1026926274868150296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436399625) (lf 9371981917422762115126) (lf 5436399625) (lf 5436399625)) (node (lf 1974501) (lf 7231889363602151653384) (lf 1974501) (lf 1974501))) (node (node (lf 95118293049477) (lf 105562176487448) (lf 1071975470918910040) (lf 95118293049477)) (node (lf 828759099600830600) (lf 7822239228152575868956) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7584096337) (lf 9372026969911710318676) (lf 7584096337) (lf 7584096337)) (node (lf 9372022478413690945710) (lf 7305631306099873546252) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013723795) (lf 1053941275965161483) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 8043645201829859950636) (lf 16174686381) (lf 16174686381)) (node (lf 6510288921) (lf 1103512759717183496) (lf 6510288921) (lf 6510288921)) (node (lf 2007277) (lf 7674728321559367811092) (lf 2007277) (lf 2007277))) (node (node (lf 14698111123) (lf 1053967664244621323) (lf 14698111123) (lf 14698111123)) (node (lf 1581239) (lf 8412670159695316156468) (lf 1581239) (lf 1581239)) (node (lf 1585320401457315872) (lf 7305541231908302716936) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178789) (lf 7969759136447480545306) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 7969885243834116915238) (lf 1409392645)) (node (lf 12013887651) (lf 1053962166686400536) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 8634058116775067467840) (lf 13893198019) (lf 13893198019)) (node (lf 131407411962059) (lf 972878683709308936) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 864776899422322716) (lf 8781560015069509140550) (lf 1302673)) (node (lf 3288703019) (lf 8412670146501176623132) (lf 3288703019) (lf 3288703019)) (node (lf 745555) (lf 9150666044325327929434) (lf 745555) (lf 745555)) (node (lf 974947) (lf 936849886958714892) (lf 974947) (lf 974947))) (node (node (lf 99516339626131) (lf 1035927978913873974) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499315) (lf 8265123224305089069100) (lf 1499315) (lf 1499315)) (node (lf 15034163412) (lf 1103475377529241626) (lf 15034163412) (lf 15034163412)) (node (lf 3293443) (lf 7674566193072293806102) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 1117024658043895920) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 8855446060660679245876) (lf 1581121) (lf 1581121)) (node (lf 6778806339) (lf 7969660047360073564168) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 8191102054232423186464) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3252619) (lf 7969930282029413957674) (lf 1105927)) (node (lf 12148121765) (lf 1117019159478976536) (lf 12148121765) (lf 12148121765)) (node (lf 15906513037) (lf 9150620994035402981440) (lf 15906513037) (lf 15906513037)) (node (lf 1941677) (lf 7969930263337716285448) (lf 1941677) (lf 1941677))) (node (node (lf 5435957261) (lf 864785695515344940) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907620) (lf 8634103132980131954716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544182333624451366932) (lf 8634112179761805312100) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1728691) (lf 6493929535256949604372) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 1053947875249963072) (lf 30238650343447) (lf 30238650343447)) (node (lf 1396146124410372118) (lf 9371972904725949218860) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 122060489244874) (lf 134702523875376) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260685) (lf 7969759134248457289750) (lf 3260685) (lf 3260685))) (node (node (lf 10671579287) (lf 819749693805658136) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 9372026952319524274228) (lf 15235326147) (lf 15235326147)) (node (lf 195719848542244) (lf 7305604282303086018568) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457347) (lf 7674728328156437577760) (lf 3457347) (lf 3457347)))) (node (node (node (lf 221195) (lf 3506559) (lf 8781623053369664536624) (lf 221195)) (node (lf 15503515811) (lf 8633850931400998748188) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 8634085149367948017748) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 7674512144379207122956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14027202705) (lf 1053936880133685292) (lf 14027202705) (lf 14027202705)) (node (lf 1433771) (lf 8412526040109193527340) (lf 1433771) (lf 1433771)) (node (lf 6376022039) (lf 9372063010803357253738) (lf 6376022039) (lf 6376022039)) (node (lf 974903) (lf 7674584206371291693076) (lf 974903) (lf 974903))) (node (node (lf 48930482233365) (lf 1053962168632688730) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526453) (lf 8486322028001467220020) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862863) (lf 1103500669249847366) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 8191237156723686408214) (lf 3293463) (lf 3293463))) (node (node (lf 87045020344130017658339344) (lf 1035926877187244056) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369674949) (lf 8855392018564662329398) (lf 15369674949) (lf 15369674949)) (node (lf 16040911075) (lf 828752500516749320) (lf 16040911075) (lf 16040911075)) (node (lf 3539285) (lf 7969759141945038684196) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204363) (lf 3457381) (lf 882806693175001126) (lf 1204363)) (node (lf 2885984291) (lf 1116998268757737496) (lf 2885984291) (lf 2885984291)) (node (lf 5973254153) (lf 9150666024534118629430) (lf 5973254153) (lf 5973254153)) (node (lf 1925227) (lf 8191120055436793167880) (lf 1925227) (lf 1925227))) (node (node (lf 6346382602072256233604) (lf 123151744958475) (lf 7969885260326791331908) (lf 6346382602072256233604)) (node (lf 90068884478223274941366282) (lf 8855256896282189807644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 8855446081551400173658) (lf 15101206735) (lf 15101206735)) (node (lf 202317723713584) (lf 7305649320498383061004) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1220629) (lf 1116991671687872523) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 8633941012189639344172) (lf 12953460881) (lf 12953460881)) (node (lf 6510288981) (lf 1103490769752735756) (lf 6510288981) (lf 6510288981)) (node (lf 210015244697710) (lf 7674737328758622568468) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 18143888236557) (lf 1144039658134208523) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953510063) (lf 9150539922645040398388) (lf 12953510063) (lf 12953510063)) (node (lf 123710025179345) (lf 8190984947447971807240) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309861) (lf 7305793443383040573466) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 7305703380186586021930) (lf 4630683653)) (node (lf 55528357404707) (lf 1026943867054456856) (lf 55528357404707) (lf 55528357404707)) (node (lf 15772246211) (lf 8412724209487914467392) (lf 15772246211) (lf 15772246211)) (node (lf 1071986469458690218) (lf 7453367386077380771848) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 1008892087498440732) (lf 8191327255104513048646) (lf 1695883)) (node (lf 3288703013) (lf 9150539909450900865052) (lf 3288703013) (lf 3288703013)) (node (lf 6107586579) (lf 8634103170363527299168) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 7969876222341210996748) (lf 811059) (lf 811059))) (node (node (lf 117108525670533) (lf 1116992771199516683) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557072917) (lf 9150566939844758159404) (lf 3557072917) (lf 3557072917)) (node (lf 136354476007636) (lf 1103496268653133856) (lf 136354476007636) (lf 136354476007636)) (node (lf 3514795) (lf 828752501456273430) (lf 3514795) (lf 3514795))) (node (node (lf 87971467526284) (lf 774704900767711256) (lf 87971467526284) (lf 87971467526284)) (node (lf 12953526433) (lf 8634103146174271488052) (lf 12953526433) (lf 12953526433)) (node (lf 15504023779) (lf 5903633718300100444168) (lf 15504023779) (lf 15504023779)) (node (lf 3277107) (lf 7453277327278972731424) (lf 3277107) (lf 3277107)))) (node (node (node (lf 581639) (lf 3449251) (lf 936849889374634032) (lf 581639)) (node (lf 15369412773) (lf 1144042956669141016) (lf 15369412773) (lf 15369412773)) (node (lf 129756332376204) (lf 9150666030031676768320) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129856929839) (lf 8781623031379431981064) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288604689) (lf 954857688062918700) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 9150620974244193681436) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 9150639028225121796196) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007253) (lf 7674521155976508391444) (lf 2007253) (lf 2007253))) (node (node (lf 819742003734659206) (lf 1144019867529101376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639143) (lf 9371981911925203976236) (lf 12416639143) (lf 12416639143)) (node (lf 999919527894007962) (lf 1103500667773452336) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 7674638250666331865110) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 1008900880973791256) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8265006136212335362102) (lf 14161633475) (lf 14161633475)) (node (lf 15369789637) (lf 6125039683181291503624) (lf 15369789637) (lf 15369789637)) (node (lf 3162443) (lf 7453376406470775062560) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1269899) (lf 123154362793995) (lf 999906881764573252) (lf 1269899)) (node (lf 1450151) (lf 6715425576528734748700) (lf 1450151) (lf 1450151)) (node (lf 14966989007) (lf 8634103163766457532500) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485287) (lf 6051207673089068548108) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1812111379) (lf 1116987274648551468) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 9150395803058917769260) (lf 1450033) (lf 1450033)) (node (lf 7986733079) (lf 1103464381204840456) (lf 7986733079) (lf 7986733079)) (node (lf 17114783975) (lf 7674593213570546450452) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573011789929414664) (lf 1144034161180262490) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1116998273120780468) (lf 9371765743541136310324) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1144037465621479630) (lf 1103500669920936016) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162395) (lf 7969885235038023893014) (lf 3162395) (lf 3162395))) (node (node (lf 87046201075363972785569808) (lf 1144013269854748696) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 647239) (lf 8634058111277509328950) (lf 647239) (lf 647239)) (node (lf 16040911015) (lf 7969732104954111623176) (lf 16040911015) (lf 16040911015)) (node (lf 3473751) (lf 972878685588357156) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 286731) (lf 3473755) (lf 7674737337554715590692) (lf 286731)) (node (lf 123705863938193) (lf 1053942375476805656) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457193447558) (lf 8486529194683838267446) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407143297191) (lf 7305658325498614562824) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887580933094851559428) (lf 136348502523915) (lf 999907981276201030) (lf 9887580933094851559428)) (node (lf 1450149) (lf 8412526031313100505116) (lf 1450149) (lf 1450149)) (node (lf 14966972615) (lf 8855473099850629562452) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 7305586270103599759372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5570224147) (lf 954862086109429812) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 8264961094718503436332) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 134702523547656) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 882806691967041556) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590831888008332066826) (lf 1053965467167572064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532533) (lf 8486367063997741006900) (lf 532533) (lf 532533)) (node (lf 1144036915530023070) (lf 5534653800828964536328) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326235) (lf 8781623039076013375510) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3457383) (lf 999900283486847014) (lf 1597603)) (node (lf 3422904355) (lf 1035944469373550616) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 8486457142587358347328) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 7674638242969750470664) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385031) (lf 131950455947288) (lf 8191291225207982391364) (lf 385031)) (node (lf 15772000427) (lf 8412580074508629049372) (lf 15772000427) (lf 15772000427)) (node (lf 16174948497) (lf 8855464095949909688410) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107185) (lf 7305676342096147333132) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801155093) (lf 864791188308672523) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 1103490770289606676) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783967) (lf 8781587009179482718228) (lf 17114783967) (lf 17114783967))) (node (node (lf 2214830101) (lf 1117019160754192486) (lf 2214830101) (lf 2214830101)) (node (lf 1499295) (lf 8634058110177997701172) (lf 1499295) (lf 1499295)) (node (lf 123709958062240) (lf 6124985639985762959368) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309863) (lf 6272631663363885400096) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 936849888971980842) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 1144037459110920216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15906513099) (lf 9371954901322555981888) (lf 15906513099) (lf 15906513099)) (node (lf 1941739) (lf 7674737322161552801800) (lf 1941739) (lf 1941739))) (node (node (lf 1695903) (lf 1116978478555529244) (lf 8191327260602071187536) (lf 1695903)) (node (lf 130304007577771) (lf 8855419025868775440412) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569875) (lf 8855473106447699329120) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 8191246158425383026700) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519248530) (lf 981890280943468608) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1098979476296319140) (lf 8855446056262632734764) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1558297154224275482) (lf 134702523793446) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 828753600967917590) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 1026906483658555416) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 8855473082258443518004) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 7231799291609604079624) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 882806692772347936) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3219847) (lf 8191237171017337569328) (lf 1122313)) (node (lf 30239724199971) (lf 6715389547731715719196) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436465223) (lf 8486484175180238897236) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 6124985642184786214924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11879456909) (lf 1008900880973791243) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 9372026939125384740892) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 8855491124144743727206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991351) (lf 7231844334202947633172) (lf 991351) (lf 991351))) (node (node (lf 18143619768341) (lf 1053958870097805396) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 9372026947921477763116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034719) (lf 134704671424600) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178773) (lf 936849887629803542) (lf 3178773) (lf 3178773))) (node (node (lf 35736342749209) (lf 1116987273641295896) (lf 35736342749209) (lf 35736342749209)) (node (lf 6778560579) (lf 9150449851752004452406) (lf 6778560579) (lf 6778560579)) (node (lf 1892455) (lf 7674566185375712411656) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7674755349754201849888) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 7969930278730879074340) (lf 1138821)) (node (lf 1008894837821505680) (lf 954868679756480536) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973270597) (lf 9371972910223507357750) (lf 5973270597) (lf 5973270597)) (node (lf 16712081639) (lf 8781397851398063046664) (lf 16712081639) (lf 16712081639))) (node (node (lf 95118293082253) (lf 98965106622488) (lf 972891881070067792) (lf 95118293082253)) (node (lf 1515697) (lf 9150395794262824747036) (lf 1515697) (lf 1515697)) (node (lf 6510223439) (lf 9150639019429028773972) (lf 6510223439) (lf 6510223439)) (node (lf 8855513644349823500462) (lf 828747003226963980) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 1026919677798285323) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 9150404810258172526636) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973385241) (lf 1103496267042521096) (lf 5973385241) (lf 5973385241)) (node (lf 16712130777) (lf 999900282278887444) (lf 16712130777) (lf 16712130777))) (node (node (lf 120407060603027) (lf 1144037459715145824) (lf 120407060603027) (lf 120407060603027)) (node (lf 434205) (lf 9371810779537410097204) (lf 434205) (lf 434205)) (node (lf 53332689952801) (lf 6272523563778688778248) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211553) (lf 7305649328194964455450) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 7969876236634862157862) (lf 1409359877)) (node (lf 11476983971) (lf 1144030862041055256) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 9371900858127027437632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407546245291) (lf 891813890416492552) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 81605370723245044590002182) (lf 139647037456408) (lf 7674755370644922777670) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 9150449837458353291292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 696403) (lf 9371981937213971415130) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 7305703363693911605260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 83418980732527781374738436) (lf 1008906381149601846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 8855392013067104190508) (lf 1482931) (lf 1482931)) (node (lf 8120901657) (lf 1103490770423824406) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 828750302432985110) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 1117021359509012586) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114259631) (lf 8412724202890844700724) (lf 17114259631) (lf 17114259631)) (node (lf 1859683) (lf 7305577260705321746440) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 828753601639006240) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3473779) (lf 7674737340853250474026) (lf 11074183301)) (node (lf 11611185315) (lf 1117018059967332376) (lf 11611185315) (lf 11611185315)) (node (lf 15906463885) (lf 9150611986836148224064) (lf 15906463885) (lf 15906463885)) (node (lf 16175177901) (lf 7674755336560062316552) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140957193) (lf 810742494416699403) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577765) (lf 8486511165991677591580) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 9150666047623862812768) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1026926274868150283) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8634103141776224976940) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 1103500667102363686) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178765) (lf 7969741119849947774998) (lf 3178765) (lf 3178765))) (node (node (lf 10805829783) (lf 1116978477548142616) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 9150639001836842729524) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 7969669054559328321544) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440961) (lf 999900283084193824) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79174032212100) (lf 3408255) (lf 7969903263730184568880) (lf 79174032212100)) (node (lf 10847144912192639614982) (lf 8264916049926136627228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6375989323) (lf 9371927890719907987540) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090855) (lf 7231790286609372577804) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14026940553) (lf 1035922481624170540) (lf 14026940553) (lf 14026940553)) (node (lf 1450159) (lf 7822230229749414133804) (lf 1450159) (lf 1450159)) (node (lf 6376071191) (lf 9372026979807314968678) (lf 6376071191) (lf 6376071191)) (node (lf 8523800631) (lf 8191075026037589147668) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233367) (lf 1026940570868416602) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526455) (lf 8043600170231632674868) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195727) (lf 1103503967650562116) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162391) (lf 7305793441184017317910) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293661) (lf 981883680853491736) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940565910645915652) (lf 8412670160794827784246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13208400242012121219142) (lf 6125057697579801018376) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424597) (lf 828753601907441700) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 7969759143044550311974) (lf 1204359)) (node (lf 1008911880453062800) (lf 1035933474257109016) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973270537) (lf 8855491097756464660534) (lf 5973270537) (lf 5973270537)) (node (lf 2040037) (lf 7305676339897124077576) (lf 2040037) (lf 2040037))) (node (node (lf 10537246853) (lf 116557292929048) (lf 1071978769453793374) (lf 10537246853)) (node (lf 1400875) (lf 8412535038512355262492) (lf 1400875) (lf 1400875)) (node (lf 6510223377) (lf 9372062998708729348180) (lf 6510223377) (lf 6510223377)) (node (lf 1974385) (lf 7674566187574735667212) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 1053941278180196404) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 8265006130714777223212) (lf 106114751766673) (lf 106114751766673)) (node (lf 991321) (lf 1103463281961631756) (lf 991321) (lf 991321)) (node (lf 1999084) (lf 7969876226739257507860) (lf 1999084) (lf 1999084))) (node (node (lf 8043492070650799079562) (lf 1080989263955099748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581231) (lf 8486457135990288580660) (lf 1581231) (lf 1581231)) (node (lf 1585320401457250336) (lf 7453115184498247565320) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195173) (lf 7305703371390492999706) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 7969930279830390702118) (lf 2483134469)) (node (lf 15235113123) (lf 1080983764853276696) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 8855419045659984740416) (lf 14698537163) (lf 14698537163)) (node (lf 131407411962027) (lf 999900281473581064) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 864776894657298443) (lf 7969930297422576746566) (lf 1433745)) (node (lf 26941055131661) (lf 8486457122796149047324) (lf 26941055131661) (lf 26941055131661)) (node (lf 680003) (lf 9372026973210245202010) (lf 680003) (lf 680003)) (node (lf 974931) (lf 972878683977744396) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 1035927976698888203) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 8412697176895033917484) (lf 1466531) (lf 1466531)) (node (lf 136354476007636) (lf 1103490770692259866) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 7969714098252183502870) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575444) (lf 1117024657037197323) (lf 87971467575444) (lf 87971467575444)) (node (lf 4362477601) (lf 9150593965840568942644) (lf 4362477601) (lf 4362477601)) (node (lf 6778806307) (lf 8191020976244990836744) (lf 6778806307) (lf 6778806307)) (node (lf 3211569) (lf 6494019613846566944800) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 3375481) (lf 8781623050071129653290) (lf 73735)) (node (lf 11611185285) (lf 1144040757645852696) (lf 11611185285) (lf 11611185285)) (node (lf 15906414733) (lf 8855491103254022799424) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 8191291192222633558024) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 864785690750451723) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 8855464061865049227292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1531270608053633044) (lf 8855473108646722584676) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1108019663920054450) (lf 828744804740546580) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2080579607) (lf 1080969471201902603) (lf 2080579607) (lf 2080579607)) (node (lf 1396180759362289702) (lf 8634112148975479734316) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122060489244826) (lf 1103489672657010736) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293453) (lf 828759098526138390) (lf 3293453) (lf 3293453))) (node (node (lf 1302683) (lf 864785690750451736) (lf 1302683) (lf 1302683)) (node (lf 13624729795) (lf 9372062981116543303732) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 7674539163777948139528) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293509) (lf 7969876233336327274528) (lf 3293509) (lf 3293509)))) (node (node (node (lf 352267) (lf 9059893259) (lf 891820490707484740) (lf 352267)) (node (lf 15503646887) (lf 8855211860285916020764) (lf 15503646887) (lf 15503646887)) (node (lf 7449862223) (lf 8855446078252865290324) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735783) (lf 7969660049559096819724) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674638256168252833928) (lf 1080958477629521964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 8486313016404165951532) (lf 16040452267) (lf 16040452267)) (node (lf 5570617367) (lf 9372063014101892137072) (lf 5570617367) (lf 5570617367)) (node (lf 17114800375) (lf 7969732111551181389844) (lf 17114800375) (lf 17114800375))) (node (node (lf 48929945329673) (lf 1080983766396960858) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184565) (lf 8633895980591412068404) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202833862815) (lf 1103503967784779846) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424537) (lf 8781532967083465801750) (lf 3424537) (lf 3424537))) (node (node (lf 87046200935750735069642768) (lf 1053941275965161496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295801989) (lf 9150539923744552026166) (lf 14295801989) (lf 14295801989)) (node (lf 15504007367) (lf 7231862342004387381256) (lf 15504007367) (lf 15504007367)) (node (lf 3359063) (lf 7305703376888051138596) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3506533) (lf 891813892429758502) (lf 1335435)) (node (lf 3422855203) (lf 1144019866924613656) (lf 3422855203) (lf 3422855203)) (node (lf 5973352457) (lf 9372062982216054931510) (lf 5973352457) (lf 5973352457)) (node (lf 61030076801099) (lf 828759097586614280) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385041) (lf 125353386082328) (lf 8191246189211708604484) (lf 385041)) (node (lf 10994736874783047434250) (lf 9371765730346996776988) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174948559) (lf 9150593986731289870426) (lf 16174948559) (lf 16174948559)) (node (lf 1657386792661942320) (lf 7969732107153134878732) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46730922074131) (lf 1144013269854748679) (lf 46730922074131) (lf 46730922074131)) (node (lf 16174817457) (lf 8855301941074556616748) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 1103496267310956556) (lf 66526963769429) (lf 66526963769429)) (node (lf 210015244697694) (lf 7969885233938512265236) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 2214830107) (lf 1053968763756265483) (lf 2214830107) (lf 2214830107)) (node (lf 17114341559) (lf 9371900851529957670964) (lf 17114341559) (lf 17114341559)) (node (lf 123710025179297) (lf 8781280757807751200776) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 7453376403172240179226) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 7969786166841337839658) (lf 4630814725)) (node (lf 55528894275619) (lf 1035951066443415576) (lf 55528894275619) (lf 55528894275619)) (node (lf 15772377291) (lf 8486511185782886891584) (lf 15772377291) (lf 15772377291)) (node (lf 1071986469458493610) (lf 7674728314962298044424) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 1026906486007955484) (lf 8781623065464292442182) (lf 1302663)) (node (lf 26941055082509) (lf 9371900838335818137628) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 8855464099248444571744) (lf 14698586323) (lf 14698586323)) (node (lf 679987) (lf 8191237151226128269324) (lf 679987) (lf 679987))) (node (node (lf 117110136348821) (lf 1144014369970962486) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387137825643986964) (lf 9371927868729675431980) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 1103489671851704356) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7231862349700968775702) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 810733698323546136) (lf 1302559) (lf 1302559)) (node (lf 12953460897) (lf 8855464075059188760628) (lf 12953460897) (lf 12953460897)) (node (lf 15772459235) (lf 6051207670890045292552) (lf 15772459235) (lf 15772459235)) (node (lf 3309875) (lf 7674638256163890004000) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122439) (lf 3473785) (lf 972878686393663536) (lf 1122439)) (node (lf 99517413499013) (lf 1117024657037197336) (lf 99517413499013) (lf 99517413499013)) (node (lf 129755929673868) (lf 9372026958916594040896) (lf 129755929673868) (lf 129755929673868)) (node (lf 69826572574823) (lf 5534689831825006821388) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436088337) (lf 954857684640038923) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 8855491083462813499420) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 9371999957110039068772) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007221) (lf 7969669061156398088212) (lf 2007221) (lf 2007221))) (node (node (lf 86871553228934) (lf 1144019866924613643) (lf 86871553228934) (lf 86871553228934)) (node (lf 12416639127) (lf 8855491092258906521644) (lf 12416639127) (lf 12416639127)) (node (lf 1826911) (lf 134703329247300) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 7969786155846221561878) (lf 3244303) (lf 3244303))) (node (node (lf 1826975) (lf 1026915279751708696) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 8412580088802280210486) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 6493974564656153624584) (lf 15906676933) (lf 15906676933)) (node (lf 3195211) (lf 7674737335355692335136) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1400971) (lf 125353386082315) (lf 1071964475802632260) (lf 1400971)) (node (lf 12416508041) (lf 7084360458003596869660) (lf 12416508041) (lf 12416508041)) (node (lf 16040730831) (lf 8855464092651374805076) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 6272568601973985820684) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3422724115) (lf 1116987273641295883) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446957) (lf 9371756731943835041836) (lf 62126769446957) (lf 62126769446957)) (node (lf 7986536471) (lf 1103472077786349576) (lf 7986536471) (lf 7986536471)) (node (lf 17114783927) (lf 828759098391920660) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330573015638421454856) (lf 1026943869403299936) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1466539) (lf 7822284277342989189172) (lf 1466539) (lf 1466539)) (node (lf 1008928926708908190) (lf 1103503968992739416) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195163) (lf 8191246163922941165590) (lf 3195163) (lf 3195163))) (node (node (lf 106113677910173) (lf 954863182198259736) (lf 106113677910173) (lf 106113677910173)) (node (lf 6912860231) (lf 8855419040162426601526) (lf 6912860231) (lf 6912860231)) (node (lf 16577781959) (lf 6272640657369000624136) (lf 16577781959) (lf 16577781959)) (node (lf 3490135) (lf 7305793448880598712356) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p36162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cb6396800aa2f7016c8bd52138382484a8f6c47b23d90bce03f82f2a1e7019487950fb81e643ea1a5c6df069509e60318278855f01fc15744e58dba13920b2c06102c9027603d809c82bf01840af45e58db61792275c6dd09d5139e36e84e689c71b7427144e98dba13a21a4c6df06910d3636f834c868f1b7c1a347138db21c4a0cbc07d032d101e03284068813019420451178dbe445a889c3d722254866023910083eb1e440fa52178ca21c5a90ac1cf02bb01840ae521380ea03f40cd8184a423172c014520f821605860308160a36f03648db520d88aa1c5a905c1cf02c701840b1519b81ca01ec873809ca20f195416a47ada3361eb2037c5a1220d0106020805f00dd101600b8025080948262d184aaa40f074c2cf820e881701942055205857e091a901c0f309554806388853aa3ff167c0e98584a3fb44742c251fb8c920b5a3f2c7cd0fc947e63a7877d90ca1df28fbc0fb02ce056a8bcc02500220fe287ac04721e91d8615f80d322f109b602d826c815f1d8405751d38016474c04251f581ea11ec06551f381ea47c623e80caa3a7474c3a951efa3520222186c30d019547b603186010811208e2f7884b10451eee3dd80aea2f70b948bd51eb81ea47aa3efc8670fbd47ae03f82eb01950c6e18d80ca8887020422151e9848e0e1c18051e788fa161a8f2c48b0b0d477e8ef8442a3c700b404451e18e8e1eba8efc01b01951d963b280aea3a72154398475b8eb602ba8bed17d04d9212e434884b0d811e9e8e987a6a313015c018806c800305b406b82e100011dd602b91868003015c000880b0f4e09ac00480032311000602b874b0eea00023ddc7bb04e1462e00580af23161cba8eec06103ba057a8d4d1a9015d1d763ae80aea3b71d1c3a951d9896a15842a351d78ac2330a14dc077053547563f487cd0eb11ec63d891d390161d5a8d9c6e30aca1cfa166c07b01ce0b348d947cf90b61f3a39cc7390fd147468e789f71732048c54551cfa39e04840938ab8a39f28a409489caa39b12c429391728e7b1cf43f951cba25a16528e4c6e30e11471e437880390d2200a42dc85d10b51d8e3b180aea38b1ffc40a88748fdb21a43f651c389461aca8e0c6ed0ad21c7a8c9c0e523251da63b488670e8946fe23f80caa34b038c8d24843816a02ec42147ab90ca1eaa3d1c8550f4546f63c8874790aa1d1a8dbc05b236d46ee07985a3042946e61e88460a36f00bc036475190ce1d423dac7b5060546d68708816a3071b048c18816a367012c04e51b190ce1eb23ddc7bb0f4546be10483c2a347016c8d151ad838206748d5c0af010e46a63ad88650e9d469e06982bf0605469603d804101391ce605787390ec91d7e3af80aea347088413651a180864402000c06d0002056a8cfc085060246763a8919b90ce1eda8ccc081232f11e406547738ee602ba3b8c8550ee11eee42a875e8ee71d843b9815a8e6f1cdc3dd51958cc62bda8c9c07b0366210a3b7c8650edd464602c803101ae05b48c3c06d22ef02bc8bb87428f0720dc3c1479fa30e1e7a8c7c8650f3d1dfe433877ea31b120c2c3518b90ce1d720aec10b02b946260ad806d0ede461e4328742a30b219c3b4518390da2122888c0812221460639b87a6a2ff21bc415c869105545f63d380af0e6e1d8a8bdc22104d545e618087b5815e1ed48bbc8650eb5210e024809c8e771cec421406f81c601ba898c6e30e821c72872c48d08b11f2637190e48e7f14a424a913084671cfc3e44231846208cc36b5175892a164a8b9c4d310d71fcc385873d8e7a21823a0c74110d545c60f68594a2df0244230516d8dca1c1a8b5c6e30e3d1f0643487c0a2cf1b7c8b347418e82215c38551698de210042805167865a0d228b2c6fb0db20dc438951638dc61c2a8b0c22b0051457e2ca84af102245763f784d2a2b71bbc38f47c590da1f128acc51f0e15455e32f8401217545562888401217d454e0ac8358a2a31b641bd8712909b2134360514f894e1aca3f7c85d0fdd45360ac817a8ef31cf43bc514b8fd620064368800a29320044368856a28f1b04402885d1099451628091438fd61fde43687f6861f0c8c18780caa2831a9438b513f8122081c0dc513d840a02440dc513b8dea145489cc1590a0544de362871685e70bcc15751358c8e10fc22c51338e361a6c435886d107944c6383912f8b2644b642d885d102144ae2859129895e1342893cebd057e4192892c385224701fc11482f5055d4486040848107ae110a88fc6df06ea0d1a88ec0b9018e083a201c06508051dce41b8772a237101488cc5f70bfe1b5a88bc32f068d445605e80c3005108ae115822d0dad444e0328481080544462418442a21f1c4429e510d81d6073c106510b8916032a884c1110991441e23e910583a615fa881c4650935165e2b28596a20303ac87fc05f00dd085e08581448423085c05a8210a1fb1b6437b8712a1f7168487cc47d095543de37b86fd0c35160603283cf080915f62c080c70af943d602f80ef00dd43ce23d8402a1e31ba4296870aa1df1b1c38b50ed8e121754875c859103321a440c50e98d8e439e32a8716a1cb1c2438e90e390ae4386436886aa1bf1b9c28d870aa1bb1ba438550db98560e2459750d987160e4458f50d7955a0e2453b50d58982130c01450d385fe1a8a868c561096a1512867c4010841) (ReplayFast.packedGroup 6 0x6ea96ed28b239226aa96bc8290c554b562af916aa53b0fd42f24789a53a1e244b9811d0e2e1b744b288a30a4e4b1a3c4c789253b4b5c94e4789a5aa1e244c187171a332204038807500e61b7c4888387071e0e344a888c111da06442ab8d1907320e5c2b7808f01954b6e36f8716a5b30a9c1c252d78f12260c94589ab0dc601e403b8647133e196c967882d105220ac42d8873107e1c6c2af869b0e0e123428385a4a5ab047494589ab0dc612b425f89650a1a45ca968c99f259f196c31452bb8b7e18ea95bc6c90e2d1e2695d89650a3e047495b811d0f124aec4b2851f259e4b1c4b9807900ee164c2af92d110b21fb441584d30d7618ac4cf92d3887e1552968d28b13564aec4b2851f22c54b3e94589ab095a134c3f6856925994aee3c4928b13564aec25f92ad12e6200c2b28513259b203c2c952bba5764b3446081ed11454b363c4928b13561b8c451852d0e16218440985930abe15944b992bf8322155a95dc789251626ac37188a30a5a166c954d12d0e151e26289928b13561b8c383885910ae438438f92bb12ca200c9568789023a4a2c4d5807500e6157c2b2858f12e606ac95485568a9315942a452ad80ea01e425684bf25594aee246811d00f201dc28f92c712e64aec40787ed1056134c26c86bb07c64afa95dc51f251626ac37192bb0b1e4b2e9608706a5931b8c43552c780ea01e493a84b122bb457440252c58c921c5a95fd135257d4b0e37192c190ae438438f52bf8c56267a95dc51f2576165295ec31f07854aee945856913554ae636d9216a56f203c40887ed10b6134c35b870aa56b04f427452b38b86170401452b18a3e134c268811d07c64abe0de846103c212342cd431b897e1552184c30906354ab62a589728cf319ec33c80cb255612a42d452ab840e080406552a983222302953c13f06954a9612e8346a54712d42a552a192e649d44b25293854e18f2945d2930e2e1b7c488838725154a7e18c86b2a53b19344d0529b84520aba94cc6470ca2267c94a8992a52f0dd488b529580f201dc93c52938caa23b41c4928aa52318ac947c707251b216c416528b87362542944c1910e4e155a943c6c30e2d4a168ec9283900a4a0642d870aa4ff11f493ec4a9019549ee03c80770c96190c4c9899f24f316cc3155277890a1a3a93ac4b10a95001e3af800704d949ce03c84710eb549c603d80e5019549be89e80cb00f606e28dcd1b90885492e079924aa3e3074c07991f0a4db0694042526b81a600e44285269a0ca41b420e9060a0cb104420b9064a4cf01f42ba85710196005c0cb52378caa117a908c645246d43160ed815e8d571aac25550b38b9a4842857c47d0b091816302846908e642ba302d0c508ce42ca301c6030c0a1b5a353c6a70649499636e8716a1b3067486c526385de0c92930c3db07b21b5a886c1bb2219497e33c872a8f3f086c8c4879f04d549761968346a4b711a43ad5259879e43ca92bc5a104291b06360823306b149563238640a4a7190c928c6710c7d1abe3578716a49f033c926c02d00d9492e2d08212830b040c0c252498c9a1c5a887c5a3221d491e1cc80caa48b0bbc0ef91f2a487077c88552418ce6032a91fc15f247b0094201523b83ee1e3e04387510f1d48861ea83f88f7f122c91043cd879a1efa885c2fb221548e62438408a46f16fc32052358ed61d4a919c6430c8148c6085815ea45f489c25551bda37a07da916c3cf2457121c20152218e52488286cc2bb21b148a61fc865108b9489e3568716a3eb0b7c8fa91b6a44b0f3c20151f5a3ea1d0a911c6d90e2d488617d8692a43f008c13151f5844247d290ec35f2437076c0b142d185a21c5a8fbc4570e2d47d63d5829e808b011487f51ef88f6102a8f1c6470e2d46b639482fb0765467e2f183f8a3371ffc3e551918e8e01b28bec5e322370f3c1fc50d9806e087404287b105390f561ea83d30dad435e262855a90db204c2c9486985c2219e0698037057e214a432c0490366466a42ec7a123620a7a42ac7a304d5214e039919e8ec301cc3b0485180e647ba427c05b22f91eee02d87ba909b03448d6484980ca446a422c04321fd20ee0e191909073070c8fb483780ca47d2000c1c3000120d603991e280db015c036418580ea0612135c05b04d502260398088811701cc045429d80ee0a720c3c075030d062603a8188810b01cc042443180f210c2137c05b04dd09c602d827082b701640ad442f80f210ba043c073010d0a7e03b829e886701e4219482fa1b2435a412c85d1099206e42e88248ff721743fd47c790ba1f1a3bbc85d0eed205642e881a8f1321a43c4473190aa1cc23ccc8550f311dae42a876a8eb721943ad472d90ca1cb23eec86510691f4e43287dc8fa31f4c3e847c38fa61f0a3c5c7d30f151dee3e9877a902720544094809902a20223ffc8150ffd1fce40a87f28fb720543ed43cd908a0f32414c845105d209e42288268fb321143ec481d908a20723dec86d0f7920864368828901721b441047cd8f9a20ea3f4c7cd0fd11cd640587348fab202c41c479d90161e721c9c83707250cae41b832a8f2720dc3c9472f90ce1cba3cbc8670f2d1b0642986c08f97214436047bf909e1b023dec8490d810f363ea83cc87271f2c1c9432b8f7a0caa39ac7bf0655002e39a800a8e671ccc00547318e62002a397c72f0015)) (q (ReplayFast.packedGroup 6 0x20743e185d9067f1af419f53c587d64f0e2d985d2a7830744983499f8aca267c35d86b7277f18948bf871a933f15944cf93b4a77b14749ddc3eb25d9133635d84cd0bb14ee621f845ea5d3196c2d992e90c494ede199813906954ed62b28544a76719642dc8624a763195404d82d6a0ff41fc71c841121114ebe701901d275b104480f53ab902a21029d4c07b00fe194c13082d8a74f1fac3fb8502a74b15849d05229810201ec010800f2452116a9d1c11d09a54e860ac8f6aa73f1aa4255539da1c21c729cbc08100fe484403d8021001e191c9cb48638c86218a9cdc7f309a14e663fb913a9dc33b94770819d1cd94e5e1fc845ea4a301ec03f831924a14e3603d807d27194e5633687d50ec54e4e12090eca72316cc2ea538f810201f42b88558a71b08240dc538b8dd247329c4c521270f12c42695385810201f49be53838dea454a9c0c4af0a1e134a9bfc07b00fa06e29bec4bf0ab54dee2af8546a6f317d436b52518c9e0b5a431c08100fe4942119c6e906b21c2c1198862a6ef15942a3521580f601f40dc921503754dd62b293738cb6425a9b8c82510e14dbe33886b2a6db1ad435d8500846b08d411b86d6a6d71b5c11b8384a6d34344289856126cf200c4078594a6cb01dc16f8762a6c7167c2c2536180b6086c396535f80f211bc3ad535d81a603746c4535b8436091a9acd3590b1616447ec5359a156163c7eb53578c3a0aba9aac6eb0e394d4e078935183a2032a9a7c44b0e2d4d360e980caa69741ec20d908ea6933c2c20d8f06a68f122420453458712312a9a1c38916994d065aa838918a14cfe62a838916b54cf662e933b87122d9299ccb610712316299bc4b10a8d4cd62ed9333a1d61c22998cb69265f0e24630532da63e30e2995cc3b07122cfa994cb31264f0e2461653258b661762991d307019601f41c2532198520e24596531f87122cf298ed28d0c4d4c6e34e93198e76217a8e9c8590fda134a707c7ef105936e65bb838717c5367e02c80790c42367c7268e0f1b72034c01a82b70796088407d91d2a62f471c2a346b982d205dc7af435b81e6039473a435586aa1ae41ad531585660a6a989c02d010d4c462a1842e8f630adc3d8530f883e106c7b9530d809e05223d8c0850f620a6a985c621086106160e38184a2bf00dc8af5309a3221d4a925c0cf005a492c0cc8086a60f01fc17a80caa60b191c31e53038e5e1d128f0d1e105354c0615b92ff84420a6a97ec05300514bee2e387010dad4a6605c80b70e521a42945c3170caa49ee04982d68f5b0b7c18087ad0535467632885e4853b0b7c10e82b30539457e15f8089233a0c0a86bc699060926ae0ea811302c92696240927a93431bec1b68712933f202443a88071052196c31289938d6a1c6a4c1c09b037925464a883c292e723b42b487eb12cb438438d4951a48a16b249bc50922bd24462d885d491db12bc28484d29183202c40b4789895e1e22440c5090ad24704419c5950f17204c43a47898a12470426987ef10e1152618883c2859f0de41a4425384aa0d1a0a6c6e32399051e0a68011028d06ae0398075251626ac3c489a50a922304440883310521e2c439838b07220e3c4a888ed12220ddc1979117069204740d581e107860e541678319126e094c4d086ef133e228e32d871c91034a642a488c10f1226941c58391071e094c4a888ed1222267c1bb832f252a0d1c130899284a715244608789134a2204038838b07220e3c4a888ed12220ddc19782a706920d1c1cc8385009e094c0868029032e172c22086408a93228c86b8973251626ac03a807912ca260c2a492f9901221d48e049658f12269486b8973251626ac03a80790a622594376856d24ea4bde40488750e3d435e3c489a50db2435c38b52f185ea0eca86bc65521ad4b4625f84e2a1af4b443c489a5110201c44768389071a25444888377026a04ec0c8832f222e0e1411491250c66435c01452d18f12269436c92d10e2d4b762988d18a55b1b6492452a18c861c5a93dc3d70815228e97892ad130649ec3c489a500ea0e441c4838d25ba23044a8891112ca04d48b292a10a3a228c49b8973032205840ac8f2aa55b1e244d2888100e24ab4476839107120e344608951122208241bb85ad0b4e49141e152f58db2439a978c8ed255b195495652e98ba64b8640a882ca54301d403c92a124e94b761c8838d118204fc488527b8f12269436c871724f6259403c807525ba49d44b992d18caa4b4296ed27b25422592968d2e111d94a86403882925420fac9688992a55b1e2491189a4a54320143f7912aa4f734644b9928b1356139425692ad100a1bb42b687fb24f6140c3668789134a1c4c3c489a5114605641b98936a4f714644514d358aca165268cc4bf09c91e263c4885925b91e26974899310561e2494a899e8f1320ac978927b100601d403c878913061c5c36386dd1a324a823c4c82b25e249ec4018789251626ac03a80790a9225cc97088ed1a6a1c5a979c32f070934d603a80770dbe24441c788c1054e064469a52f1a5d24bbe382861aa5db1fb440c85d30d7613422a6c56d0a994bae25f84e8a5d34b7442c882b25a34b9c94589ab00f201dc325864525a22682973c6db0e2d4b96130834aa5c70cbc1a552af81364aba970c389071a0e444a8891111820cbc0c88349077a06da96fc09b0322) (q (ReplayFast.packedGroup 6 0x18c7ea902d28aa083c1e081b320c60ed40cc88691d753bd64629453082e44bc77a50c9851e41c27f4c26d069e432277ad453082e3bd4a2888c5124a030c059945709560a2c807828f20e222a4031903705c201847c080bf016605b47f4820f042a06640d983b510ce3b2aa2bd453124a184420089a2a15b42949cf90aca8a7144446280c30166019485b8d75245d50de30884aa9e071ca44574ef5918a030c05980651dea3c7425580651e3a349c9134ef5a8a2231420884171a4a502c78a945307ea3c0c1458ef49e073c0c792892528ae439c8978375286d515e0318efd05c2036410d80611dba02fca2a8eeb279600048c4834f0e86463c8d6826d0bd63c9aa2ac0bf01660852781c28f1e0544be897870ca8a7105c2088d25281651247914d258036003436e86db07f23492a28c8c5018602cca288f0b1a4648baa28c8c528a223142888d672816423aa28c92500ca14f427086dd28164fe2a20cf6102da3f1a8cfc01b001a467a91ad309010d3e360d292349d233a447c681a11d293a460d2819b1d212316462841b083e123c24a892500ca14ec6ba89978e2e4ae44cb542f82da3f4a4d6c06500c23ccc0b48ee8932f19344d689b5132e16cc9e4870ca8531b8c38d48f7887e18ea462c51100ca123c02f94451c91221632a809b08c1123e24a892508261034a2089b50e1a21643f6848f225625a2247c4150826017c247942f1c69125e25f857e891f249424a9441136a104c38688610ef222142068415091e125c05f80b300c6017ca1488f7118a382c72083f50c360a3c14585e71c5237f4170821b109e070c6f4944f877a0852462c925110a26d438688610ef2231447bc06300c2017c6e08dc702fe0fd40f4861b051e0a2c2f38dc3289636fa462c925136a1c34430881322e2231436e8779110a018c02f93fd030207840e188f71c0a485ca26c61b051e0a2c2f38e211bee512e10d93f091ef017ca23898311ee0a3c1458da9057a3692a24c9250a65511e270853ca883103420a841300be51047209445924a14eaa21c3cb085d510600d800d287218541fc539580c6017c70580551cba50741749394a8731934932543791fa246c120899aa85f1b749248415081a017c71684e100c237146d58507092a24944da870d10c2204ca1493fd82ce16529fbc8130b2948d60439235025d249605f80b300be4fdc49294390e224ff410a942f082a103471684e1282a50a43079400a85f1c44a029436a7fb019402f801b001a50bc71793fd286150be02f801b001a1054206942ea87f50c471753a78dea12bc9d384d4935b193432389aca87b16c42e9543b88363dbaa1cc93527ee50de30c9428a85f4ff47164dad80ca36b420a841b1e2536b6032805f1b5e10346d6541580c2017ca0a4935872a249438893f7285e24d420a841b00ca01847b1907702d213847845435827e24e2a19c1ed1e5d24e61978348926b249438893f700ca017ca198495286a24e43078935080238baa1ac159124a1c44030805f1b8950ce497806100be05646e2415182aa05448c55431882a106c83b542f8a6a2492a0dc1591f092496a1293f7285a506c1bd8373124950b6032805f1cb6105485e4925817e02cc10a806100be1864a14942b1b9e37a40ac8924a857019403084151efa05b47f05429913612544534269a3121d0c134875aa8470194031805f0826107c703541d80ca017c72e85eb1c91432605f8065216e17ac8d690c8a7ef4fdca11941d018602fc059806500c6018402f8215051e0a2c30986190956509472a8f81206e42dc8078fe920e205b4170887711420ffc41d54279e8a37f40b68faca84b1464288889aa8470deca0e542180ca018402f8e5b1ba213c4725541da7ee017ca0d8e3727ee506ca0e541f80ca030c05984ab218e105c85c541d80ca424c20b9086a837030c05f87130dee1612a0cce3502de3712a0ad413282a36ac030805f282f059c6e2541580c2504c02f8de0a827504c0b681731dad504e77281691e5d50466e681671b65503e0b48f669f9f05b47e7540d818602cc32684aaa81702cc061922e92cb0dec10a480d92ca2032436c71f10da21d2a04d4070e2d4fde38893f6a80f003400c86510caa098a9fdc191036d249649781f31249223e44a8387111d4f2e0b681731db91da6097876900d922e645c93caa7ef4fec06180b300ca018402f86130c3212ac7b390831c6650040b48f0b09c24fdaa02c06500c2017c7b18e2f280705b47e45401880222829fdc01b001a186430b83f9018602cc25593faa7ff4fdc71953fd8c2e0fe29fdc05f1c6601949fcd08327ef104483c53f590964b328cdc6f1233645a29f9c5930fee20329cfc0c301664e7a8a1c4af27e6450c89d53f3824e23b29f8c2e1109d4fbe36886d504714fb60ea815ea7d7086c9f4c2e904d94f9e27181488817445420553e58912102a9f1c0b9016e1ca434a53e185c6034c3af53df8a8606223d8c2df0f614f7602c81cb0ec54f6e07281af01394f661ef86d6a7af1b7c87353d5841612942d453d3894a4f4695585a8a79f20a440353cda372117255ad3cd279e271c0938ab4a79f04840948a24a79b27cc543812317294f2e44488970252223a45cd3cb1166049c45c53cb8246048448353c990b220642e953c78cee1f0e37e872a8d7b1bec1b987128bb30fac26c87f10fea) (ReplayFast.packedGroup 6 0xd140cc80d702da070c4bf90068d3f0544052822513121674032801b001a1a7c43d943120f11a7e1128151014a26242ce859f1b661ddc2838ebf0dba14c4270871711521b9c43b80d700ca018c0308f0321363dc4816840107fa13dc383885f10ae1cec111945305d20b84854869f0d4a229a781c6e7082a1c1c42c885710321fdc9b685d31dc7194444f4ebf81ae01940308017001a05240a286df068a066438b8db71dc610547b78ebf1ffd3b8e06b80611ee2400475fc1c312fd36de00d800d0ca20fe26d9c0650036003443d8d6f9fa610547ea4989803600344c48d6f082a21ec6d8d0a70b463f626b7c0650036003484f887b89c221ea4c4c77700ca018400b800d01ae262484f90871efe13840e18149028a0d140cc897f2015262606b87770a0e018c0308415131235bc29884e110ee22a47ba907d206210041fe86e709ee1c1c42b822328a60b846d3c28f20cd35be0608017001a00644b08d6f20fa052438b834508aa195432390051d7e222c157828f057e0aec8204961803600344b0498981ae018400b800d214e3e0c27081c3233e0514808819912ff46f48c44777803600343bb84e112c34ae41fc477780ca01843bb8415213e3dbc2cf942e8eef1ddc8538f710b3e05b47ea47778b3a168c7ba816d1fb1182e83c859d20f9125e06180b3286d0546a228497014a24944c580c3017e01940318151082a105c3bb840113021b9c383885910be206439d81810c16161437e86090cae19dc34d89888c171844a0f41518c16125c05289251316089406180bf00c2017c6d98e5b1b9e054426f84011302161427b84ff0e4e1c1c36e806500c6216440c81810c121b5c33e8327130e212c2d983f512fd182e24b80a5124a262c06180b300c6017c4b085231b62382c6d38e41081a0fac72a860b12fd369e05289251316258429183e31b4d182e255939f0c1650744c04db1814a24944c589610a46125c20889611b4f369c38647778822105406180b300c6429481790ad1b6212aa24bc0a5124a262c06180b300ca017c3bb849712c2148ca248e49213a106c1f590b71b6e25fa24bd4450eee030c05f80651b6642f424b84e28eef0294112806500be1ddc2468ee309c236a46d98e49210a0a2c6d2828f20da3bf4a15889a9dfb02fc0598065041e08540cc81b3076a21a47624ee38036003443dc3f90ca217b23bbc0a5044a006c006887b07f2030c05989250eee36de30a84aa90f7029411289250eee030c059887b095536ce0528dad924a145c4c5477793160194a2387769b5301940319035284640ca6d2d009083e401a3bbc517216d08966d2822500ca017c6d787771e3a3c246d68d2700c23b6c0318efb014a02fc059889b02da3ba4145828f041e08547798f0103320ed4434871708ae39c26d2c22500ca017c6d787771e3a107c20d80db1b5a017c0328daf00c23b6c7908f1f0b3e3ba40b68f090e22018c77d88a91b4a14e26d3c8590fda13626d2c87700aa0fd444f86e70e0e216442b88190fee4db428085d7096e12e4018821b260646223bbc05f00ca08946d78f2100c23b6c6d2859d0b423c7c0b8841d1e26145c28588a9112e4b746d4845300ca3b8c77481b50eee39c26d2c0a5044a123406180b3124a262c25586150c2225fc4c08517124a262c372870710be215c3ec87f708420f8c1f5896109d212b48b44225844a10440528da51b4e3494a054db18bd618444c04da7882a02fc05980611dba3c2c44d816d289e3baa6d2c2250822105c20a80611b4a369c7858f230e22167c77580d72796018c77e80611dba21dc454840109ee13fc1fe870710ae088ca2982e91e4e44c47814da7818602fc032806300c216742d08f171dbe3bb40b694011b4e346427285870d9a1b4439486089b5302fc00b819708a606f26d3c01b001a18341fc4da59a4a3c9478c899b88a21c5a3bbc19d1111089602f8db7044a2494a12853b1b69089602f80631b4e01846d08dab0eee368c2788db50b3a36cc6d68467081a037c20084f709fe08944cd945300e601e46c2844d1b61266e02f80631b4e0b841478da8844b017c6da8dab0e22018c6d3821b044a088c6d2881710ae178c2eb87071335514e0e1884e8447089411187bc9deb1c1c6ebc7bd10ad1dde2cf85a10bbb36d42098db283030f8c2d785dd0ba625fa052c05f0b12231477a80a51b66503402f8cfb0e2d02962888589124a3bd4462806500be0294723940d28a63922052c5110302231477a80a5018602cc02f8dd709561dda6ebc05f1bae1dde1458dfa8303249477a805f0a7638d2052cef5124a231405285110b3220443bb818110b6515e38688a8a8a7499429e5451857e2142052c0c301663bd40528e4f8956375ea0685ed10f71b7491345ed802e003496d81488bd31c3421287db10c1054606180bf00be138c25f857f1cb6103c72140a5918a017c05285111ca9029602f88c51cae38cc4928507288e38fc1e3803f02a202941478e26814b018402f8dcd0386018c704821b01ba0294083415180be01cc03a88771b32375c0f681b110f5041e17080550eba1d8c9f8872f230217b42f48105020e09ac3de815110ae1c1c45440a580c6017c70482e100c2373406180bf00aa029423a83ff08da39641368e4f0f421cbc0818dd70aa644be39485829deb511477a484d80ea213275dc0bf0166)))) (q (q (ReplayFast.packedGroup 6 0x19402f828f12ba38647178e351a0e103c4cd8e2c9c3301940308dff210a38362778f629bff257420884171aee266c83d495d80ca25746d9cdb3082e10548474db3a10a107c84143ff9aea10746b441519ae6106c6b441078caa0c92052c10707fe029420a841702a236cc147908e9b67104420b8d7713362626147907a82a30ffc0528151020e26224d4c221109d262620884171aee26a44c44d77844a35b24d4c41708220304031806100aa006438b845121563dcc81790650b42111c06c82e11fae428c0e186550c8e115423682af1d7a35dc8264989882e104420a806300c2015481b8d7d214a423c7c090710e2e0a2c06c900f0062195422b8ecb057e262449f40a5820e0ffc0328061014a26a420e841f2136420c7bd8d73051605c48038717051e41ac32a845711160afc76149a99b5201940308055210a3df485b8d750836036c84e828b201200c438b828f20da4d3c32a845705c242c476284651351248617291a2814b0ffc083806100ca36cc7be8151124216847f0816d01ae421405288cb213a00cc036806100ca3df42d08fe1038605b406b8063206a030405f80b300aa1d0c3a4879303ee07ec0cc83b5051e41b41708001069e0ecc8d69267217e3e8c939819d216211247624db382a2041c1ff89210b42030c06080651b66501425188a70a2e22a438986f90dee1a4c45088af0cbe42226d9c3ff083a054408389210b42029403288cb1fa636cc14792689b6701940308f6f038605b406b8d6900c640ac000834f1b660ed40fd87170f2211543a3924d1d7136ce032806320560b846b480c1017e015400c91ad21421c5c22386550c8e115484c82af1d7211c48258d77805a17b2689c2ff111525a64a082ff12d126e606c806500c63fc47518031057e4c2441a492180ca42f46bb841d083e427c4cd90b887ff041c032805f124225741ff8e491b52391c20c8e3b00be01941458df900c237246858e4700aa1c5c1478e23269e115c32a80e105c239146ca8465006e26a615f897f931221421ffc95d00be018c030805512fe34446e78e0b1caa1034720828b1bfa086c38b828f1c52115c32a80e105c2366c01b82bf07fe26260ab888a92ff017c030841309e237324aec06500be38bc71a84131c652486083806500c2017c4908e2f1b8a13c471a493b881e388a496c64f0e2d24860a8810728421684030805f11960a2c496893b1b9e37a46fe8e41038600fc1478e2901ba248438b493f85c2086c15f83ff90a202241ff87530f4609b2490c06300be382c17080651c92030402a8019088e195432384551ca20abc6cd846d124124ee0a881072842232c496828b0b420304032806100be006449d8dc91bca05bc1478e230e2e19543238455055e365434f888a92771684030805f081e371c6f181c3051e388406e871700be018c70282e11bee030402a8019088e195432384551c7a0abc6c9846d0d3e00dc428492d80ca017c6888d0b081e3422490c69f10a1232e22888c7844a1c5a43dc06300be0b8416f8dfe8d3f0adc15f8df0844b006c00686dd0db60fe2083c151044a017c34f81070b3a168c71b8deb00be21ec1478e2a90f7018402f8dd10386037402f8d1303f2390c38b805f00c6383417080651c96030402a8019088e195432384551ca60abc6ce846d1c3a00e42f6c2b710a107e627085ec820f1a7c112805f003600340fc81071cae103443d8e42820f08940a8869f03f2167c083840d00be006c00688c7119621ec71648c780c6017c00d800d10f638122f6c8c70bd9232e030805f1132231c6e38de30386037c388846700be232c70a80770ca21934a2648cb8182017c00c88cb055e190c3228633289a01e471e48cb8ca6193c165944d00e6364a463c4e11b6d0f1e00b800d0dbe0f1a44cd2db002e00349328148878f1b740a441078d3e017c687871703f21a7c02f822502a238cc24884e11c7e0f1c0308dcd0b3e379c0e1871100c6382428380c10032195432382af051e0a2c70c8e271bf601dc11080dd007e0ff408344918e2214e20fcc69f00ca017c72381f90d3e017c0328e2f0e22392c0308dc90a0e030c05f8587092222a40ac83a912751246373870710ae1fdc28084b5113205641d4892c83f3017c34f806500c237240318e071c5e0544725859f1bca070c388857112fe14fc0a9815903f224ec248895903d6231c147828b1c4637e4170821b04d61e840c8877f03123752248c05f00ca0dbc71741f980be1a7c03285071c5e0544725859f1bca1c442b8897f0a721b9c383885f10ae209c87087f726da017c03280631c0e38bc0fc82e1051e388a0fcc05f00ca01846e481591c9626240a8857101be070c7178225014a015400b800d0e3e24fc248875b0f1a232c490814303320e1c0fc48cb827e0da446581eb12b9124623584910bde26e430889a89313019402f807900ea39142a98dd492ff22a445786a58dce4b048e4469f8a0e054411280a500ca018434f841b08221a9436e853109ba25fc85c8f7b0b3e3f7c0b688a90dce1c1c42b90e10fee140425a88990ae21c7c457497f8a0e0194030859d0b463dfc7f1816d11521b9c38388570fee140425a88990aaa1dde22387168d4b104420d83e300ca0184352859d0b463dfc7f18d7702da225c38b83eb1dc51a960328061002e00349fc90b91ef6167c0a481451fbe) (ReplayFast.packedGroup 6 0x258403481f909da019402f8e2f1c5a378420685a31c65258603480a512c2352a75dc3831ba5352e02f80651c5e018427d8dc492c30b2c03481f9014a33ec4b0806500be38ec75d8d95007203440e281e10abe352c2d44ebb83c2157c727d20d0b51352e38b8d278182019402f8055003219543238447055e391470b846f05ca214415b82bb1c460a146fc4961814a157c0f081f900d2349c2d482cb038a11544b0489985c22262693c06919f61c5a692c06100be371c2068dcc99f7017c00b800d0dbe1b740a48cfa932f4c6434d496189f6181244cc2e51c21108638a85a9244e1082302c06100be01546e38d8700720344145828f1b7e24fc6e142cb80d207e427680a500ca018c030805f1c0e380c6e08e0508e6072c2068e090b46377402f80631a02030402a80190e2e0a2c14786550c8e11546f78e01055e363401f80dd10f65142034c4ed00ca018c03080690596106c302901f1df63d2c8198d4b132e168c7d8816d0e2e0a2c14784551372406a302c0690c0a019444c8d270e2d22860a88716910f05b4441d1bd00d9181603488830c0a088410d80c100ca006414586550c8e0abc7f94883859600cc20d806903f213b405280c100ca018402a801927f23d8c22384fd03964204a028fc90caa191c03c846f01ae0abc82282e5230d21fe3a1806c8c0b13b438882cb006601a428380a501820194030801905160a3c302887f0d5a111c32a86510c8e1154157861b09e6179c4418f5b1f7640f483481cb01ae0b94237884e9107019403080d905c209b43d0918f23021d443a1806d11063d043ec8e8691074f740b6846f1fb921fe2af85a90a751816165841b00d213b403284fd200e41ac165841b00c201a403284ed09fa3dec0198507014a157c06c82e10c9a10842f3860d04da1e848c0875109e64f742378605089e3b0c3ecc2bf011113f62d1940c89e7221c43f870d10b2191c415929511051086328861a8597029427681f900d2019483b8f130842480484d84f31fa635a438b846901b601847b781cb00c640ac27e8159051e418417082cb04d6086c1458ffe85970194031902b05c201543d191810ebe4d94039904b1d720b2c8c944fd83f201a403280611ede029427a84fd09da41dc210909b1ad21c5c38884690396018c815850711521c1c42b82230c9a21dc03280db00c640ac147906127e219442f3861a89e7157c0f085a8884307e40348421281a01946b48716884307e4034806500c23dbc27685a31fa605b424690770a0e108438884978fb222a41e3c85f0e1901a60fc84ed00ca01842088415092e0f1c03493f912c23d82034c415082202940fc806100d213ec7b84069878e125c20881f909da01842d180691db205b4773406989da0f1c2d1849700d601a420881f9014a13cc27d80a489e7018c03080551e923cc40e2889908aa3a14145828f1e7e24fc7ac43c7892e105420881f900c2228427983c702da265c7b843c7878e265c75d9001068a50224cbc0c30166393a450c06527f2357ca054497814a13b40fc8411082a13ec24b44f9851e418a279cd2528163c5224bc4730a0e030c059806300c23d847b88f490e2221dc45484970956229c38685a310be215c798873b01ae0714a0085e709f213cc11193f10d45125e03080631e92128c3548f770bd6125c450496182da092e2d18fc683f313b40fc824a8ecb018402f81c5039636f2125c0a5049613b44b08765132e13ec0308edd08a6168c72f8ecf038a3afc1478ed49d7f018402f8da1019e00b40318ed300aa24fc1458ed0932f1d941258225014a018427d940b1db91d96052824b00c2017c20a84fb1b411ce639c849a8497258411283e309da141c052806511963afc78e8711049612544cb424b80ca017c6d78efd0e22018476d81cb08d2036c0318efb00aa3b8c3af87650f321e8c3f4824b09361a5c30d85e7051609b410d8ef2849717442f18ef30062086c125883b04d60cec774834f077a0df277ec06300ca3bec170828f1e013b8e032807300f239c42268f1a9d7f07e42764ebd8cbe17ba729c73d0e19387632f935492c308944cd84ed00ca017c4b084e11c3336ac78484151e1538367068e2f083a41da706c417081e38b2689c41120f521f6373870a8bbb163c44d44ed814a018402f8e1909da177443e8d131ca6157c2d294249a27019402f80611c3a392243ec95d00ca0184689887d083e13bc7bd487d80ca36a42af8061216e41b47be846905c20a2c6d285a51dfa3f842c7887d1075344e0308417082a13ec7c044ed80c213b46898411082e35dc706899b1ee5383605284fb1a2713b403280631a2640d420e88cb2055344e276806500c2344c6978f7d083a266c7b74d139c3213b40328d1324d235644cd4d13814a072c27680c100ca015400c82e11a2605c46ba871708a242749068447246e3b14858864708de0abc9358dff856e4142689c4ed014a37fc706855f09de01946ba85a70e2e0ef444a86ad0caa344c4534e0d818602cc03284ab284a38346ba92269c1b509406180b3095610446bb92269bff13b40328e0d1bfe4212706c065014a018420b8e0c89db0294032806100be13b47248e5389f6373a71ec05f1a221c5a276c0a500ca018402f84ed1c3b13bc6e445dd80ca177470e8f1f083e3c7270ec417082a3c8a2eec06500be17746d74e19814a)) (q (ReplayFast.packedGroup 6 0x3dea0f2c28f00ca0474060801903ca07e493481fd09d60f3422a86ad0ca2195432382af07ca0ffc47488dd07d6142c84e43ff80ca25a42858dff1d890f96104837511710f3603281e50e2d07f603281e5281507e627e871683cb1b7488783fe820f0304059864d020d02a6054841f083a426a054d09d083642da004c06500123f24054828f1f7502a603480650012018c7d88fc9023a02944d691b705c21d0c3d580a903ca3a54748838326023ee20f2c069014a00240328fc90152066408e89ad00c63ec48db874b0e6e0b8406c80b3001a0274158838b060102a603280611e6603ec08e89ad00c63ec48db87430e8a1e5c8c2875101b200bc09784cb01523f7c0f28fd307ca021c74a828b1f524d8403c84491fb907960328453010e3a52054c06300ca3ec406c80b300360034246841b1ade467c1fc8fa90ba2086c04382491d2a0ac4159809d1f720e0c0db400980d20294017806500c6018406b8173084207941e681f9015202ac0e18f631e963dec7ad841b083e10a48db8f6f1efa1d0c3a287490e9a1c448c791850f2e1e4c3f481fd096e132c097800901fe09ac11988a8896f018403280631e96006c006919f07f23d042e8821b09360bfc12441f9814a01a40b980d7005e01940318061096e40cc7bd906b01f646dc3a28887230a162409781f9099614d485b44b7814a01a40b980d7005e10a444143cd83ca029406b8069005e019403083cd08520a3c4448f628853162467d43cd884201941479082859b132c29a41e588420294034817301ae02cc0328063001a06640d2819b03ca40cc7618fa1013a0ac41e682cd058a401c827918904360b948f043cd80ca018c819906b1a9646dc3a187ab07064bfc82741e580d206940cc80a502e6035c03280b300c6018402a800d083634bc1e68f631e963a1c7b7809d089a0ac41478f791eb6352c03c8465236e1d0c3a5875b0e6e079418043cd833201a4052841b1a5e069403280b300c600341e6901f1d4640ac04e845707060a3c14582d4879b070c03480fb0332029420d8d2f034a05cc06b802f00ca01544508eb3051e3abc6a591b700021d0c3a2835306a20e0c753807723ea17b43ad84b7085216ec1e648a1884202946d680b3001a027432a8065089a22826d6c0b3001a027432a88c708b1352e03282e105ca34de1c1903c9a5f066c0b980d700ca018c03080551d223e4c7cc8f291f3a070c2268f9f051e01e42328f97117b46dc17091769113070c44344f399f622f2210c4f3038601840328d2f014a01a40b9811d1a6e1c5c2108455037a222269bc06100ca34bca0544f3814a01a40b980d7005e13cca068d371a961c5a6cfd1db236d352e08e806500c21b6c1128d2f1ad234740de80fb034a3e341f588be9a6f503403284530e2e1b7436c8d69083a14cc6ba44f3814a01a40b980d7005e13cc693d1910f2113ce2c480a500d205cc06b81f70843019403480a51a4e06940308e8701f6018c7518eb302e6035c0178d3708a23ae420e8ec50b3a1c44210844705161834760806d1d3a13cc1e493610e8534de0328d1d0e2d349e0cd819900ca02fc00b84531a4e065c69b8d69241934de2248065083a48343638d750b3a1552693c0651a6e483267dc58f118917760d285dc91e302cc00682c9013917b603b82210e5d17760688086892304740de40a580d2017c03280611b9238bc05285dd1c8e124472484ef0832392c2f68e3a8d4f00d40d0812e8bdb018c032805f1c0e01846e48d0b023a030c06080bf0166006438b828f1b6e388c68c84e505c2161c8748647269e115c2f682af1c8a36540e38e171baa0adc394926711e206646cf45ed80be01947238d0b023a030402a80190e2e0a3c6db8e2309ca03848748647269e115c1578e451b2a385c23280350bd9124602f80650bba391c052806900c2372407d8e2f1a1612440ac816702ae37942cf8e4b0e2e1954234806300ca017c70380c1016633ec69382e105d2388c1de86a71c99349e693806300ca017c70380c100aa0064057875f0f061e8c8bd8e17055e18cc72293df07063752693c0c100ca017c00c807700f2385c7228633055d33ee06080b300ca017c0708e230c9a0f04192449180be01940528e2f092214c402f80651a161c5c45486e700ca017c06080190ca21954323889f1116229415785b31c2e0ae4876462f834a48ea2eec06900be01940308dc9014a17746f2816701f604743178e490a16225c27584531b2a259601a80d11f1918be034805f00ca38bc02f80650b3a392c0308dc90386018c7038d0b051e388c06e920d0e2e365401a8d268bbb017c03280611b9216842d18e4b09de3922276c6d109d1029602f806500d2029471741f989de14446d640a580be01940308dc9017e02cca128e490a7624940528e4703f225946f241f982ce1772052c06500be342ca05406989da029490080c3014a02cc0fc84ab00d2017c683922683f301a40fc806500be18bc7178e2d081a38ca4b0c06500be21966f18de70e7310346f2462f89da029490042cb881a3822052c06903f213b405280c100ca018402f80550032162416589611a9633ec75f8e3b1bca37246d785a30e2e072c723886508d23654039803901aa0a3c71182e10e72214434c82b1056e393470b862f055d3afe75f85a31da3017c03084fb1b793afe27d8d249a97) (q (ReplayFast.packedGroup 6 0xef4a2a418180c6017c70582e102a1056e02f80e102a30a3c71440a980be3444004940b00be0542052c05f1a2201ac0048069017e02cc0b38de9014a39042068e55015208540a8c5a109f6396a054c11d281613ac1f240a580be01a40b38de900d602fc059944f00d2047402f80a51a22030c05f80a90b4a1c5c6db8d190736161a054c00900be01a403581671bd2029472a846700c6382c05f80b300aa08340cc8e3d051e38a417080e108ae366c0ab8073006a46aa052c05f1a22266a035c06900be01ac05280a902d205ac71a40a9814a0024030805f1b8a105c7b440a580d201ac02f800900c202946e28d2b082210547b0899b281d0296034811d00d6505400480bf0166017c0b484fb1c6e167c10a89350a7501ae02f806b00c2371400484fb015201ac02f8009014a38cc2068e2d12ba141c0318e0300ca018471b859f091e24944c58151125e1a944c787290e4e38e41b385eb0da618244c04151924a262c02f8e3700c237140318e0300ca0d4c3528707131e21643948727103238e42f5898103021822054c06b00be0294719800908ce01a40308dc5018202fc05980551bc221dc0e180df0852226c054877110720d3c1fd84fb1c6e0544057879303f607dc1da819903360ecc9338dd282a321dc02f80611b8a03ec0318e0300aa0b841338e1f0e6200ec1438df48153017c0308dc50386018c70180550f221d7c0fb82e503363aec70940a580be01ac68380c3016648bc02f806100d6371400484f11c6a13ec2ce8e3680d701ac06c80cf0012105420880a520ba41640a88eac814b01ac06b80cf0012104420b80c30166029435884ab0152114c125907a81533a4c2d18eb6814b0194004841527f201ac0678eb51aca47da035c069005e01b403580a50152041e112934e815301a4004841500c23d9c07d806320461d148c28743005e0154845807907964d842f68ffb208e467c265812f0262066419d88f1280e1172052c06b014a1d143a887430fba01a40178009082e030c06080b300c6018400c815101523d1c7b48e830b4612ac9cf84450d2e1ac47b680891eca3d5c23a85eb05c619ac31082b10c3a0abc7a940a9844a002420b80c30166056c004940b0b4213ec84940a5919601a403088770e861dbc3a28009082a00bc03180551f963d9c8118839038603ec1fd83fd0e5e099c3ad406b80121054208841700c241ec7b0806b09f6182a035c0090822018c80e841520f21d2c39b87430fba463c06180c10166019402f801909564e7c34b86b120fe416423a85eb05c60c0c8d1866b05624d5c8214009818602cc03280a5001201ac6b080a9020e50c4841815b8b4648ba083c0a900d20184032806b1ec602940b48009005e056c84180db10fe01ac052806900c201947b18169005e0024054815b2106036c0fe859f210e072c2348d610492416c1df81070e2d09260328063203e0154170830083fb0294035806500d200bc00480611ec605a4054815b2106036c031901f00aa07f484381cb08d2092482d82e1236e1d0c180c75b00ee01d482283831f31092603580a500d201840328f6302d203ec01780090152056c84180db017e02cc1df82130332092426587688493006c00683f90c2e14ca0fec06b00ca0294034802f001201847b181690152056c84185070abe2494462898b03fa019482d81e1077e252c1dc87cf0e1907f6052806900c201940358f6302d200bc00480a902b6420c06d80fb00c6407c06180bf00be0bf417091b70e8a1d2c14a91850e6e467c265813126c60e1c39490d72111056e03080651ec6030c05f80b300aa168c0a884ab273e3acc22286970d62422403980cf210201b482d82e308e21d0c3a2874b0eb61d4439b81cb060a421c1da924a81530294030806500d63d8c6b080091b664214a0585a109de421a035c0a500d20194030828f015201ac0ad86b920da107c835806502a23abc067802f03fa1d1403641fd819e01940178751010e022414581a11fee3e5c15d8d3682b701ac054800900d2029401780650036003406c815b02d203ec0fe81511b520b848db87450e9646143cb87370516369410d830107f2174415e8248860302fc059800d099604bc0cc809d05620c041da820c83fb056c0b480d9005e01940fe8da9236e1d143a8828b079a3b0c20f8ec483fb11140b480d9044a00bc03687430e8a1d4414589b905c20f340fe922721f50f360328087011206843ec82b71f1e0e0c7f941fd80ca01547638ec103964d7a0adc0d9005e01940308f7d083e05dc7bd806d0e8a1d440a88e8701120afc1458f4082a30894906406b815201a40528009051e00bc032811d00c205440b4806b02b63d6a042c2bf04360b844338085076a1d4c3cc87a326b609ac19d834f06f9079611291f682b7018403280631e960a2c7a0821b05c21c4411280bf01660ef40ad820d069e066413587a10ea202148fb8e86810b0afc042415180d20024388811d051605441a7815b877a4b8c1be415191260dbc1b5888e815302940328069001207940a8871700120ef400480a500ca01a40f280a90e2207f40b488a901f6141c017811d017e02cc1068199112a1c3442b83cd0fee225c09784e90ece12b436a876f0dce14040e5815b069e0df4145834a879b1c3442c8819079a0e2444543cd8ca6192444f93c5114907f603280612876) (ReplayFast.packedGroup 6 0x33f4a054055800e00240348055014a1044080802f0b3a168c2c480610e2e48342288f311eea3a1406b8173038a18ba080c061044a34b2052c05500c2017c003806b001233f438b85a30b3a018402f8dd10eca36f40318dc108a2115430240558a0e018402f800700d60024034806300aa00340528dcd1b82119c388828f1b860384097844b1b9601e422b86550516361c6df8035057e086c47e8101111504be0038009118e0032080c2e108020fec37393f104da1c1c3d0885710c21cbc3fb8779020205fc0e28502814b0024003800d00d601a401784150e2201840318f4d044a0a2c7a1821b051e3d7406c82e10e2e19342ef861b08ae179c744826d0f4e1f62006c0611a4a104420a8f70800f002403280a5001a04bc208841502b605440038d6f0b3e07946d8400780d600240978411082a00340ad8063205a01a40b48055000e13e20a8c0a502a200220adc0a502b607e42d182ca82b70024052815100d204bc0b4800908220034052806b00c601542ce815b03ca40c4003818083cb13ec004415b89f63f62097c069001201ac052800d025e059c900805f02b625842cf81e5081a13ec72141e58b3e017c1e6415b80be168c2ce8ed11bd504be0528009025e05460f2853a825f0294035812f0e2222a2097c58910ee00340528507001201a408e806500c6017c38294010a7213ec27f84e90e0e1b34368885f10ae182439d90e10cae1c6c4578677114e1a6c34e848d081a07f4721812f0b3e378a006c0a50a0e01ac03483e3001a1c440a88167115217a40a880d700d200bc052806b0e22059c454887707c6141c07d800900aa50041fd84ff0e0e216440c806d0c1a1d0c44f872d0b6e174a0a8c0a500d61c440348009001a0c0411183e30a0e054424b842482a30294034800900d60034180822300c60544229828f0492167427d8fb51f863a6c06c815a849301a4004806b014a003418082230e22141c124430180d60294388800d044a141c004806903f20a2c180816907ca0926124912d28ad0f960b48877005e03ec031859f07f613ec81c901126c21d0c8db828f20e50c0603580a5044a07e4006800900be0c042cf83cd89f6395a180c22503f20a2c02f8dfb00c6382405f80b328aa083c38b828f076a0664713886908ae3662125c4b109a10926283859b1135088e031805f00aa05a46ee8de708a60a3c6c48ddf006a4d7418041e589f62492083c7410e350036034810702ce10a406f81c300760032097c16705c2092201dc0350c5d0036052806b0e2200341fa8538801b01a40838167014a01ac38888a910ee037c0048467082a141c07d801b001a0fe4265840107f613fc27b870710ae0a2c0f2803b0446092c9b08767034e04ba125c06300be0f32111c1c3044a018c02f944b23ee36320f2c06300be37bc14782231be60b84a294107814a01ac900810700121054052806b03ca167c233822500c6017c388828b0e2e193422b844b0bbe0a3c30d8d8d1b3a362c6c88d970bce072c10d80e105c201e442741e580be10540f28d88820f00242338415091a029403480fb00d6030402f8019010600d406a81072402092c22e86550c8e0abc1478ddf05160f92125c59f01aa020c2338415091a030400c845d0caa191c157807300c6017c02a828b051e0f947008e2b1c4a384444c81cb0796092a1f2c05f00aa21ec34f897e86030c0410d82e10fb224fc3a9815510a90f361478e008493037c0e1805504920edc0fd43538aa6065a180c28b1bb50b2e36e82678db214ca125c5ed0eb909263c683fd0eb507f6031805f059638120add1b70e8a1d44017808901f646dc3a28751005e01540ad8087056e06841458fa707063e220c0c4fb1b4d001e0e180d7236e0b843a18747231e10041fe800682b701cc0ad41518822105401780fb00ca018c02a8d6f1f66054474b8073019e0a2c7d5815b843646241fd930282a305441458faa82a3018c7d9802f00aa086c226828f1fce3efc03c83cb260646da054c4c90dad02960548009014a105420b815100d201ac27d90c70b5a4324031903702d203648db82e10e86463c145900f0f3e086c1de8fe882a301a405281690012056c43b8411082e018c02a83fd02a240bc4c48fd720ca035c0e188bc82b7054405485a1014a0024208841709f642aa0a8c009014a105c2088d77133502a600484fb015202940348169124a22a2054c009014a105c2088d77018602cc9178009014a105420b8411214a01a408e80c3017e006c006840109f613fc86387070afe218468c881307f2164c3068980814b02942788008814b00241fe80a500be01a405488771bd201ac0048151069e056c02f8de91caa10a42d6889a82b7070c031805f1c16030c05f80b300aa0a3c71482e101ba02bc3c984fb2842056c255939f0b0a1a5c38c939482b7030405f80b300be16240fd81f7076a06640cd83b324ce37620a8c8770386017c07d805503021dcc06e815081530294035800900d2017c0548e55081a119c720818103fa056c12480fb00be01543b9807300f2366c2268e50849309241d4805f001202a472a840d1c8201a408e80c3017e072ca168e3d1b6e34642c3424983fa029444941fd817e0d3c0358069014a017c0548e5500120ef40608063076607f42068e410b4a1c9c8d6811d00ca500471e86091b6e1b4427241fd80d6))))) (q (q (q (ReplayFast.packedGroup 6 0x67a696c4b1276934ae5c08b7f17062e345c7897389624ed437189728a031344280840d0b253496242849f19fb0c5435948f98b6623e49e24cfb974e2ecc5e78bd10962147c9da89b9a29613424c4d28724bd215628e8969131221545e449898dc61c1c89888590cc6200c8688ba492d32eb4548898917ad257602983f8833f0c540cf48878dee221a0cfc8c708860f441ef819f0db61794164922708c1067e463895d12d20b244c08211033d221e1bf86d6833f0b244c084430476186400d895d054202044dc80cb075a067c1c38897071e2a8c5578ab10aca1a920cfc9810c32257421389ad084e0a5c4ae887701020a84221801b01962604012801502960eb40cf899f052e109c28e838b150e16cc44349ad95162e245d981ef135926e6253828d01ed25a646384430c32006c4ae842705b611240498cfb12d207844d683871372225a4d6c895135a2e049b48b8c92d3109c463895d0886006c1e88025002a052c30c82db089202041508093019633ec1d683a719fa16441c3896906520e3c5494cfd852e1ec40cf899f07162a0c5478a9114fa2a042c5c58b096243748a493b492d3225c43b838f15462abc5588aa709621b8c2d991472769067e5c08a7f17062e3c4b48565033e068c7774cfba78216a24dcc38f15464da455749ad87162a0c9b48a8e933f0e2c542498fa69638d24c4c1ef26d125a64b48b7e9303128c8dc497fa4ea25ce8a4870892d32e045c29275100f16cc96b880692bb0a8404083191296110c00d83d112ba258623084a7248d257618c894b0102024c923494b893e1214359493585ea4f4c983492f862e0b6a48ad12d0e1923e6970862a91e3196464548e9880217ba316c5b90cc618b2473c65b020d21ae43588ec91970fac89548c7870622f2462c31105b522f687785569173196c89847418e82470245aca8d07162e2a459d1c117a122be967865b115320a4439871c914f2e145c685b30dce4a42452d0e321b9069e5c18a7f0f12069c44048a195220e2c5c7489f90b6472244dc8251059226629c85a4912f0e3c1c38aa4912b2a141c58b8291274a348b6488fa5c21752445c5b30c5620b440a83eb264922261f59334910f221c315882d10b6205438685d51781221e5e88bbd179e1b8c87648838fda20ac26886bb0c5521fe12c82da90f707b450a487790ee0e3c1c38aa090ef2a041c58b7e8f632a2c1c58b888f4f1ec43d34213839a084a433c31305b52156331915490a70bdc3ee47b1871e0e1c45a4591870e0e3c555458d85ee1a422c5c5070b1a162c2c89359099e3bba2c6c7b1214e16347ea48398dc61ba45be4835a2c643745be47dd8c221a523ecc81310611f3e5c68b89170a2e3c8b185b3251a18aa3d8c4cf1e4a163477547a791660e2c481479181a6214a01dc0d100751e363758ebc8ee3034c3d8476f80e64f823b4c6ed12e51d96077884486031b9c180422380f6088a059c64901651a9e07e86a68e9b00dc3ec473d8cb6267a35cc1c927bd1ab6018935a8d3f0354043468d85de4d4a345c03524d9153625a854c830311940c0412f83b204ba1a9c1d906a5177601a85dc8cef073c0af462f82264fb2305c0d926b918160ef91ac8bdb033c41a45e98c8a4aea2ddc1910ab113fe0c884fd8aae1b541c2442189160bdc06543fb88420fea27cc387071a235a279c425096f1cf486f449790b61c22247c2090b5107f60c881fc884319442108655071a23aa210c4210caa1934214c38d11f1109609393808843191c1c6865511e64a542d9882d106220ac42d8815102620fc9e285d3070e237c1f188d707fe23fc1bd84210a0e14c447384950b361a8c0f082fd07850ffe373870887f70fec32a88cf0ca2191c48783ff1229108627186cd0e250ffe94a85b3105a0af440a85d487fb4a0c86843fb87f6193448c43fb8c8e24541fd81ab07fa4a54306890e87fb191c48a882b107e1a7432d89230caa233c1c4839b12090fee323891500f219649d9882b107e1a721f2c6a326321c321e6c48505ee18e434743c18916077c89743018a1a12bc28242f3871e0e4457e42cb9386148c4e742498de21b9c3768cf0845f0e141619124844b176c9d5869c8447017c071910a83fb12fc2ab41f98dae0f540f2c5c90051041e371810683030f24217415b8bf64f920a8c22f05e504be24185530b05040e32385cb087a18ea080c1011846143462241018a12144c61640bf8d16032434640b3854e0b52052c04d013901ae03a8103038e462a034c50f0a2a146c63c4063808e43fa02ac6e50b624f24384400d9bae1c22004c5eb27d1001e00680070012015420b8061082a3e042088f7308a234cc38b405580c2017c67e8dcf0826103c6e6899b1b8d0036030805f000e01ac00480bf0166018c02a8069014a33f46e08dbd03f25154107800d076a0f040cc8dc3051636fc38b886908ae361a052c4110202030c059922f082204bc2088101018602cc917841500c202fc05980631e9a3cd4744828b28aa083c1478f43076a06644348f5c80d30154030800700d600240348063014a00bc208841502e604040a8940b1e9a3a2414785dd1b3e3d720a8c4110202030c059922f082204be080812e814b01a4003806100be05446c381a503c2015408e81bd09e602946e6415180be001c0308cfd00120154052812fa3ee0032052c05f00c2) (ReplayFast.packedGroup 6 0x25f4967838724f23132709c38718a1375e1c38c5e92eb0e1c61b8c331bfe30ea443c297084e221c7098db30c5616cc1c38c4e92cf1ec404d8297073621fc911842712ce36cc31585b319c24b3c6724967a446109c6548cb51bfe32e23d8c80712ce25d43d8880712ce25d46eb88931c021b8c6ce8e23870e28626ebc80712ce38244bac2a10136030c1cd88f912ea32346348c91236631d24bac09b10fe25d267dc09b10fd25d604d80c311f225d467d8dd714821b8c6ce40c38036030a6ebc9b311f2333267dc4b11c4d25d604d8975194a32cc47c86e31936147c38388591bae206435d89798baa08ec4624967900e259c4bc8cfb2446323a67dc2a119f6488c4b04e01870e316a67dc4b10136109c91189af19ea23e47118cca92f3488c6584967910e0e6c4b0c38718b118a6463819f100e0a8404d8297084e4b9c700896712c225e43148cfb1c5e38f4721c387184938f614b85b30c560e1c4168831102a20248688c23094622141f185d29c5f1b8c04d84270a46377a715c4a30b49377e2588dde9b3b049c8e64cfb99f60e1c6174cfb884e36cc4bec3870c5616cc628462992c2488c4be8629070e30b2314c4271b6618a493c92230c2233624bec38718c125e615089611b3a4b9c4bc897d19f60e1c6104cfb8dc633ec14b8427070e30c4619851f1c4b16cc94849619b3a0c644b0894b0036110a4bec97d12c20e1c61d4979a44625e44b08e13870e30e24b3c8c7033e0a846ce809b1c02201c7098e2512ce25843d84e25a5ce026c21384b11c4a26042518435110a16941f1850709a20fe43f58051100206ec0c192749c4b12c404d84271c4a38ac37185231bbd38ae04d8ccd1c4f147c6eb870c9c4b12c49118427199633d4711c565276a201440187ef101e14242ca84d303c204744c14e1385423674403897512c238261c38c3492ff0c5416d4807a5ce0a5c2138807112625fc7048e13105636cc41f8b951736367c5cf4e138c5616cc5e192cf177d38265d18ba9175a37fe9678df59b3e3706410883c9b6712c404d8427105a20c43f7880924ea060c0dd811d09ae0f8c44284791be9367e32d92e90d360f8c246888497231bbc38e497f8136109c5d38b9917a2488c5e786e31722060c4bf4b91837604740a689f691f3020410493d5037216a40c591969127365c04d84851bfd220e0a481ba900f0a8404d8297084e488c7008893100e2e545c88b9f173a16cc315882d1052205443988831726128c44283e32785220e2b2916a900f488c2138807094622142d283e30a0e220c6cf885922c623e45e04807a446026c2138e090962201c6d98db11b822eba6d9cbc3177216cc315882d10621fbc6d9480797822f5c4038bb69c13488c2138ba317562e845d688a78b66147c453862a9b3b026c04084850886006c1e88885094e032c0c581d10371224e5de8ba7173236744494e01931237fe1c18df5888606ec6f7c025002a05226efc70b10b21fb440184d324ea04740c181ba8187030c2214ddd87be110a6ebc85910c21fb46d9c813256136c62588d2d100a200c3f7880f2561224e2139223112633ee2518cfc91272f3c5e88bb319f6147c696889307c6200c08e880f255d258604d808106324a7c4a5844512c1367604d8427090a1a44911898107d633ea6cbc7170d861caa006c5b90dca00326c6c7f3103d360e37e8608833f4b9c0cf4d3795120e2c5c34ae59b3a2a0a44fc89f10e118a63758663115218b22a2c65f2261068e258882d10621fbc40481a2833f488c0cf82a1118e109c3148d370a892b5e1c78387155d2b56547838b171922d66cb88b48a8b0a5c38b854515aa2b5c572838f157a125c55f4ae595ca0e3c2918db111f22b62572c38f15922ba432d856d1b052b5e5728ad7071e2aea56bc297071e2b9c6c68ad7158e1b8c2d984b10c5620b44128329072a2a7269bc4850d212b961c78ae495ab34dc6d9838f15c62b546eac50d1b9b458c6e5d3bb10b136ce1c78ae08a8b36cc2a28b9f1736125c5ce45459b96151424b8d9e8a8b2eac5eb84b10a8a4b3a6e5cba917aa2efc2588dc18b6618ac2a2c831101215b42a24db397a22f3c5d38a8b17321b8c258850d0e0e21643f68803034536c696788a78dc64a3a449cd2d0962147c8ae4497a59e1b8c24b882c834749d40d184d2900f201c69646298c521c5c36183ad0e5612142218db107a212940498460911721643864629873621dc3148db307520e6c213888b0e561b841c7838715262a8c5538329095e16cc3e5880921a2225a445c6291b660eb41cd8297084e12142218db107a2024c23080f505b608ec1c7838711162a9a314cdb307360a5c213889510ee18a43e1851d114e0e2c5468a8f1512224c9d94629875a0e6c14b84270cae121431484431b6222d441583d1012620fc2308db7891a1a6a6d9c39b0b2136c6221801b260d22866a588a08f630e1c61445918b221ec26d7c82b1b5b20fc34d4da9892a1a6a43fc31110fd36262b68d889b4f1bac32f871a9b4b0e3c55f4d9f978623e45cf4d779aee32326cec38b1701366662b865f18a5365e1c78d8d870e2ab26c4c4012181361e9a48daa9aef197c6424d4b871e0e1c5584d37871e2ae2699c65b0cc6331a643c65b0cc6321a697c129024e2742692c65b0cc62f1a443c6d90dee1cac242844307ba0f7c443419f9a4a)) (q (ReplayFast.packedGroup 6 0xc842138e571df63a747818f211e863d2c2588f4d071a38aa7a6c5b310120e341ca8b0f06521bbc3e54f4b871a2cf27a1c38d16a53c8621386e31e423d0c2588973071a14342d98395160e3d261948ef49e873cfc7a0c38d16693cfe28f8f278dc63c9675a870a9e433c744b9838d16813c761c68b369e073a742138f0317562edc696856510120e5443a915b16f53c0e2138f031e3a25cc57985231e353c765d08af10a3e3c6e2d9916310b2206441585d5057249e2781c427174625cc5d74e9d9e063a7478a4f17871a2da274ec4271e2e3a7478cc38d16953a7674e90d09e2f0e345aa4f15871a2cfa781cbc317723c0c74ece9d10093c0e5d6842721a13bee72b8321084e3b8c7818efa9e270e345904efb9dd23bec5c6897317053c0e7808387071a2c5c4b98b209e030e1c77ec38d16293bee77789731de70e2457e4eef87122bca774cb8107122bc2771cedb1dbb0e1c1c68b229db72bfc5c7c389171d3b660d3819f2761395e0d3819f062a4ec20d1ced90346395a76cc199034d3b5614b8ed89da72c440ac89e883470e3c0d14981894626042d483bf129538ae59e8d2d1691375609189fc9303110c00a898127aa02720d1c1990642109c6ea81a707220bcc57f81a31c7a183c57b4dd58332069c76a83911baa2bfa0d1c39115e220c40d188090a0e38ac7694ed983060c9c1c24ed58332069c1c892e715e93b4e5788d2d15e50c86326832095032bbc1c88a809da30e245c64ec787122e124d6c9ad103d3b0e2b4871a9d230e445444e5b87222a1a27ec4010a2e1c2c42f88270bdd0c8619084fd1d22162c1cd8e5b14fd3a4674883209d0f16c437290ec9baf0ca437987bc8643375c19084fd0b163a1a75ec5b90cc623a26ebc38f09fa0c846eb450190261ffc3f986ed095e15a42804e2f8e020d9a190d2e7064238bc27e858b1d793b06590838d17193af675e838d244629e275ed223151d3a9e5b088bf871a2f3a190ce2f09fa3a9c190858b1b650c86717843701023af476084a30b4a162c2838ebb094616a455388bf06413b067538e2f09fa162c760838d14de147c75d4ec18b1636c275fc38d16313af61c38ea69d771c3475ac8591d6720649e24ea79c5e3a9c2c58a8a9d5f0e245c44ea79c5e3acc25185a50a0e3abc2138ea69d67162c7578427150a147c7534eaf8b162a1a753cea727893ab61c48af49d4f205c40e882110be49e414b84ff22c62a42441c09111050c869ea83209d470c7c359432184060c82717c4fd071e38ba74dc4a30b5138be6cf8e2f0b6610dc213839115ca1c5c363855703263a6c312882d1d3b20549e24e9b8102233418786570d66129c190c39701950c36190830c9d2f465457f4e958dee1caa534c38d14d129fe532838914fd3a4627e838f07362b92744c6e50e113a1e7098a80965b2cb41c68b989d0b0e3453c4e5b871a0e1c5344e57871e367a722c3dd27b138f62dc86630c4938be1c88af495cb0e2c5724e27871a2cb2709c38d14d537fe1c38df5871a2c4a6ebc39115dd36ce1c68a749b630e345384d9f87222be26a5c38d163933ee1c48af895cb0e445764a7d870e2a124d6c7f309b125a61ef85ce912f0e1c5544855898e06542ab47a78a1233022c5c191117913f60cf84ff034d0b4612c82d4834f067c27e80c30102069c25185a903a233ec3d341a7833e13f41688877033e215427e83ad24460b4421381a7070e26b444b41a789fa21540638443004a00540a583d1075a488c0cf82d1084e07440eb83a7070a1b246cf8895034e25a456a8ae50716162c53e4855833e2154695d2b707092156911819f09fa0b440cb80250886262443b802508861214890842710aa225c2139121004a110c2428855070e26b61c78d4b155e25cc5514855912a21544d641a7834e2e3a42ac6111a5614cc42a42d186320b5416b894b05a2110c3648025070a075c0cb4d9f88921abc16b47a78612367c17d86b289fb02040cf843b086e13f46d88db3032606543d3830905aa0b5c04c824f005136ce21b831905ae11241cb87dd253d36c621b819f01020eb41d5839b0f4e367e184927b019533ee2428cfc997f1be43044ca383de07ac51e4a37946e2ffc632c56927412b5e56b8ad4936727f48788b7c90f721ec553497d8a5e28f24bcc0c7076525d60f789ca92cf4aa42ca493f87ee4ad2463c82d102a4f0a453c10d0285224e069893e910f12542cd48078ad226ca3d8c0c908851ade40192cc8c53198c651419f833e231c14b8427100e18a43d888870d6e229c44988f9070e125c61748f9870e30aa453c6b7110e1ec4403829711264b9c21389751b6649e445392cf1c25229e21392791bae1b8c6ce8a4c8d6f221c3d888070542026c0618297084e0e6c47c86b710fe026c14b88a712ce25e439e92cf1bea31c24bccc830b6649e4416881512f1259e14b8c7f18ee49e4418880921a1229e6358c6f1bfe319235bc09b018623e467d809b084e1adc6d99279114e4b3c31586b51b3a2942453ccbf1b62338a35bc09b114e1adc37192cf105a20ac42d883f1b3e456464c46b7995632842d9851f0c5620b4418885b0fde204c38386b72561229e65b8ca7114e3272443c7b1100e0a8404d80c3110e259c1c392231859259e213839b244623e464b8c9318da1cf463c4887a5ce259c3d88807052e109c44389751b66) (q (ReplayFast.packedGroup 6 0x3fa42ad51ad8a6a1c4a8d5c78918c1468e2af8502a33f0e248cac78916d125061c48940910f07cc44351918dce4a12872c3e321c946160d88348a2f72f749c58a12928f045c0b04847908e164a471c8e30712251a8bbd38127fa140a8aec11d22b30dac1a4495992b20e2447e5155865e0de49524f978cb63e5a8a5c389165545262b286e30a3e4b2a8a3c3e308b144be5a48389188944b61c48c38a25744941a3512196660e24617510f986a442e1c48b38a1af2c9c1c48c22a19731041c48b44a1930cbc80d802901820eca860cc5b07122d8a856cc2107122c92855c8050fde092a423c813108d42a65f98a29214f12d42b0913aa147196c5c84807900e2492850d2f10709427e17f869ca133004c0119042a117202c41e50818cb2332283ec83d21c21c8283cc0b90b0941de32d86ef0e3541ce14b86269f273e4c98c916ca0d7060c7ba5069824e4e22833c21d0e621ebc14d506589624dda831d31d0e11418677d8b8ca0bb37fc827cd9716fd411e37486e517e1394e72984d4a08b0ca43748356a08705247e350418dca2f2a81ecc9f096231e281cd039176e14745ce50398a52148c5c950338b72196427e5031a3b231aa816c01904720aa40654069a05a14742948069145940b6285851718f1406e03e801f1db14046466900b8712240a60ac6e30dd21b9460a50058a262eaa35bd1d90ac21ada800c483090a3a527fdc32f027e09741a54ff393ee2ddc7f984b522753fde2dc86590c4d3fce2b08ba69fe32ea44fc93a516f13fa624185849fcf15a42b08bac9fbb196c2b490ca9fb32ea45ea8bc71a4a36227eac51b13e13b6e7e988b91db53f4e57d838917153f1e7d581d1036d3f0e05880bb042a4dfa7dfcfb500523eee0c68ed89f73476459e4fb5866e0ce40144fb380fa01ec0dd4fb18a76138a7d5c1b70376039410a4fa999e60bfc5b04fa785d60aba7d1c65b28513e861c68b489f3f3d643854f9d8cc64d527ccc38d16753e5e98d91c89f27197c34d464b8c964b9a7c7c387163d3e3632d87c89f130e341c38b169ef7196c376871c9ef306ec0db843724e13dde08e8f7583c206da7b9c029066e07e27b8c4010f193dbe40287fb22753d960ac8f5d86f63daa7adc7fb10093d6637186e91835367e024809c9a970e1c6a5497392e6367c5454b8d9de62e327a6c7010b921b5a748ce9115ed3d0e1c88a909d8f3b1c57a4f2187122e0a76cc38505ea0aba753c15904823cf272bc38d163538f62948e230ba9030ea1c80c28cf719ec58d4e2785e62a3a711d0eb0e0d38261f193249c0343848ad4ad58dba24b23eec4bf00a6013c27441a38aca21c48b540c38346030c5cc8ad51c4d030e30c80c286430e34599419f8db20cd437d86d68187067c1cd80c3090a0e5c3ee40c38642030c0408db108f2129c6efc397248d36c63268ea29b3b0e345984cfd8c9e4a7a0cfc1a31b3a067c6ef8c2d0c2a068c1d48bd9278e309c2dc86e9184a33f49c98b12833f18546d884a3034636746ef864d071a067c5894ddf870e36726d8c1a31b3a0c846d84db3a6664f0a6d8c427070e30846178c2d18461b8c1fec51307f936760d18b7f15aa365e1c48aee95ab193c72b467b9c7a45fc74e41a3834633f433d839b126a352c0d1839b0cf633f44c4c387126b3abc57c467b864219ec25181a30c9a33f42d48989126929fe1f58a69a78a4e6c40f467b8c2a1934911867a930329a453f467b93020c840d18cfd13120e6c061844307a2365c33d8ad514d30e1c1c78a6895cb0e3c6d84ad58c9a1c5c36483ad2646129c8b7498183460e6c19081a3130216cc67e864d278e030c04084271b3a110c1e88db30cae19ec3128ae5105a216c1d680cb094e45bc56a8a850a3e2b548b68d369b67068c6cbc64d1b2d36760d189898c9a262253fcae514fd33f632683210186020476c83ad13120c224c0d3c7084e2ebc5e08ba31776147c37283fc834719340d14973871a0e3c53a4961870e2c72316c3871629069e5c3838915ed068e91181a30c5a25cc19084a31302069c7818ea709461b8c4b08d9d19fa123c6d94cfd8946388c4b0ca8b15f2123c75741a78642068c31689730946260467e84a3034e2f3c570848f12c1069e25184270dc6069c04d85a50a0e377a67ecba7158a123c704498197a22b8c2478e0092e718b41908e57084e3b54781898112e633f4665497392e63c4a4c0c9811e053c4e1c68b449e072ce41c68ba69dab2f44715c38d16c533f64b98b8f871a2d824c0cbcf12e62eca3e7c3eb09a118b630c8615064238ac25181a319fa1f3c2d485a50a0e2e3c3168e8504123bea316c4270dc6458c42c8819070e260410486111daa36743168a169dab4f146194981930229a25c7ced5171d3bee1c38f129dab082476e4b8f871a29ea3e7ccfd1c56068c1909121084e128c2d485a50a0e24d424287cf151e3b5457e47cf971e1f3c77d49358186020422191b9002a039438b93db013a1b241c2820112691f3e37186b322c6216438b8803105618b436486c30d8a49d40c18385052e05441df87cf24f218249a14efb95e22a0c104838917012e3e57f8a9104122e3a76ac38904122e3267ece2b0642128c67e84852372026c0d3419f833e069c04d888505b20f444ae462d8b7212c4401882b109649d476a862c9ddf3bbc5c14e9d8cc61bac38d4e2ba5ce) (ReplayFast.packedGroup 6 0x3d727bbd37120ed3d769568565072a3d741c6837b0c2602fc9ba8b0d274227927aec56506f6184c05f8d25212d3b4e8da93908e7b1bcc3c487210af615f40c08561124a0e5439e8da91eb9382676c83bd004646da6d4c9ab02c6485489e80c5018e491a39eced3071a2df40ac89fc8e4315ec2be8181072a0cbc1bb912b068e0d240c189ab0476047409f81ad03621c8439e8565238221bc43888030ff64cdc854473d98364e9452e4721a55a0f0c17e8da90aca1a848e0886f10064cdc81846a18aca1cf432d84270e4241f4350886f091a2064704845a9b5315848ec88050fde23b45fc93a1145d1e262bd86f30f123c0c6d492ad1f3136a67bb865b238221cc39d8da89f333e645d44f77967e28de1c68bac8f1315ec379857d03020e54197837722560d1c1a481b1135608ec08e813f035a0f0c17e8f770f124ab47d28a368f131e246344fa58b66196c2b4872120fa21bc350881910561234992862507c6109c22d4f77865e0ddc1a4813f023a0d1c11d8cb3147631bc6e0d3810fe220749c846f3830215ec0c892c1095a1b4436a84bf20360e1476c80190732054414b819122560e5489e92ad260e10dc2dd855f2486121c65f86f31b823ddc1c68b0b23822d5c376832910de16c44254f77973222047bb87889b83226c32d86631a4a0e345ac489ba5c245fc39046f391361bcc76a489b97aa0e345b346f38b6637041c68b5d16221bcc32c832911364b826e0caff179619640cf8dc125c1264e4c986269dbb0e249384ebf823a08ec1a54a1184f60d9a4a2c3891609223e9468af4901b21bc39042998aca196c390419f8b661a7415a82bd111e4b820c0c19f03064ab42bd9043257206049a085690532329c37692f723b10a660c092b9208615ec0cf8183268220341c48298901b07a461947c7870e3f4a249cebf171507c61c68b808303067c0c192ad20861f1c0c0856903e20a6459d89e523b207cc28a9366853307a42b489db167207cc28a86ed0cb620342ca41f183d22c520c0c7c7033e060c8218389255a06040f48c36830306040f4d2f923b106062b48945186a28444a486ed0a2a16cc32d871b10de21d440c882b10264b8431285950b260ae414c81e903e2124c992875d0fbe06023e3c19f030615ec82187c7167e2c8c4f4851523b215840f993668f8f4ab41c48c3b143e317c28a84950d6d199e1978eac833f199c76e819f066a0c9c95683871d7e15a46a5865b0e4221c43e3838d1602275c37791528ccf410c2bd819f065e3f9c76e8339066a05842be92ad033224d47ec85111fba3e147d283b300b206140e382fb00ea02dc06482dd0f06433410a84ab0cce3fac86380df015d3f662bd9043033e0cbc49a8edd06720cd40b092ad1fb23f7649a857d018a02d406384ab0d223fc41c48fdd15f53fc65c58fdd892a3f727eccfe70afa0ecc17d871126e63fc276ec19f065e15ec771419f833e449495c91b91d59067e2bd8ed9070a08dc9568edd033e42840e881b90db2008c7e38013224a3f648dc91f727cd22a645492e09fb34ab476e86d90e1e4b5a76ec57b208615f47e38ed9004e008c264813f09ba184c2038fd91dba0e1414b838d238221bc4158d4b070e4b843318b1a9dbb15ec821857d1f8e3b640138023099204fc26e8613080e3f642bd8edc9fb302fc2888fe7126a433496e8fd8a5c316cc31352dd9a4a19645e552d7a6d63b62821c1910af64b0436a8ed90026449426384bf2372410a966c43b1f694b060c8855b257e10dc0ef8584a577064419790a103be07442ac92b5889e06e22bdc39b0af5450e49f83f11f693f0e1c38ebe9b2f14741f5824a8af715ec1c3857b0db21c5c3268d971d7f0e3458f4d978af60ea495c8d971d7e0e3458e8b1513ae2c042d984950a560ca437a8561096a4fd26cbc57b06763f0c36c871707521bdc95c8191046a1b5419b855b257e10ec227855f037624947df813d1b2e309450a914317bd365e1c68b1d162612bc933457b8db21c5c32683a90af6365c7e992b507122bc457589d3092a14ac0f9859b10221fec85352b597022dac5c589eb092a14ac37a81590ac212d49f985029b2f365c1978fab827e0b3a6cbc57b257246b47d58d9707122be457884b124ce2bd2958c389165146b637b8379235946f624a93bd1b593eae5c48b81170a2dfc7b7c51d126f0fac2588a688af71bdc36c8191126e12fc0fe93850ab624fc2af857b087624947d58fb5027e08d249bc1910db21c5c8de893698433dbc61052af8a4242aa8dec32f032246f284ccbe3229a286211ac57920363b641c280130032008c17a8235075a032c25f88828af315e421b8558926f426419c91b703c21b542ad92bf089e157c0dd811d126e413a84cd0991db13d6e7ad8502a55330cc1c48b36a53f12147228442a52349d49e78624a51f009c26444d789ae36349e150aba1564cda946c3871d7d4a160c8937c9d5b4a141c38eaca50b3afc5c252839a9624d293dc389169d49ce1c38af0a4e33bf45c0526d9a962e22935c11d09b1499e28e8a7ea4bf0e1c7744df59bea2dfa926c9d903e6492e2b085949edf2f6450784b51edd480650a838913bd47d676c8385004647d27b7c5611ede47628fac027099208d22edcd8d0bb5478619791bda24a46e61bc9116a2570cbc1bb912aa36f06dc0dc8049029146ce37390329fd3)))) (q (q (ReplayFast.packedGroup 6 0x1b9c2d9838915d6437425786c087fb01ac08081811df63bca035cebf17b6319428f8101257201ac1d48ec10a3e240c3738b8107fa109c326865d030610b232ec5610d6e4394855442da4921b24618864d070a3b641d68013004e220c983849f07f21162035c51f00d60e3458e86e7199e0cf4266406b8a3e2bb44808b8917161b9c5c084af0ac20ff42668707085610b415c8243047a0af442c885f10ae200c415873b0fee151c97086a30a06197424c806a9d7f2f6c63281010752147c75f8ec1871a2c7458086e7095e16cc7a44ebf97121b9c2d984af0e0e1b0642c884b064e1b02632c10103023b025edc10120b925161c3904e8d8306442bc901b186244941c28ed902a20eb40098237110640b2266c707077343ac9c8410183020cbc1dc84cd128a2f6c08086e70d820e246328b450b66473475f90ec820331040808f5b8dce12bc704c707188b2164610c8190fda4e4475f84d297b713340c0912e928b435c266c6df249213323e7d13b0fee215a266cc21077206041d48c4503060cbc2668fa91eb61f3c8c889448f9f46445ed44cd9c121ba428f8ccf0e16047442c834b10321fb411d84cd0f9d38267ec931f1c1212c429083891f72201437a81590ac21fec2814fd9987228742b084b10a4208d637a82349ecb30e49578a1c988b0ea439e81810a6e0cbc36f91f51f8e1b84393811d199e31147adcbe707122c3a667c51f10d531166228ccf1c130e244f34ccf8a4207cc47687f50ef64532622cc39143a1584290941a98430ea41dc8181188a060c61093291f76382429690f110c2204c1c4924d164931161dc92b9065e1b7c87b91f497bb0c9407380f103710ee61978c310dbe06040c89125070a0ea476c83ad0696059400c811d1f5612b41dc8537052e15e49838091037203cc07890d717ba4924632852521963114729870d07c6216422d882b1eb531165a48c45199e05647b243b98dbe49240c092b91f5612b40c883a9065e44941a5811d1db200641c28297075a15e49838091037203cc1dc8e091f523e945f1838916153ea628f8521141538265ec838916050ee61978191224a0d2c0dc81e1023a3b6401380131c124c841dc8a190fa30e244f143b98a42134c3fa87f30fa21dec430909921e23ea41dc4e09865e06441c282971c1214247d24e0983220cbc1c282971c123eee507838913b13eae0c8832f0dbe4a2496b4fa589ae134c1f187f108b620a47adc42724f138267049279084e0fe422d4e09905a216c8789328846b05647ad854683d3064425f82350ab624fc96641819f4a07a40c092b916823dec0f4818125723264704912b0736060c7ae8cc29f4b060495c81e91c122d040c8912b1ef70e345d74e0983024ae40f48d3396820e2461e483da73a20f20f4c18103d22d14699838d176534ce0f481811a6644ac0c1819119360e6c7ae8ccc9a6707a40c090ca997f0e345da4a1387d6149453446c187122cd20f4ccbf0d820e6c1ca8181255a284c6e085b31e8207a45798bb51ef615b432d82b91c1234ca0f4c38d160e07a45a34f7b8ada34cc43788190c2624445d84f419e822e826e0cb4b071a2ee2509d2ad197e1b041cd8181065e0ddc89583470692060c11d811d027e37047ae8a129eef196c769871c9ebb1bb425a856d262e1c7a509ca131462318c43787ed270137065238dc118f51b060c086c11ddd30c60118fba83d31bb425a856d03d1284e64e8f7b19411b061978fab255a1b0465f818118624784509818316962cd45938b07168e196c5c884b10ada4c5a618c32f0db21bec1b683a723ea0d1c0c6815f1421284e0c08cbf0d824ab41c48c471862308c5098c4309621bb42b6865b0e3621bc3f688032702151c790c11d03063f1a360c1810d823bba78ec40d0a091b0636083811f5606048d68f1d1f122bca78ec181071a3c824f8c3790e251b061d48cbf0b66060478e8f5d1eee0c9c7c48ba116e227c425a86f502b21b027bbc6d907523b6401183ad02ca009c37b92d71eba3f1c26e8713051e184c30c84071eee0e344ee8b0716863de60ac851908023df27bbcb8316e22bcc4f88bb502b214647b2c2ff1ebd3d7609f8fc69e3b1b6437b8cbf030247d41978eef9f123bba6d4c08123bd34ce5b88bb920ee2ed265fc1910b6606046d48395073644ac95692c1095a1b4436a913d20360e1476c8399072e0a5c0a88019019610dc2dd855f0916121c65f8d3311364b846028bb90ffe20b2699cd33210233426d4cda903023e22704d17f25c136a60c8818123c23bba5eecbdd07122c1a632ca1307122772492c159274d20ce3098cae8fff0ca437a88248de7060c0db457b8fc210ba0f4c3291eed06060c0857b25721bcc0f48807106615f42b488b3072a1cf43ff838d16123d944ef47ff977a2dcc4f984b522761ffc43a9077255a2efa459cf1d174520ce0c086ed03d215ec96086cd0daa12fc26381911db200640098397073246dc704814903c21c4c7bc85070b76157c3c4480796aa0e345e141e983020e542bd92b906ee44ac39e8183032215f440381e9181e4e94528480799562fec6328a328f1320cc38f473d93560584011872186723b62379c6f30f121c842bd857d03021cf44038ed50aca0e546d488b3071a2c2c7b289e291673fcc3ff887511651cf637987890e4215ec2be81810e7a159449283951b52) (ReplayFast.packedGroup 6 0x4b0439392d68347282c0a8823703461b8c28f859522920ef41ca86a1146a2ff487888590fda447c1ba823b0692047426986bb21d92fa6128825b06d64322510c5132321282e09f834b05160d22452c25b04a2435429d84e4911f094412d80288d43147c15a45958a3e0ef48a48f3f221d0ef63718191224a0d2c08e870b10b2215c3f690e109a6223c8b541a3846e05441de8595072a1a846348a2917e643c442d81a28d4316541de8151046e1a8429682b48d430e5451089ff0aca447c1ba823b224a0d249c881ad102e4af4870907714550ad637182b48b2b4c841de8151046e165435086e3099a08ec59b45958b2a1a862968fba8b2b16cc37190ad0aca16543838f1b11ce436c42c8861084e206440985d30b2619348724595960622948ad43bd82a208dc371886b03220e148928ed905ea445c00c859507320ef4294926f0e1610dc42b85bb21c24b522cad3210322449488b8385052e1b8c2ca81df06d642822cac1910ab214a42138e24846f054443582370b2a1a8450583951daa147c2d98a1f071a3dbc5d64a1f967e12c444d4a0b8d4221ac2ca8ed510d64b04256926691372bfc0808b108d4321ac2ca823702a21a841ca889b19663d6452e88bf9eca473244dc3950a3e16cc75f888198061ba414c90ec8d4316540a8886b0322449496084ad199d165611b815110d616541908b9e8b2b32441ca8a2f17f214b4216c6e9056b133414cc23b223d08de0a8886b046e3b8c89082992182448428f8df5166d0a66860851f26560a641c48eb516210a662d98be90dd20a6411d8e3c85330d2c08e91cd143d08de4358ee302a221ac890851f046e06447f8423783220e1414b815110d642840ef81d1257e15640db84ad084e047426987f10fe620a443092791f3d05460c092b902a22d4c11b832f178108de95c818102a232045a98cc110d6339411b8c4f053232a45e08395149e303450587eb271204741a591250306226a14cc15103024ae411b8c4f16a61a845e0423787122d4a0a8c18102a22d242ca842c82a316540c082b510d630e40a88afd16c216cc0c08b69046e2cf425885650531209619486ef10490a661ca8b0f06521bbc9b8915a846f06040c88b69232a04747ba888082a30ad42ca886b02a20cd436483270daa0604768838d03022f3c5bd85b30dde4b045d584b1104a21c414c924917a5054661c82b50b2a06044358151072a0604768838d03022dec5d5856522b621bc3f68d9682a33b4445f85b3071a06441c281511db2449480d8191072a2dec1c28237052e0e6489e902d086e156c2dd86c70abe492415c8bd29da30e345eb4c398302165461c8ef29c0321ac665c6d5258130e60c085951df63b422cac2b50302165461c86a1207a06045228a13199530e60c08595225d201632684608b2b16541ca82b50b2a1a84197886b030230e44028cb11832296c50587eb1f8d282e2b28e00900b060443582b50b2a1a8461c832f0dbe3c842b29297224a060c832880510121fbc43a8a0b1f8f4e247b2c11d0d6d282e50590772492297a790c18110d60ad42ca86a118720cbc60086b71472047447687eb0ad212bc9cc4c3999ea32e42588a1314c51ade1ba83488d430cbc7f54595856a060443586a10d6e2da459089e70a4207cc61c8b3d0aca165440787ed10064e247909064987306040c88fc7023a465235bc1810d6e4cbc1c4818118721594821818307d63d92821c32f1fe3449459bc36b222d1ade0c081911f8e04741c491aa8d430cbc15a886b03021a8435b8b69167a2c3c2b2915b113621bc0c187ed224a0d2c08e938913cd1ade0c0886b056a1adc1c48be68d6f1a8419786b7224a060c997912d1137159483291c722b51ade197834b023a4cbc1c48a1d18724e242b28e010fd51a861978191224a0d2c08e919f23550ad60c08b310d6e2cdc0c08c7910d6325c7f88c6d191e2cc415a90428573196c83b917f0c4d0ad62b2832f0dbe4924649865b11360ae415a86a106ea4612821c565065e1b7c6478385052e226c32d924919253fc61978b371fd70644699d125223d2cde0c09328911f157c25692be90d701ac435839b257234ca435c39b208601ac95c904f10d6223c95c83a90a3e2c2486e88590fda200c7f58ff1166d3fae1978191224a3faa435d043257201ac827886b071241aa840c38716e541ae1c68b8490d70e2495c83a9065e147c5ef86e910d630cc940880520d644940c191d8a0d70cbc1a5811d239a2852435c32f0a3e0644892834b023a21aa827d2b11849410e035904297830e345e0504387364ae40c0903196a60e246274ff1865e23b48ec811d030644941a54feb869604744764fdd865e0d2c08e917a9fb34b8434d869d01c21eb27dccb1d162a2c042d984b102013ad675a90dc9f530e240f84f49871a2eaa779cefb15f93b063e9874e9d7f12c46678df584760ee21e3c81d078d333e28f832f069604748e9870c98cb0acc9704bdba49232d2481c13b04b60d2a0cfc19f107e2064415939105724b82480c3891be9231e6ff8aee91070e241c68b7e8d83231c97043b987721c3235bc38d173919765a4842d871a2eda1fec38d172504063748f4880d70e6c0808eef00d60e1c0808bdb00d60ff41d486e7085a147c1c48af115d643742b08ccf10b2218408e8803102647648358594885b0e1c28f89350752)) (q (ReplayFast.packedGroup 6 0x19766128c51229230ca316c1e9021201ac95c862d0a262ca41de8b548c5b01ac95c83890a2630941de8c5083d307a495c806b0ccd15965fd90f1146507a695c806b251a01ac95c8ec7203607a4435810900d6060495c813f069644940c18a21027e0d2c4b788a48a57288495441e980d64ae4946886b097e3eac03592b91d8d042695c806b03022d4c0848bc082a3450c274410980d6060495c832f02a204fc1a48b5307120dd4627406b80d60cbc08481e91e262eca0f4c52b0c5a15940f48109071a2d2c7c69439168d14ae295862d821201ac197839b1ddd15960c0810900d60cbc32e41e98aca0544435810900d60cd419381e90b660e345938b07166a2d2c37484b1109621648e4456590d614ae084806b065e1b245798bb91716492465f4109830204242b285290a56296a2b2c06b021218b44c38a35066a26cc7ac838d16722d8c2b292ca936704244d9862c946b1b5496089b38736352a4c3c62d021206045c7462d821201ac1978181179e2be4316838917120cbc4d98ba68c5b01ac665810900d60cbc31647cf87362e22316caf907363aba0f4ce0100d50426084806b066a0cbc36a81e903460e6c31687cf071a261c29485b3141615944738a1f28722c3250fc4b50201282e25a889a930f303459f47cf8c5a01ac0f486d503460e6c08485b3066a0cbc1c6851317fa1d0650f8b328c5b01ac19786d503d2068c1cd8fe7066a042437381810f9e14443a0862c8f9f1b9c802874117591a862588ef48c5b1f3c5be41e98d4207a408485b300d60cd4197862c8d4301ac1978335021207a435086e70b660c9c7d48513096a3bd2316c62d071a14a466746a195e2144c5d241e980d60cbc70086d525821a849c286cf0d920e341c388d503d11a8603586d5258201ac1978e01270a1b3c364901103d10ad632d8495226504262d9806b066a0c9c36a81810212068c15a8b0f167a1bd42b084b510961fe489d89e6856b06040358327065e0cd42d981090daa068c1c68b7b0dea2eac2b084b510961fe489d89fa83470e6c960410983023bec035832f146901ae084806b1e261a8408482b50346165403583950b660e3459a8b07096a040428d89dc8d4301ac08481811f4107962e381e4856b01ac0848f13056a060403442b5856a054403581090d421b8c385833b0f5e3d02350c86b00d6042478c42b590d6068c96084ad02a204240c88395070a0a5c2d9806b020230e460241a380d604247c4406b82120ad40358bb3168a04fc1a4838906ea3102035c1a302121a847ea82b50b2a042435081a300d62e842b688e728722ed2350c2b5027e0d241ba81a300d60ad409f83490dc60d2c892818b0e3230c44c388590e16141c35084e4930f01ac15a813f06920d2c11d912503161c646188819264a0f8c27486a189822fa215ac1a300d61b8c08482b5176631d43508a411fd622fc64d46a18212432c15ac1a302120ad45c9852303463c9c03542b5856a145c0d142b58d42068c15a806a8d43068c03586e30d42282c1a346a1930e068c03586e302121a841a58a0b84761332350c11d068a1a824c3c1a300d60ae437181091e4a318a3d7c56d25851a86350836b07123f7461146a193ba053459342b98dc606441c28297195101ae03581a302120ae45058fd4857301ac0d1810910d631ec2938a4680d7042480d81810d422ecc4c38ccd057201aa350c1090f5e1a8435b839b17711ade09f86b68d431ebc0d181091dde16cc09f86a10695311e86a898b87e213a23d7c5b3034604244358bb916960e24623911f0d4308ec1e342b9827e22941a541a3821206040d18bb68537471428141a3821206040a8813f0696262c80d88a482130ae429486a105720a6c0d181091a960e341cd8b6283471a8415c81a3053715949619162848b16cc312927905ce4114110829b0f5e1e8c3988921048a24420d1c5b302121a8415c81a31b2e0e341cd84b5072a226a6cbc5b3071a333c1d48ee2999f12d4080838716012e2e32d819e8213144408449b38dce1c2c29f88570fee0e547f9478590b2215c43087ed0fee204c8bb410985722ff408483950212068c3c2839b16f91e160d182b90d4215843c287cf93fa26cc25a87ce8f0b0e6c0844735852e20ac97041098572144c0d18109126908de7598b7e82131a8415c81a3046e0ea41a785b30a7e3f9c77186e3096a06647ae91c1030621bc4388ed910961fec10c81090a061cd43c28184846f1a8415c81a3046e2e2c5d2caeb0ac212d486e88570fee44ec4e94b8b8dba1b9c1c4856124921cfc5c5423785722ff411b43c7878e17524f7c8b922623e64331861117491a8615c8c0d03460ae43508ccf0b2a27bc78a839b0d4127be1cd89ef072a2dba4f7cfe7175a2e9c4f78fa328722ea24f7c87110b643c44f74ce5964a2c142578100999f0ae46068236987330e48b14ca98e1630e642c88571056438493c916b084e157c2ac46a18d420ae4606c51317fb1b8c3a04825a5f63d347df46a18d4208dc0d185950c5b3ea431646a1846e068c2ca8ee885732ff41ca86a102a206040d18c0d0572060c7ae42b98aca0e1414b91c110e20ae41c68b61161e16cc25a882485732f3c5bd85b3057250e45e94c0d97fa06040d1839b1e2e2f5a5fec18103463bec51ac18117191a860a88181034616547a48b3c8b2b064436e84bf03fa) (q (ReplayFast.packedGroup 6 0x6dc3f693a28fdf4ce43f788bf8c9a4b6c83048a58c9a01ac0c888a500323b623f7d3310fde4cb499e865b0dda19723f7d32900d606441c2829705ea1adc2b98201257e16ec0db84ad084e047493c882d0fde0fac26a48a58322162c1c2913f0ade15cc983486b8dde15b425a8159053641da39ac65b0dda15b438d907d10de3b4c34e84d190563192190c3a5074e1ada113cc31044e13441ca880d03060c84452886b17e61cd451448a59922306c52e84b10dea0fac0ac92ed0ff21414200861319d50c8611384d1255a0c82419c587093a16b2406c06b041244ac8db47858abe07a42474321864224dc3c286e10df2321c32e4785872a14fc36c91f503061e145fa8a2b0e6b15b4399c4b504690c8649b806b06421ccc5cf44d1844e1cd4956932110661b8437c90c109a22d7c5ab83eb0ada197c976880c89a312c41f584d107121fac6cc939c90674c84258853f0db247d40c18833218121ae25888338ada0fac4dc85468e6b089c49b92ad21b620cc37086f910d6196c32ec56d0cba1c6c0c1886f0e6a0e12435cb330a56322a419c53f0db247d40c191210f0b196c32ec6ed0ada12d498b871a844f4ab411383ed00d61974781873384120ddc1a382870785199e05c85868cbb197459284af10d5197632e8667095e3e641bb834909af04741f584d68ccf14ac5c588328cbb31ac295861318cd0fb61cb83990d6d089e95686670cba0d3c1d283a70d6e1e1488585b3071223844728b3f1676196c37684af0e3a21bc3f6882b1096134426992e1070e0fb41f480ff044e0cac3994899895e29fa32ed2230cba4ab43c2910b2446197433392ad0f0a12bc1c4886b9426276a3c2cc3b186e30d45c58b148ccf488c33383a5074e42b435bd01b00d6064476c913f0032032c21b856f0b75199e856865d986201ac0c892bb214208048db45958db21bdc1d585950dad188e250927c8b9f0eac0f48898845b128c1168575019602449e6459583161b640c0901b00d60f7c30f85cf00260fe42ca422d8cf21caa0d1c1a3045a0e6c37b8efa845b0e6c0d1822d1df60e34311838711a9188e03592ad0db20ea480d8c31030247d400d86d70b5e062c1d5838d096a3e3c1ef861f0b9e258410c838716022c6c3ff8659105a21047ec422d8346060478041a3834608b432e839b0c45197636186f70dfa49245e78afd179214ac5e94623834608b45c6818100d630c480d86d9255a47d40c1818b00361b5c1d585af0c462be457788cd15f612c41ef861f15ee1964534865d2521188e03586d9203630c40c091f500360eac36b92ad2016188c7e9465d87c6109c0d74623831601ac36c818120360f7c30f8389171214ac5c3461f80d6062c0f485c91f7e025c1de8575255637740de8051035d0ef639585a90d0e4aaa116c39b0dbe492411686f70dfa12d41de89af11fa26d429589a2877b188c0c581830dfa1bdc03586df2492406c30f8b3116c22d945ad85b30cb229a494883e3084e0ef230fc6fd0dee1b7c924861e8c471bf437b806b0dbe492480d91251db20e141a583ab075a1c9c00c8297023a07a42d481b30c3e2cc45b084b11f49187e1c4861f18b908b603586df030230c480d91f500360b3c4ac806b0dbe406c618818123ea006c1d583a912061b5c0c58183249207a41ef8fbf045a0d2c08e81ad0b52157c2ba8ddd035e19741f1862316622c3c49289e68cbb324c60e8a5f096208d21efc3d507be06ba311c6d70b920e2430fcc590a563152167c007059d068e0c081a307363ba20d1c39b03021b7c30f88e30345187e37b86fd19622f6c59e8cad0a5719640cf41a380d6406c61881810dbe068c00d932d059f1b7c36b818b0302406c03583ab0a560b3a2cac1af2002110a295c1e90dbe04ec0d685a90aea377491081ae8037062c36684c900360f541ee83bd875606be0f4845b035e02442d48575019507a6252849d0195068e36f91f50dee4cb20c0c06b2036064476c83ad0756006489f85790195042636a914280d7068c03592b9021206044be8cc0834701ac95c8109168207a403592b902122d047bd92b900d604240d18b4107121adc61e41a380d64ae40848b41034607a61978f7a834701ac08492b916823dec0358109257231c40d18c99030233044358cc30dc62d041c48c3d117e28f20d1d2b900d606040848cc110d6330c6388b41077a3dea084c06b03024ae40848cdd0a264ae40358109169e068c03592b9021207a45a7832f0d6e4d120f4d2b9030201ac0848cdd10d6337c63e81e925720604035810919ba21ac66f8c7d169e068c1dec32f077907a68a48ca483470e345de4109a57207a4295832f064e1b54084806b03460e6c29488b3100e1b8c2b4870b096a216442b88031056212c87090d10c46187c4c9452b8cba4ae429581e90b2a0424035851311661b9c1cd85612596201a32ec1e90d6e14aa2b2c6df224a4b5c1a584ad274514ae0f4839510d614ac95c806b0212144c452865d0ad2456c438885b0aca43c48a48a248cbb1ba46418cab14a2158425a878521bd14ae95c806b0212144c435852b17fa201a295c1911a6607a603592b90cce01ac95c8ead0a5607a2316c13f22b107a60f4810900d64ae4316865d25520e24594914916a918b695c806b0c5a3ab2295c595021201ac95c813f069644940c1852a914b2fbc5fd9149181d) (ReplayFast.packedGroup 6 0x138487b81ae85730eac1d681bd057202442ba932285730eb41d581e90b5106be035901b075a07a40c092d70dae06b40d785a90906377214cc0c1045b0cbc09f834b1862406c481800704a2311c44741a389d6053622885a4818303041ca814d03460a641168b2d1eb21f2a14cc14d0182068c19783ed07360ae47ac83eb05324cd215ccf5917e631a45148c9121ba215c3fb82458ada15ca0a6c14d0d92492403580c1029a1b2438b8335065e0c9c36a85b30412068c492839b057209143a082350dc61a82122c937085905362d980c1034605341f684d107360e542d087410dc63c9437185b3164a236c46f8aef1606040425d84bd0e16216442b8819105643843e282450a821c7a2d0c06b18620fb41cd85a1126e28dc1c689ee8b431594371938d04120e3448391b703161c2c1cb885721c21c7c2af8623091d15961c68b9e89a303040a683ed034608b41ca82b909a224dc11a44d187da0e5415c8eb509a22e2c1c68b7889a30e345be442d871a2ea445c8bac857316cc15c8b2f1f1a1d0215cc38d05722e6a116c39b0181053603580c1041205340f8c375257905360a680c1072a068c11681f1073608d446e84b10dd2382211ac941167507c6116839503e20e6c49b8bff1172300a0f8c22d0dd20e6c2b286e9072a16cc0f88707099a22042d088590cb613420f8c6e900d64e344bb8cb7223e1c2c892885703160e5c87081f0845b0e54035822d165e2c0c86e885f0e760e6c59988e70cb6157c34d848d091d08b61ca839b085a2fd45c58bf883e31e1438f414d9fd603060a6832f250608b40a68335065e0c9c0d181f101820e1c2d9838915e22bac2588234818305340d186d500d6238c38280c087732df44fe823782b23da20f8c22d029a0cd419783270daa068c382806b03e2238c06041f1928a07c4258838d0b662dac11ac6e91de908b6470814d829a08b43e39282845b08b40a681a3077208d411b806b0f8e229493984a31dc61b8c385864d10b24b0c3f6855f0496030c8a34237871208d60a683b9114a08d40d1814d045a1f1c77186e30e160e3411b8858877305343e3905c845b05340d187c707724a0c1d487c7075a060480d85b30b9e25641c48ccf045a01aa4acc5b30712339457845cf875206042e789459f722bb22e7c3ad0302406c035838d045b404411643b9829a1f1c1dc8181029a068c3e385b3128a2c942e78aee928b05343e38900845b492432686c3075608b23e3c6df24910ee66ff8b9885732e2c5cf414d857205341dc894513120e1c1c4893715e1173e25a810107522c0a1dcc1a3057205341dc926d046a0e3449b8b8087732dfc6148b1304820ee215cc14d0346060415c84938f8e124a15cc2b9033e0e1c67d42b9a4da067e45c8ee2829b068c15c819f0b9e0532474c88f068d226661d8c35117230da0a6c89912b223a444c895912c22d9c59d8eb5161a27948ae814c92c30e2444c495992b20e246e68b6292b30e2449b894191722cfa46ecb0511ba2c4244cc89918be3c9c62b48999132373462d489991322c8c58a88dd8dc6159244ccb8b126e30ea2e7c5cf033e226446e48e987122d7a44cc3a90712226458548dd8b9e0ea40cf8be311331ba43e5cdcb0e0d19ee374861f87d636ca2e7cf5b033d15962588e08833f4c840cf85648b43196c98d91628acb159459788b9166515961c48c2b171630ba0cfc6df0752067c2b24573896a44e22b2c3a900d6406c3828b2516061ba486e89d910ae1fdc58188dd075a12d40ac85030abe173a1efce4f0371067e1ef852b033e1bf41c48c2687bf0e24615419f80d6406c61891f500360eac36b83ad033e195c39585751bba25041ef81af0c3e0f8c8238db28573068c0c8838505ea01ac35b8573257e1b3415c870d10b21fb42b242b9a642060415c91208347068c33d8335065e1b2419386d500d61684104871711d236741cd8925171e01ac10485b311321bb47a584b50f7a1f2c3f5880909a604740de81b708aa060c9bd848e924b064495a855a91d32e745e78b7b0b6623a22d0c32f20c1030619a832f06721b54035819903224afc2ad8573010210ec0b283b301823ed41be91b70056025c2cf85a11d6e423c7b48f9b0d3e20368fc81848fff003c0a48fb28cf70ce43ff867b065e4a0a33dc3390cf61ffe1c0880c8cf71b240359249066a0cbc19388e1124a19ec49b85b311fa0e345828b3b167e12bc3ff467b8b661b24911832f06721b3c36a8191257e156c2af8427269e113c0dd81b90b3e4c343898613051e25644b08ee3070e19ea4b0ce9715fe1bb49df495987d6089a492c06b066a0cbc19386d511c624dc2d98edd11d22c1247ec5b316de23a625786f523064f12471c571257d2386197905c8fff1ffc32d88711721235625a87bc919b196447447efa3aa126a2ecc1270bb11b0614b86c08cbb20646d6422587d6089211ac9371629089e89390028347068c03582270fde08241f68235094616a40ef8587091601ac2518db0846b1fbc1f6806b041219746478cf5196215b41ca8a5b046a306232ec7ef1132233425a856d0dda01ac104839511aa197432d8a5f046a307246acc93145a2fdc32d81590e3523361f68cb50cb60fb463684af00d608241ca8a391802056438d855f0a72169a38dc6ed05361c6a44cc899192d08d625786f502b208d428181830ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x488c08486d907be062c44081a2821312fc46e844b09c5025e08280190a16240200dc01b0032141c003850b012e15cc36a84e30212146444640978a32276200dc10520c20064283801b012e142c9904097800e15cc36a84e30b9e042200dc0190a0e01ac08292230302220c003801b0daa0c9c19c88e3071a23f425880970b5a115426b81bc812f08043ff80968303141c2b986d5066e24fc271838d07e2001c7df85191121006e37b86d90302006c2ca91f4820b00641168105035d0a662928a62835f141c14c823500d606bc24e832f0dbe488c95d83df0b4e062c2c34299865e01ac46d834906f208d6285823484df146451442358a3228b2082c0190a0e041437b89f0820b08b40828018835f01ac2d6832f00d608048508191076603242c385a4820b04140a8cb310a1e279a082c22d0032030436f832f0036060437b82cf23e90306993850f0712287200dc1811862406c03586cd003647d200cc019072a01ac060801904121b7438b81512492041414c81af073608d47818f590e0e215c3fb8e2b071a2c2c12289e2846b16cc13786e321da090411a82b90b66287a137cf15071a282a0d7d24900d61b9c1cd870710ae1fdc0d786e716ee3c0c5e8824513ed06be0d7823515fe09bc57d41af8dce36cc38388610ef2215c3fb8209085a06bc5c589f9048a2de20d7cb7d13fa12d40ac85030a0a157c2088e4f092205f20a8c4bf124904160608019020a0e5403581510a621b74924800706560ee41cd8b8f035e3d2a195c06b02a214c41f6839b171e14c47a585310dba49240d7c38d16d22d94587886b13cd0416060801905321b74035924902a214c40828bcf15fa2f4c19a83a907da2f5c39a8baa82a301ac36e8717041216b42d3845108aa077c27181b9097e0e6c41941058dba49240358531179e246c4fd8b7b0b661bd4082832707722eac25a884b0ff209141cd8bd6820b2f4c57e8bcf07da2eac1cd873517ad006614c80c1097a1c1400c86d5066e0cd408284e509c604f41be826302a23ff41208623070e23620a8c29900320cdc06086d5020a139409e8263097a1c1419a837d09c63ff4311807f00f6234482482bb1d6d041606086dd249212f40608019066a054400383b91a960e1c0828efc82a30cac0608019097a0a6419a883510ae438442c80070e7a0c9c0a884e1077206bc37385b3109612d45d48bad21462dba1dcc6d5127e06443a0432b818200640358007077906be2d08f02833f2f8c0ac8a18820b16cc1c68cce80330304a1c8018820310440be4019897a0a64082801907524a0c0cf8fc28033030425e8019020a06bc4528299250616cc38683c710b2090440c93c307c6138c256810111362c1415ccb0d04df15b447341af803215ca082c4bd053206bc14c92830b66006480d84bd0e0a0a640608007057220d442c8857103243849e183e309c613ac256813d0dce0df439e90d510960ee47b48219020a3e7430d8275204a0d44137832b0f490ae680d806b075a025e1d585408033030425e82990572025c94183a900320e1c2d988990e1a0f1c42b824121c22c8c58f856d1f450ae625e8299012e06be94183a91db5025e14c9283097a03040d782b90dce1c1c42c881927860f8c27484c100321b741ef818b0d42025c0de91bb07661ec422d46a18dba0f7c0c586d10dce1c1c42c8819272208ec003901b21aa1e141d982f9019240b215cc0c1000e0ae20d7c4bd01821c140d784dd027a1b7400386a10c3506be14c81af25051686382837d179a2ddc4fb8b8915f21b9c38384b502b20bfc42b8f6107ca1fdc78e41af897a1c1414c80c100d60df400c813d203616cc0d788e10316168425290ff000e07a41e3823b0ee1238636e83de835f030427084dd0dba001c87b81ae904b0a5c41241af875606ba46ec1910ab512f614c84bd20c120ce41981a2803301ac0c881fd1db20e1489f81df0ade006498348db840206b485048a5832207f4268c1df214112f626884bd01821b740359223114a1b5419b833909ca138c49f83f1269e114488a85a50b5a077c0d688b98ab6161a452c4d10d7a01ac060922309a21b7425e83df034606440c588818b0e03241d94825884e18aa3c2c0b7016a0eca3b8c2ef05f20a523a0c6d5270a4b342ad46a1a03620922d0c4e1035a06c42d4918d08b50f7e03590a103be08041ef44bd818250e425e41a3834606b42d344bd80d6030436e871709a20a641d483ab075a15cc36a833706720dfc1c084e3127e098c0b28bdd269e11442d286050b420df482484bd212a188484645a180d61b5449f913f21fe1b7438b84e308ae11449a786cf03321c4c14085a10b9e188e00381088b9f25541c488f48b4316842e786230c4211c480b8f951eaa415470d8eab207e016c17081c701c200c4a2846239cba40ec83a90571d9a00c410d87708b9f394483790531d9200c410e87708b433fd48068621202515ce1d683ab00d6406c003854183d216942d68575255512a61e7840689431284254932289a30a64060806b0a62418225ecb61179e30647538a5a897716cc31243bd82a21b5447186cf0dba0eac1d68381227e0ef49bf81b9019615d472743bda376167c25d83bd0e55054636a8fb302a112ee27081b308b50ef62428da885730eb480d806b0a620eac0f484bb0572167c87b83bd0c3512ee36e83ab09ba) (ReplayFast.packedGroup 6 0x36761448e6c9b33444c7384d97a22639ca6c8c2811cd9363e0df81629b170f540144d4b801239c2699c2931cd934be2fc93789a4f349c72084152149349e20684111ca933ae291852f0a52288a672c34722ce013c0a24b47968e3b8266fcfcd1bc205c47974cdda1ba303a667c17102ee05e476749b5936a0aec1598e80936b39f415b8f3a865726d41954ccd952228ba532cccd199e29ac0938a64999f04840918aee999b27644de812913a5332ea208e2c98bf317c6be47ad8f5a0b625f4c04d17d12ade1e883f89513075c1c249c993922adc0938a88952334bc6ea8a908c6f1b4c31b83848b07160c2b980ca998304fc7d94cbf810201fc9194cb5895e14342694cad8ca232b2658c36b22cd32b61fa877090ff194c43f47ad801e007c65640e181c21eb2656c31504c515ce05e80bb010201f42b94c9b993632b46c582b31b2132b615b82bb1be502c6058800f21fd32a63ef842e993f01fc03e92f29937363c6f882bf1c21324e4d291ef08b913b61fa84ed118d323e71193c2858b0b14177838503ae032a640c46108ba0f8c21392e88adf10dc2b7855498fb194c9734c6d80fe02049084c6984aa0b52633d1db0bd93196304861a98c71b6436e853898bf10546ba4c578aa64412623c0db01b2356a61cc2090b4d30de8c185d29863107420f8d6a9833086c600c2e104d92ffe1458d0697fb16c46eb45cf8d8a1c542e74bfb97f635a46af8417052634225fdc40f083a35841498d0a97ef1b6436e80688f4f1b7c36c86dd20721b6c19582410f4e32025f4c6db0dba446a547cabd024e2a3a15cc387179109be15c826f148d2f7632485c50c792f6e2dc865920c52f4e17e88288a9f0f742a78442974b1b741e3c36703b60f1c0af4b8f9bf6105c8034b8d81b246225c5c43f0b752e1e02b8b8681bb036406e80e11bcd2e1e02c805d1b912dfe9228e9485371bb414d871e96d744a425791449693196c3134b3d89162cf25a3cb6b168e2d225bdc7a10f461e5c3dc91e896df0434088855696d706945a44b6792fa298a5b1c47b08112d5e35f85049697169407985a6873b0e745764b499d26066c7474b4783423e2a47ec8fd0d451e763ce8756967b0bec3484b3ba83205e40b68f6896732ce40bc816d1ebd2ce659d8dc2927f2ce40bc893e967705bc7144b399bfa05bc6df4b2f8046050a596c59d03ba1394261815e964b11142aa4b1f8a7e065a57ecafd1bb205b47954b159a4e07ea585cdbb1e56105c7944afd82f205bc6dd4aed83ba058a575c07700ea3a323d6c21d05661eb2534cacf139207cc5544a5d8086052251bc16302c202d451ac01121fd28c623b846b0b25251632289449443010414a4a1f8c9e0b52509c43f0ab5282e2b8855693e31fb421249ef80a6098a4f1c32f0dad2776257850d2592134a4dcc13f22cd26d64da89dd0a3e27624dac52d0a4e2c9a311c6df0c4526ce3239222935f0744075820e8ce7252c339863a9347209c43949a18e76174c3c6840d0d35264e18880b2931311042aa498786ea22024bece1d236a24421b4c36922cd239e1b4925c905316cc40e882911ce1752312cdaf0c4925de02984d685570aac150806a92df073403e80f3232d25860d8819692b303f40e0818692ab18e42c649458b7e18f24a0c6710c7924fe0b68f44926f171446c492f8d9a4a22492c0fb0972140a48dcf6b1f9e38da483c1211dad240e32f90969203147c4b348fda6321c2247ac3270f79239e970823b052e0b52470c6dd0dae13741a548d98c924a4a468c09b246d231e328929c8447077c111474d81a61d32452c64727711a2e068868a913f042c33b4085819e0212134c05b04d1224e02e88928ee701643b947a58f4a1d24036800304d9226e37b82fb0e5522661d681e891231b74446c5391acd220e1998348909703cc8df4835909630641cd8be3106a488a425c39b17c61c14441837d0dbe212a441c39b17c60e1c1c48b771616220612a911690d7082c1d1484b8e2e20d61c4865516150e8e1d183a1019520ce2b885a88fff023c49747b1818a031c348477180f6020422f474180fa02042ad473d84124af239ac77f0e891a8610481bc8d3f06f40dc810d26191a5602881488ccf15b42b48c9e8c5b0c5c3594623865a4bea2e7c6750c791686a098de1282e36aa26bc08109ad16562ca903f1d620aec7fc45958b2a0acc15f8eaa8b2b3a7c15b8ff48ae716142ac454180721a7a26bc3d1005112462488eed1b6a05b476f44bd86320b6a248c42d1b9e05cc79b442d82ce05a46f443eda18a0d9a1efc0b50ccd0f1e1b381170dad0ef609a802887730cc4199802886572d2428e8b30862f02dc05c8694859f026c22e42b98ad215b4518426f8ac228ea116c10f02221b5a100c08f037106be38491c92081068e44f942883031b6c9624109811e0c5c16b401b8032141c00d806b0412169c0ef85ad093a0e6c2c3819107da06e4364920c81830f8c99a401b8032145c00c85070036030435e90608183030400d83350c59030600c85170032006c06090610a0e1af2060c51701810416285826e8183141c4d081510a0e2684060401b8036145c00c4097803a1ffa00dc10520c2006c00c8109012e041400c850b118d025e00d8019012e0426283806b244604240c086d5066e0ce449f84e307e2114488a85a503be161a0c0c50700d6)) (q (ReplayFast.packedGroup 6 0x2554142405f801239ec394801d00be39ac05780171bf637d417280cb0146397c0e3807500b2027c07c875d0efe062429f83de80bf002473d80a31cbe071c03a80a71ce2027c07c8017003a37ec178822f05ca032c02f80f101ea36147318e7502da119c73684fb0ee639e41a78dc285cb002473d80a71ce211fc70442859f6a0e12057c0af0013364473380a31cbe071c0538e71013e17ac23a8305014e39c40518e5f002e00746fd82ed014e39c423a8d911cce028c72f81c700ea016404f876323020c3c1428e6b05ca00246c28003800605648c342858146397c6c88e671cda029c7388475038e027c03a80590ec646042f5828527d63992187c0a71ce211d40518e5f038e027c03a8d911cce17ac3dd42ed819a036c0658e7508fa0b0e27d8e78853f11f42ce857e814f0a7c05386011ccd029e0518e5f004a029c0e5922b1cf1029e012801d0146397c053809f053e179c1768305069e37ec736830f1cd60eec41b8e7501b60ecc02c83631cd20e0c7308075109e1d8c10d87d51cca0b0c201430f861e122491e430f813e37d4176829f0bce0d8c7348e7b061e19ac03a87b4861f39ec012869921e639d2182c2ef05ea39ac7348df506c50bb6012846308050bae00b801d24890ba61c18e68853f009420340a7804a101c91e84871cf2028c72f8463039611ec73a80db013e1204739807900b21d8c8c085e70c0209c473340a38146029c057c2fb1cf5029e05180a71cd60bac1768e691cce02bc3d0829f0bce248214fc0af0f42028c0538e6b05da399c1758e690442352c05180c9080902be0898e610146029c73582eb1cd20bb47338221015e032404f80f9004a46c43bf829f03121874310853f088639ca053c0a71cce0be405142e59bea17aca258d9c814f00940538df5015e044c7308075013e028c06480251bf6100c73885eb0f760d3c0b140af814603240898e61022e04540128dfb0392070473c8e631a6636140578e71082a105c73a8e77073a46ea057cd171091028e01282e50146100c73840a3815e39ec00e80171bf60b9406580cd0146399c0898e61013e17ac23a82e8815f044c08b81151a2e0d8405786370dad02be05782e506ba1a4c34b8dfb022604541b084791ce6007400b80cb019a398404f80f906ca0e141d983b5061e39ac18287b70efe1ae4219435d9a2e044c08a811706c211e473985e70c060d7473844798c720e121b0c0af05ca345c924869086bb007400b8dfb05ca032c06680a31cce044c730809f08da0ba617481c10cd2398a174c0750f760d3c90d40af803a005c6fd82e5019603340518e6700b6044c7308075022e045404f80f9004a345c39287290dae39e40e482e91ce611bc05742e98c6a09f2057c0af0f061ae2172c2e51bf6036c73a847b1ce234cc6c280d901ae39ac73183bf2376105c73b42e585ca39b41af8d8e85cb0044174848108f239c473a80b905c90ba60898e6100ea027c23180a31cce016c0578783017203e40088e730d7239e4243847d1ce239d4172c41521fe361213ec557088508be00b801d1bf6033406d80cb08fe39d2053c46b08ea39d48798e7081470d846fd8162813f0b740518e7b0046027c05385fd04f1029e1ae809e814709f404fc09f05ba03e40128011002e00740118dfb1cce0ba417082e51cf639ac7348dad1cea028c34680cb00be398c6c28fb50706398405382af045e0c2473292990d1e39e46f98117098e397c221816d1ce6462439a86b89be7345c30188b9882a39c2053ce6705ca39a41c180a305d239ec6fd80a7086739e439488b9098e161a053ce6705ca39a41748e7b0c7239cc30e83831cc202b407c80250a861ae43c387e508660f2c0ad8e708147399c1748e7b090a39cc2448e710796122c73c801705ca39a41708e6b015a029c05180f9004a004400e8fb5070639842a186b90f021e1c3f284330c3a08bc732821b0e6200c46f94dad85d239ec6fd847f1b5937fe235847508e239d47388e73010220da6fdce231bf639d46ff8e71018e376620d8dd89c4736146ff8e71018e02d42018e11802a43fa06dc0db1be5382673a8e01882a37ca4d2c473134a39c26fdcdf31b22399c02d81bf03a2075c0ef8dfb1cc6398473c80d700ea37fc73889a51cda0a3c92c8e6b1cde0b840199186934b11dc23789a49bff077c73c81db09f6397a6fdc1d103b6398c0b68e5e9beb03646f9cd331b0937c61408e669bbb0f642744d9788ea11c46cb427f84fe361213ec2e304f937669128e6e84fb09f4735427f84fe39b26eace6b1b7f0a3c73641fb9b7e07ea6e5c4151ce9370e1dd86049b7f05b40b24dbb85be4c5245cc1df0e5218e445c4db58d320c0a6cecd9d1cc9017e02f80ed019536c620a84171cea167473b4daf88ce11942358e71134b39cc73d85fb134936b617082e51cd647ac7344d979b2e39c26c5d26121e50f5e1eb90f293530f5497e46698cd20d6a0b2c1651cbd19a620a840d1b0a4864737455185660c0a1b0c3611cd9153e241854e86bb0d7473642c386fe1c6405c82f5058608bc192861d0d061a5c3348e7a86c701dc4d4406180a6345c0df81c50386070473c8e5f1cc211f42ce806100fa044c2c2857f13561c9c2a883630456362a6d4c07700ea39a43dac3831cc119ae170805b109e1d8c3da821904421f541588e690cd60e0c30e837f1db1) (q (ReplayFast.packedGroup 6 0x48ca2f2c31d078517360ef87290372122c0c885868b0305b40b78d9a8aff070c0fb45518dfa15d4343872a89130e441c58b16806311c40184083810626d479c82bf1ea11206930840288f3004c011814488d304ec09a81e488c701449104433939210cc091812913e910ce5138121172d102e32d92e0880b11bc98843db8c92488a1ddc37904a50e86959826103110e76086819686cb190c324832486c7199c66943618c8e23da1aec6c321cd0d6e2e680ae867f1bb4761871b0ed221d40b393f68667192415382d8861f20643e0833f0ba90c1665586291949097e09d825e85e3193c12b897e85db04ec97142eb8cde24da174c67524810b961fb84e8859f1c340bd877910c10b0e12a8b36850b195416d425f84be4b8a13fc025002a050a138c2710246049c5464271957604845cd42698102120c9a6422f9ece3c2c0b48e32844332742b48cb68427349c20d8e4883f717142df861a83972cec66f41c7866604d4972418f8cb21a6a0c4c6530bc9061e1f18165884e23420abc3e304764c92097c649054e190208dc0290b9a0ab4057411982821f7497140af887e4952055c25f02820d2a051c1eb05fe3ef47e286211f6d027e323865500d5018632a82ce80bf0bec9a8405b821a2582002c46901aa150c0c387870f061f943aa842f000a021a019c0df24b500c61e4930a802f02fc34984850c81000e0348f0c800302bc736800105c20a3c7354001800600c40008daf06b500060188d330002000c07b80171ce600cc6cc4017813e397c699847108de005a000c0010062000c05b8dfb01ea37fc73a8e7b08d239e46e18e6c800300c41a7805b1cce36bc04f8e5f000634cc6c28e7506b603d473180011cd5016e0198e7100b647b473a405b806639c4234846b1cf239ec30392388067027c72f80031a66119c23a84731cea0d6c00bce7b002e39e2018c0af1a66361402d8e650436000c06680310e86463c135805f0f5600cc7358dbb1cd209b404f8e5f1b520e0c13481c71cc1017e02d8e65043600c43a1918f04d6000c0668d331b0a015c0308da90eb500c602d8e651a663614018809f1cbe000c06680b900be01b202dc28b1cd900ce6d4809f1cbe000c0788e63038603d473a80cd017234cc6c28057230e00cc02d40658b3e08ba02fc16d1cc60d6c20d805b9cde489445c4003800639c402f805b090e028c73c405b80b639d40018e711a6637646c2405f80b639d46998d8500be106c737405f800639c41e780031ce2100c02d8e7500be000c7388dd51b22399c6fa8489090239ec739869900f2101c2f3866a80b7016c0018e71023202ac7398e7b000639c423d8dfb00ca4c1c73486211b22399c1108dd505c2217449041198bce2d8a055c0031b31017e6cb8e7b000639c4004c5fb268d000e0048dfb00be02ac001405f801237ec02f834f02ca046c6998d851bf6072c0e18e791cc639b46d8944e80c30d3c0048dfb02aa059202fc11b00c200246fd815700bd01866c88e671c0239d408c8d331b0a375417082710f521f3408d8df500b639ec2088e6f082e39dc0048dfb0f3e39940308e6302be397c0e58e7908fa43ec8ff86970e3219b208dc0091bf6000e0af8002823317ac08c40039c0239d4001811980b639ea001c0030bce37546c88e671cbe380473a82e11bea37ec23a800706c613ec7348e7908fa4c1a001ce5f1baa364473382e11a6636146fa8057023239ec2f584750356213c00187ba8233380402d8e7481b70b7c2a840ad8faa19b2051c1cb013e397a050c5bf0bc9016e23f8dbf1cd639b402d80ef1b0a0a04733828b0146028473b40a381de361473280b70146398c354847f0e22036c0568e7081b717ec2c0815b0d1e186c1ed86450bc902b6200821b05c237d40048dfb04da463c3a1918902da017e0af8e5e80b739b46f88dbf1cd639b40518e631bea1aa402d82e105260a2c6c28e65043602b473b817923121d0c3d5918f04da179c3df8dbb1cf239a402f83cd1ce502b617080a31cc61aa423f84ab0b3a39e44d2809f1cbe36a441d40a3814e028c73b40a781e61aa423f9208814734cc6c2847f0143107420b8e6f1ce217ec2c0409f801237ec0af405f838a4d7a00bc00700be37ec00b82f123e5017e004801f001e00840408e7308da39c42fd840a802f39ac7318d85002e399c2318dfb05f61ca42c28dfb24fe17f43df401785f605b405080ab015a00246fd8001069e18141da80170b1249fc0fd87bf0f26179c3d240178e52118c2c240099bf6345c00e8017004a029c73880091cc2046408d805f08c611d4239846d08ce39ec73c8e731cea154c22186350dae1c8c09782fb03d1017e02f8e79013e036c6fa8e7505d639aa04fc0a71ce2028c72f84f11cee017c73c80091cc2005c00e809f0386398c6998d85031247c46e541898b3e02dc06491ff220a0e840c78212813f029c73884010312399c0048e61013e0d8c174418985f209fc0538e71082a0622117c48318ad062602f8e790312002473080a71ce2028c72f8059013e005c00e8dfb1cea47c423e8e63038613c473b859d0afe14fc2a98e7300f20f2c654875c8313005c00e8dfb019a036c065847d1ce902be6c88e6680bf028c72f80a709f639c2004c0a71ce2028c72f82c3003a005c17280091cf6060c0538e71004a0044394805f08da119c7398e750d52) (ReplayFast.packedGroup 6 0x45c204fc7731732027c5de85010f0e1c2c5e7409f813e192c5e6409f8f0e2f3c373817f1766144c3c38bcf0e0e2184409817f1766027c5c483270b3607cc4fb432782fe12545d9429b8ad221b20a7d0e700d5027e0bf8bb30a2214545e685eb17a2027c5e7817f176615a4376873e813f27dc0a78ba7096a0a6c1b8809f16ed0a6e0bf829b0df21c4c3b98534853705fc5d985eb17a21bb42b483270a2a2f345e280bf1205053e2f58bd102fe2ecc2b4879f16ee0dc427b829b0f3e2ddc1b89165029e17ac5e886ed02fe2ecc2b483270a2a2f3429a8495063610dc3d2909089ef17ac5e886ed02fe2ecc2b483270a2a2f3425685550aae10dc21d862f080612543d28f8309ee42e23d2c4ab01de03cc48d479f8bd62f44376817f176615a4193834f02b2027c256855713563e1438893a0813f1b640bf8bb30bd62f442b4913b0ff6204438b9171013e2a2a2f5c5eb179e1e1e36c879e859f056416745eb8bd614545e6817f17661b9c39f855f0f0e1caa2f5c6e702fe2ecc2898515179a195c24a85ea8f0f1b0c3cf4783863a08141e147738dba1e7a2c5d1cb10f91456280817f17661454545839b17a215a48e08875102645c44fb451582fe1dcc3278515174e1e0c2af858a8f0705fc3b9864f24462f3c56a8b9903320ed40fa8bb28a2b05fc3b9864f076a2ecc2b08515033205fc5d981f50f491c2e9dd888a83eb12bc373851f0e16240442c885710c21fb43fb8813196a44a428189250b2600f40e18167025a037c3b581f48a0305fc2888bb2864f27dc1938bcd0a0214569568bce8a0305fc5d9851517a2437c43085010f050c9e0bf8bb3064e1cfc5e7432782fe2ecc24a8bd103be0c9c2c245278e223f2a193c48b090e11f48ab852683bb074c8fe417f8f762f3c0bf855f03ba1f543c38bd10ae22e9c25a87cd178a1bc42008617177a16c44fb85190f96466c8b48b77064e1ff41b9882706ce09942f947cb978a1bc425a87bb179e05fc2af81590a321f2c28185310ff24eec5cc47cd8f76184c5e747878f762f3c30987bb179e05fc2af87870f9a2f323eac7bb179e05fc2af8787179a1bdc37c8bd10f9b2f14200865d0c2e2ef23e5cbc502fe077491c8f788f6b14c427245918f6a232a0eec59102fe07743e581630f761af45e747cb82fe167c31791dd021606da2c8c59102fe07741ca81628f771b9c3cf86dd0db62e645de850d0f951e7e38b87bb0ca2195400d8bbc8de74c6c384454789624e1c2a3811d0de516f62de88c68a1f10343bf435587c649aa0bfc79f1712244c48b93d502fe123c24e8dde82ff1f345cc8355177a05fc5e8850f0a0e1f546e68bce86ab05fc5e88787179a1f545e783550a1e141c7c9860d17891e7e0bf83550a1e1f543cf8787179a2f442838bcf0dc61c2c42c8f93178a18345de93bb0f491f3e34f82da8f3f2f443c38bcd0a0e2f3c371870b10be1cec3cf45278c262f12287c8371712149c5e7916518722a2c4fb85a704061f3c5cc814702462ddc4fb816302b2143c76f47cf906e2e242d382030b4a05fc5e88527179e45945bb89f70f9e2e9c0b181590ada14647c24527906e2e2461c87cd151627dc5cc81470a4e048c69487ba906f1f545e7817f17a21e1c5e686e30e120d5442f873b21a62be41da89130d460bf42c885a51696169c24e93c127611e7e869879e8fab184c1aa817f178a1e1c5e68bd10cbe1bac34347cfa5a2111418d4355891a0d545cc86dd0b521f3c10490e712691f3e1aa8b990f9b1b743ddca8b07221c5c3cfc65515f10d5624685a513ee05fc3cf8a8b07222be432a922306aa2f3a3cfc48d0b52141c1048b890f3e2f3c36c90e719f51e7e86f88590fda0e2457c8655110a162c1f1879e86ab2f4409189dc82ff244c48b817f179e226c44c87bb02fe2f3c74a86570a622e643e685a902fe2f3c44d83548f9b1b642a88bc50de2100490b8bbd0b620fac3bf88c10ba50d56489891710d64f442c8417f8f760d5424685a913ee1b9c0f087050a0e14e4383885910ae218440c87f70ef21f341cf8b7702b205ec0bf811d082a106c28284ad0d7613a42e983f517791f365c4838915f21afe32a926486ab0d541d48b7686ab1eec1aa86570dd21e1c5e685070bd7265c38343558f76141c3e18bc522da215c3e287f713ee1ba41a7870502b2486c1aa93830d7e14142f5839b06fa3db23ddc7cf0b4a169c5a58913122e1f043dd8e95179d1eee48b89131696169c2d287bb0f8311fc02f47bb8e0a169c0e883b50e561bfc5bb89f706fa058c3dbc51b046d1ed66c685d2896f048c25b8cb48f4b49945cc479f84962e9a3c3c7870c32145c5e747878c322f3c43e8859103218543088bbd178a16c42e983eb0f0750e45cc477f8b6217ba109c213216d1dce57c839100d62a2a3b4c5711d290b46329831105a101361fc804d08b91d8e24a90ce8e471c8c676866319e51c8e32d865f19d11c6e6788cf70cb233d235ccfd11eda05b471c46ab88fe1aaa348c21b057e034c01b8b7a8cbb16c46d389a30f19190632d865d27850bde320863b05ee1a4a343c83d0d3519be288850b0a32288a041c083136a39fa336c2ad047119ae0c88ed88cd33ebc7a3816d1c050be614a827985f209e231bc1d707650db61b6925c8c530ddc1a386cf0e25181e11d8e86814319140504603815e1b4450945fda166)))) (q (q (ReplayFast.packedGroup 6 0x2c22719d08117bd131e2b88b3b098e49dc2aa4e2b845a0512712cc9d09c5376e4a88dda9c470e341c7806b14e5170e088869484c3194c13045c18b82170c28d4b37877a32c2534c25d166d28fe137909283df29a40f581ef147d388671a8f0d02e63f32700c4a7093e032a58cce01163138261c381a69c030e2c1c48a7099330c540594c5198a20e2c56c4b1b87222c6a445c88b193137fe64e86d69bf702d483c4df58dba12fc36b4df3808613a26f8c2a505a937861d283a701950d7e196835f02be042c1a4451b8282146a6efc58503b2156a6eec0c30aa92c6655383911631376e0a38f0c9bb3077c06541f58ad207d247cc8f91735146e09c80288a1b146c2868a249bab390c5ca4dcd93e60e1c50a478983c21e226e5c38d2071370e64f83751a4e082e10585e49b7f215c87088a29b770cbc88f83751b6f096c89289391b6304340a24915922a423a4c9c23b132536be070869a8cff24dc33f8d26932f265c0fe4dad95da3da261cccc110792f4e32d8bd292a308249c689511871290652086a49b5319fc34080ca86470c8c8a745138a26162a43ac79f0ae221d25fec4b517f9368636a84e29b3b327427247c18f821caa6ccc6dd0dae4a7c26d84589b2f02e4063820c927f24fc6cb8fad02e23cb26cbc93f1bb50aee7418f3d05763d4a471c4bf11c5364659c8fc09b1f1f0474a4d8d84ea4fba41dc6d10daa20ea05dc0bb018a031c0eb81d11a96361622a81b892ab11e41a54007800e2552210c0070841245e0038916898f001c26347c1800e1f022f5c0070bd520f6003883c849f001c127484f800e213a280c0070a0125460038950861b001c18645fd800e17f21d0c007074109a600382689a97001c9e841e5800e0792234c00708d10ba600382e89a67001c8cc49a9800e26a24bbc00712ed017e003805e858b001c1624d29800e4aca2c1c0070b052dfe0038b7e9097001c42544d7800e135a693c0071bbd0ee600383b883d3001c0f444a1800e1282447c007111d345e0038fb499f7001c7b941f9800e07e266fc0072781334e0039306999b001c991468d800e1a32184c0070611330e00392aa8cf3001c33c4ca9800e490a652c0072489032e00380ca8053001c0144c9d800e43522c5c5610b15326e373850d250125be87391e300351e7e3388b3b0c6a1b343cf8383141506ee003809b13062214468896f037531961b990fc98af0c441424bdb8caa026c16c4bd38e762f4c34e4bd1a3420f0a5e7c0070f86154432b82fb1b6e4f425e6c023251d0e8e00383a3063a213a5e2c6db23c5046e1f883f702352ef60038a13032a4b4c21f8643070617f431f9243094e0236046845c815f02bc1c18a129767122c2c240af8c8e10fc057863f0b8a1efa5d3d2d30da22e625d0c1911425265e4cb8d18973b04749714b99887e02bc1c185589313001c2638989005118d62b886d10d96155431a8b3a8237001c509819502352e265bb86d696f71bdc2988b4a96ef001c8594b4b800e15c49c787c116752cf633e8936967715c439544ff84be13fa474c00711d12c5e04788f695f315c42d344ff800e13fc95f82a5098d2bae33e87c295cb194423041cd839a06b41064a9187e2138a1dec00702760ef2547c145127123362dc88cc859f146c167426184c20b6a545c64725b529062af8c38939327241a5417b9bc238dc2c78e3282ab05547b581c502f5287e2088fde8b230fac2d8859093ef04fc2744083993616540b8808293bb196484f49c98daa13a24dac255254d269637286590de50a1604d8284932f167c9fd4503896a140a4bfc13f12eb13a436a834892c316c420085d311821e3249dce21127638a24accdbd08223cca47ec48d11f90806102820092ab1b5426382ad0709252e32492b725b125165728e5b15e9250653b838f15f524d613d8c64924b048c65a48999fce22645d0492180ee01cc03c8ea8922f1b5c263c4c7098a00a248ad0950d32417a489c46708d6119485a432581e20efc19247c18b4e1f042d246278e12216441586f30566189a481c6e517b52406097848511b11cd640c89108a5b14b42c5419b83361cd403648f7854e47ea210c07f084122e605a80c7095522662b68bb8911715b4661487da1ba438c5c8487581860c6a436c5710f8521ae13889cd025227e2036c02f01ae05cc036485d81ea12aa38dc7230e35213e43583c290930a9c4a2483d8daa1304261888f254d029622e80a508b120ee2408608906f144425a85612335204628f93868ffb05bc6d042579522333455f8121173d007600e814280a7014c8be424f849e095c01447fb8ff62a3c091812117391fee51689cf025227ea193c32718822b440f58a408fab1bb437a8c1e8ccf199c65c47c181e61f020a7d1e3029d1f360e992568ce7190c339401b8ba2006a00cc5d100311f2e23694428d5703d435547bb8e522cf23d2c319143d066e0cd89588f3f190c4a042498e0a092225ec64f09791e1e0398aea89fb1b9c27e40d381a6457a122c6ed048910b60b5842c846b145c11a47738c9a252a39fc3cf1bb91c2e889925908b917ae02791608a2b050c0a3805125a114060eb930689ef154c88842138426349c20b8413081e38fa109c21309ee107420c8e4689ef426c20f8e3a8427084c84e4371a87e420a193c32703da07cc555432792ea28620bfc52d122a) (ReplayFast.packedGroup 6 0x5943868857091203fc29b8dcd043e38ca099c3e3047604ca07fc70d10ae1fdc42f873b0dce05f408e80ff1f662efc1238b7313e62e140fe81590a062eba0bec6e70e1a21843bc88570fee1f142a88bbf16e627cc5c28159059e05f41db8b57082a0f922a8c70d0a6f216441588190b664f0c9c883e3047604cc00c421f8652352a099cbdb104a234207fc11d10ae1fdc42c882b1032132c0cc85b327864e4494a83e707c600fc27484ad0f7a087c07f81330ece1cb402c805d0a09140e5e788e30abe140c5d1451382ca08ce04f8387033e2f8c194823287cf0f9c2da85d28913059424481470e0a0df429c8f0d0c1a2ad48e8870d10b220649e2887689ff2a9c4e381f3159912260b286bf13010f766898e34848f2f0c5b9887d177d0876907888302c105960b280ab06ea1c1449c821d00d604fc71f421d8156327c0b28dbb06ea24e41979117224a0e641ce8e57021a23a43828dc302ff14ec5484165930e02ae0558551065e30bc0358b1d0a2e05fc3068b190b7a1b9c383885910ae0594589417f8aa202ac0358c2f02fe091c1c9821d0c1a2c621c9c9c10722275a123ca9307222c0210ec0ab0aa201ac58e8c2f02fe1b9c383885910324e4411d92e3023a4f0c1f1821d10ae1fdc38290a7059e07b4551853b25a108762448aa482ff0cbc64f83890716299c53789bd0dd207cc60689670a262c8c2af8a6d0dfa3a020b2c5b3107902ae28b825525c60474197860d0562154419d870d10b220643f6882b015606644da817f1ce223b41c993c327221e6c1f1803f048e08740b2927882ff0cbc16180ab136a095438688590fda4b8c08e860d0aa20f7465a8a2518e205fc5f743dd84aa4b8c64f80ab065e11a45af83bd0aa21c1416189b50a6e445c3868861102621643f68819241e047436f86e7196a21049e183dd17da27fc0f989672496157c27f8bea87bb0f8c38688590fda32d442b90e111ea288c8e08a2f0dfa1b5c1ee88d091eb1c34430877902b20b3c0be83b700ce0a3c59c484198ea2fcc0bf8a288157095438688590fda4b8c08e82c30aa202ac4208cb51542308c5ec8a0f03da0b3a476cc4111da30a2420c7ed071632d45598a95138605fe0f982ce815709541978c9f0c1a154436f80ab276e36340f286d70dfa210447e88f5187a2a9c50a817f18a123f66208aab18b628640bfc56902fd210636f832f193e09540558d8d276e079436b86fd0e1a215c870860d0aa20e2c42088f5159a470462848f5993e095419780ab276e079436f8d8d0dae1b843828c8f07c63ec2420cae323822b4241ec4af11ea30822a8c517185e327c47e86df24921544306883d00362d3c69a88410dce30942579173023a223e971828b127121061c48b2913be2c2486e86e902b221f464d84af10ae2d5442087f71cf920f630688fd163223f436f9249105e2c742a8832f0e0a1b9c38384cd1b7e08ec55892e312aa0eb476c810d1d06065a2dec3890716299c53590dd095e31122a8c32f193e23f42a8883d254e04fc4c59125031a223a2a8c5bd11fa2c742a88b188b7b09742de45518dbe4924417832f193e1b9c3838c8f099a36fc1f1823b1562272488b93b70dfa15441d683ab0282079424081e911c23a3a5a7cb4f0c1a312a5a7c3890c1a2d3a589cb1307222a82617c32f06cf1c0413b836b06ce0d7e1d3835e963b30bc58e8391155530be1c4838b14e923f612a86df193e492447e855107560eb443380ca91fb095488b86bf0c1a23f44e5c28f050923f616182550dce1c2442b90e10a2e21643f692e3023a0cbc61a88fd1d26272c4518cb5185e0e2c55f4c359a6a4eec73a49cb90ae1fdc4e5838b18b61ebc61a48678caa024c43348fd8caa026402882db08c20bf447e4e93828a04342688b6e93972b8c4e58a9b048a2b121d9ca89076537fe37e8dfe9b8715bc6e14e8f8526084a6ffc1e51bfd3676128825b068a3672746c4e504693a0e37e8e670ae214e41978c9f1d0304646fa885503c939fe28d888f0699118e19786df2442118c12d92e285cb0cc428d82e5077139f68d18bce985f30a46df8c2e96af05645ab93829cf70eb473cc3ab199936de6db91169cef05645144e5786ea1b5426184c111d1382614b8238834f382472b81a69ceb2aec1c58c2a9ce7452c61344f389e62efa734c38716f134d65268c4d18fe437c1c4885916a21fb412a8b9d27012d7e13a8e688b170e445af452da70e34d4909906483fb0e1c0f9852d0b16157c0fe8ba29ce332d46124e6f973a32d26a5c7c5270521f632d887c8f8715c42a887c30d12352a736c1e51be939ae0b0920f0986139225ac4b5196d39a615282389b1b363464e4e678dfa2d2a279cc7f09e6293269bc65b19b5225e69b838f112d36361528d8c89ef13dc268488b8ad2222a0cdc543033528fe0e58a3e85e302541784e658326077c2ac4e638326156a730c147156a3c3272fc0c30ab139460938a0c95632c8c5584aa9963629cc1c48aa896370e2c58d4721832a1c82727ce5104b609447274e5b871a027a72ac0191d5939461a3834d02760ee2727c3bd07720d22591c38b1c9d2ac65588391164530361c58389181a29ba727c38914f518de19791170c6e44924aac33112a9391e00a809c9c270e3c7094e43871a26f2720c259050938fe1ba853912a138f622986a09c77223c9714e398712)) (q (ReplayFast.packedGroup 6 0x12dc54d90df10b21fb40558c110dce0d4412a828505fa0c5460b88350de6197c60d41018266022c05586e7001a1c1c42b87f700aa4c840a987d1095e1b9c38388610ef2215c3fb88590fda24940ac83010802040408e869115b5054e055819f18a61004180413380aa003404580ab02a61b9c383813310b1054e373870710ae1fdc3e28a290e5a3212099c2550265022e119800d80aa022c0be80ab0dce1c1c42c87ed001a09743258e6f034d0036006817d01561b9c383885f104e216440c808b00aa091c10f8153278a38e20a9c6e70e0e215c3fb885f104e216440c89ff125224ac5f78bf1160613342d983e709fa1004121823d0cca17cc13587a10e5e12e40a98504848f1b9c2e1861f034d087e12a87ed10321b7c18a821f278a280c4928285152d087e3278bef1052195c0fed2270d6505f6045800d02fa183430a8e690e1a217c41382cf0a1d069e5f891b317e905f6006870d10b2206402a808b02fa4f145b989f1140504ce3f68e6e811704cc04581a721ba21643f6825d1cdd069e04580ab03fa4bba045c1fd0266003486e885f0e76209c37480550e0a14e41be821f0c1a022c0a38f0d10d610cc4ee85f114c9022e006821f0c1a07f486e885f104e022c0d38387071216d2045c0550e0a14e4006837d043e174412c8ffd05620664382837d0a720e1c04d8eb7006e022c3ce824c843f0154382853906fa04cc37482d31caa07f402a800d02661ba4382853906fa0b4c30d821f070e091a0fec7c702661ba402a87050a720df430a82d303fa3952169c61f1cc107f602a87050a720df430a8d6705e2489c4428ab700c104ce00690dd10be1cec37480550e0a14e40fe80ab05a604cc0ac85bd05160a4c14782810c360c0c86d838920662caa181c33b0562194c634829724363d147af8f4f1b9e086c17086ad01b21e543cc918f0f7209b4481830285a71f1c0fec6e900aa1c1429c837d09aa17040fe814709123c34819843283fb015482e8055001a1c141be84d521ba217c41386e903fa183412c82d28b831c1429c85bd14550b4e47c838705a62e5a0fec0550e0a0df486e8859105620640fe85c089ab015430a88770e0a0df42e084d50031170638285390b7a289226ad0dd10b220ac40c81fd1ba90d461c48e6f00360974584417d870e2db2099ca271456277448189a513b20a5c17e8255220d003637380550e0e216440c800d17b24f145ef860d0dce1c1c42f882702fa2f82006c0550e0a1b9c38388590a72206400680ab06fa18342de8a0f278a2852006c0550dce1c1c42b87f710be209c0998a0f142e12bc2dc800d080217cc1a8830082670154373870710ae216409987050a7221843bc87f710be209c3f681590b7a0a2c2e08767095e0c045ce8101820213523b3cc27059e30aa2e0c61502b21c1c42b87f70f8a216440c85c1060210049e28c488b831cb461341338e0a14e41be85bd141e285c4f584af026516f62de8a370f6d16f63db8163241e073c710450f870e2dd2249cc3913ed04ce2dc8dd681ff0e2c1c489bc80ab124c28780ff0dce1c1c42f88270b7a17043b3813300aa05f6167861517c904ce099817d00322dca099c5b90dce1c1c42f882710b220ac40c86dd249204cc2e14767892616f46dc45c1892616f407f8b75070e2f822dec50f01fe1b9c383885f104e216440c86dd187204fc7fd84e907c616f49e18bdf0b862b5471c45bd90be209c60492490b79124e35f850f01fe1b9c02a85c10ece069c72a864b09251d9e38388570fee1f1442c8819187204fc7fd84e907c64f0c50a872d189101563e6864b0f8601543b386bf0dce124e383885f104e124a3e6c7c30d7e39542874493859e124a3e1c50f01fe1b747fd924925dd1e6e14592e28ecf015435f850f01fe1b9c38381a710b2206461c813f1ff613a41f193c32685015635f850f01fe4a0c61c813f09d20f8c3488ffb00aa49ea348c01925c6097466a45f184b20b4a2e0c6e70e0e215c3fb87c514321cb4629450f8be2143c4c045b5859e2bea287c50f04ba13b64638cad0b8213b2287c0ff0dce1c1c2da86910f8e1b9c383885f0e76209c42c88190b864f0c3b3838b17c2143c5f24767953a0b3c54c469190be209c60487c70b7916d62f880ff0d221f1c373870710be209c3b3838b163616d4383885f0e76209c42c88192786143c41747678dce1c1c42f8aa90f361d9c4e6479b904e0b3a3b3c70710ae1fdc3e2872d88022d5a348cb1d0be32b5434841f3955a07cc56942d38b72240c32c89a5052e17c417e82d304ca2882348cc7d01fe4bba2e1cc0b180e0b3c60445bd9822305c41a85b11ee2306a27fc4ff194621ec61e45b5859e3132287c6590a1e063a172c6d505c915469c787c28647193419145378dce1f52289c4df0b850c9617783248a0703cc3e644f38982262a1f2c2e10d2102160168084876f0cb467242c580f60b120e4c037112500ce0e28032800b072400243a1a7520e82167c6f11199091e3868861102621644158819013e07f427989f3170a221c5d7421f82ca122407f87050a721844306821f0e1a21641238551070e30944f88a14848f1c3442c8387185227c450c421f812e1c3442f873b10b220ac40c870506fa027c0fe84f313e6091c3db8aed179d07f62d98133a78604cc9c840ff8c2203fa0bec387071a2c0207fc60d0a26) (q (ReplayFast.packedGroup 6 0x97412d817f0b6a0cbc1a48535028a043401290a1016a031c45c8045074503fe07f839282ff05fc321926482ff445c128825b0602172c64e808b0dbe0cbc36b8025193a05fc2208e6313121614245810282ff009425b80c5018e05fc37c8693020512de0cb90a0887b475c65543e1887a4952110c57d04410f4e32c8d3686ef3fa42ab42218442424a1bacc7f270e329a1b1c3630ac2199a1a6c04521fe010c1a6434b892a16620eec1dd1d950b2e52683eb145508ce16585250a5e2af20a8c51702a102ee0ef80ba8117022c1a5837506ee08cc29a83d3050e46ba119ccc104650f4e1bb911686eb0d2c04583750a764e3429c8233846625fa1b8c6df029d0da67c0930f1b9d0d2e36f808b06ea25440a7434387a61b7c081832f1a5d0b961b48b6084db38a4838841520d9093674585811d31022e1ba808a84074fac13682e120e907ee36a84c10a360d2a045c24d0116087418e80eb0785022e1269439011609341b88c9f05c9077620f84151d89022e88b808b03ba07ec126825d0c36327c172824d04a2096c64f8301004a395c143808b0dbe14ec96d820b078625d49038203068626241ce835107c207c6319838483bb26cc045d117049a022c36f81dd072a327c12d82511cae0c040f886190c22489c25b84e50b4a0d0c1ea87270e0512de126837103e110d62c58e02877305a47b141f183ba0e541268c9f1cae022c27186110a6207c41cd870283e309340458975068607740f88c9f1cae138c36f825104b6168c180926106a9077664f824d03ba0dc417241dd849a07742718c9f1cad0776126808b04ba14c44ba84dd068604e40a086df0c36094464f820b060212e41a883e1086a349a0b2ca390ada298a045d117049a50e404581dd04ba186a045c613020a059404541dd83ba0932180c3b9096d041628b830081170ed404581048b8f40940b88f468b83383417845bd9c0e103c70245b587f20094547424d951609322d5d035205e103481b458ba03e10548114017802e18f229bcdfd201e1054804450f80a20fe21efc3df1c1513f67059035082a40da266d05b20b2104470f44bb804a00540a243dfa05e104481a43b78dbe327c19789168747100c109436996620f7c5a943518bfe498488a8480866300bc0168000861b103c6e442bb892a0d42045c24d03ba0dd4045421d808a43fc0a0834c8117022c146829117a20d32045c98701161b7c186848d06622d8c879847b24b20edc2fd85ff00421304311873f24c20e8c25d85a306d208741a184cd09fa1ae432d8c1f05762da227eca630a6e135632d8686899b297c5b28c1d0577056415d4331a5b60cc471a90850822114483d433186e2168c1e18287276e0d1c36a86d30662327c73f844707c10c3696d84cd061a38d4847861b082a0edc84244cd930e0dc41aa911308b612ee03d8e5709d205048c985e501390dc6270893886ab0dc41aa93fe846713841f882328117022c180c5110a322912172ce5709c613941f8813905ca23a2045c39b06ea14ec04585e7076e42141808e3500820a3414182911d6e3ff4812905f07cb086c1f28c00876f444c2fd85ff211a4254310904906d301fc36f84b91cae278a180c4150822423c83d82fd88a249920eec1dd0a0e0bf20eec1dd0a620bf20eec37703ba18a438986f9051a38d418083b7082a12a484241dd87360772110c36904410776387898722aa184c1bb86df193e395c1979117127244941cc86d704a20a1c0ee839c89731b4c2e385c9096f146c1a44489a4724d1c74a42f185e241ea1f3c12307bf0fac4d693c487bb12bc53f8ce319ae1bb475e43b78602423c1d0c45124450886668856d04410da62b0822086ab50c42068e2c86a3211c3514217868e0d24027821681171c6c0454301a0f6263c1468b6305e338d4208908482fb0fac2ed88ca820b0bc40be81050a32296a082c50705fa04120bec2f102fa0c02186c5e10bbe36841a3430195c2261c1c88b6082fb05f456f92f50b1505f60be8377060218a487e87130df202fc14383c3122a0c0e88e920286030e6c18041dd92d20772180c98722aa1c3c1bb824d02fa1b7c64f832f222e24e4892839909ba04e40a081970dae08ac0f28969050e077618d81dd078509364c38dba82fb0ddc0be86290e261b3c37c8349049a0bf61bb87130d9e0d24366862909c604e464f825107e239fa126c04f028a0094203908522aa0a341fc83dc82fb14c417e824d182e2964646817d095e1bd40ac84d30fd61fdc28284010c26339a126c61306ee14c417e821d06022fcc73b8c8508024f5c7b191132472101c2548b6327aa0932180c39b0c2602fc8aa83770a620bf410e83030b460c04186835102b2292c2c88a5286a330242c88c10861b3db47b386991ead0c0e1bb83c306030a1c88b42fd86ee239c1b4832d0df60edc0858a1085e3316419783bb16390b4e1ef85aa84e32e041c78aa284d7193c03f807b0f5a0b5a12fd295097649e4173906684b30c34359424d9c8e116a123c38515120e72121c027062a093c3278df084670b941a4421f87120e1c4e941f3871629f20f5c3871725003628b800c838f07ac0f941a782c216820cfcb03270e2c120beca5902462b7a0a9c1c704be4b8c1aa83a0826721ac1388a2a820312540c7408b817e425202ac53d1acd00360458101001a2f8c02a8bf3140e) (ReplayFast.packedGroup 6 0xe44557425384a60144636826d026a2ac2129c2530f9109b61f9802884a7014432b865f0bd2135c09a8aa884730954197808b07660c1c88340e181c21a72119c32f193e01140458345027604d41de8b77043908b6197819109a22e2a082c32f0116095415381050165087633682ad04e60eca10cc85916321cd455441fb9356076c85041e58b922d7a06ecc9f077a171406e41dd955e0e44590409d808a0de404e861a83171c0c1ea4105860e0eca04ec04505264f5c0c58105013a01141bc808b051e0a2c9718341027e143c1a18539046a483c00688db00360794527418b808a02740c582551395062e04e84930316022c006804506f208d40ee41e5803236446708c4f05fe2d4a0eec0192061062e0c5879b0089062e0ee809d008a0d041a2808b06f2124c082828f0502123409a813b0b8a1b7c64f920f11b619b41de83510a7208d40f2818b0206195c0fd418b94c62da467b818b18c107ee37686872679079624681e51a5e040a0f2c599023a171425686cd0c12195c898870d10be1cec42c87ed0d3632540f2837483bb02740228341068a124c1bc828103b907961f58e5283bb04d409d85c50dbe19b41a885390425062e17f8d9081bb09d4336409d808a0a2c971808b008a0a2c14080dd06f2041429c84dd06821b7c69781410272327c0f2818b21ce238437084dd09c204e436f81dd013a07e638b859d088e155204ec56f193e05043c2809d08b610ec28d84f70472337c2d441dd89c212dc42181dd08b61234558882f09aa2c720eec0c70886009c0cbc1d71db1062e0228139068219b408181f881bb011414580dd25c5060e1c58ae082ab0934a1382bf1b210376045804506f20414147828b05020d040c1815502824edc64f81e50bce1b7c19d8197004e08645af866d03ba137c67d8d2f0bfe16244cd81fb09fa062c29b826d2326210c226820301ba12dc3d087a90a7e1f7c3f4821d216e1f2c861421d9226126c34c8e5d082a42fa0fdc3010a32296c52f865b14c5065e0fd821c82ab05049db8c9f03ca0034336851b07e205520c1c95506821b7c1298183032e123425291e3045a439c9078ed91b62073402482e505a608ca172d427049a364415f8b6114f22cc41f38b52845b296c52f8a4f14c608b432042d38a4a0e2c616428994f20e2c590422d949e0fac5164197842617dc2ff81971c5608b432386550092169476c835308b5094e8f1800c832f084c8898458820b01141bc861b011601141bc810505121b7c19792e3008643fc05a90a1029e043405a81971b62499429d8dfb25a2112c18d41f9993e146c71d41dd808a327c6ce92e3065e4edc04586df02aa09d40ee4105808a0de404586df051e0a2c14090e70dbe04140a792e312aa0cbc8f1814f023a01a429e800d1db236c402483830b2a0b92082c6df029e179c36f833b193e0cbc9719265276e478c0a0853b020a077426f845708a207e469785ff0315077627192d10d9a12dc06387b11075062e29b826d09fa086c10187a10f2e062c01b9204831707746cd41838976143a0aac1411c49032620080c58a324212022c7c7008a0cbc88b8251127203149078c9f1c9e0f14045837111b6047412e8253286a1b7c54591250c6e19ac0c1818b036202dc06482dd069a186c91184090b0e16a42d3896f08a2111c28382d305de0552169c0bf1466292c5268a5114920f4c6c44155970e02fc48d912312421ae41d1830508ee133425893870c161fc43f587f5104e20043bd85c30a9605543ae87df08620f4c1ee422592b23cc20e5cfdb1fca10446f6404586e203140458613065e50d488b893904a64a9490788db044a003431b80b7046a14e402280190396293a112c0c5193e393c081808b06e2184c0629435222e0cbc12992a51272236c64f8e4f0b3216d411d8657241e14e411281cb069a1d94169422594be293c51689e7044a28722dac6e7018a0cbc49c920f222e08ec9528c9f1c9e50d4309808b051a08d429c87850b16040c32b805f2262072c517888914a116660c884c50882156a2c5c0c912f11616827938725510dc61b880c48b0316c42f788c10ba90e8e1d18c871aed028612e80a089730a3410943a3992a23c464843018602104c20f8e4c8603396420b90ba844b0bfc11242f187162ba207fca5f14aa2d9c52740c5818a0d340458784818b03fc045832f222e24e4128825b018a0bc41808145021a42840ef81d10b4d0c0638986cd1272327c10e42f1865e24e488b825b01fe03142988145021a094c1c291250dbe1c3c11686310e2d03161978939222e096c12e808b018a0c040a284bb0a1e043485080c7080608d417843019272327c88b8251018a096c64e821d9522146a062c0c50a7105fe91c8354818b0cbc49c84e101fe445c64f82510a361b7c062859d06aa48e42ff9260818b24e42708139065e094c04586df02fe0d5438b80c5096e111c18d40c58dbe03148f1863682ff24e464f911704a2146c19786df24c217fc38140ff993e22040bf80ff065e36da07fc08b02fe084418089390c6e483c05b821d0726072c07f43938c3214ea180c17f01160cbc88b89390c6e094412d81390a3602dc06280c9193a027425b84ab1522138421d845a82ff0c0430c817f0a6a445c12d832f06920514088810d1426085c045821100d215f485080b5008a28fa180c08b222e))))) (q (q (q (ReplayFast.packedGroup 6 0x7be67e86571051079636e92c48283192415388d9151236a400b413fa39221640a093bb027d04d63828134839701f40408558838f0a5c4814165871a2c320aecaf107222a0a0a0c523027d04e609c8a84827f384c540413b82760e3c721413b93a60e444df413987220e3c57941359b960caa08cc38f15fd0376633924e81570afc76240a9800e2602051c523049502865e68230813b10e4065405b8d0a1a0c06540458c864dba003c05b065e0d9c02d861300b6011437e832f193e1b7c447809d08d204ec1d680a1000e245c1d5825103ca1ada050c6df00b6011437e832f111e327c04e84690dae04d409f80a90992391446880a3014201aa051c32f00b61b7c06e8165222d028636f832f00b61bf47228027075a327c1d580a302ca0282051c32f00b60eac64f83ad222e0374050ced9036207a422d409d80b61844022888f013a016c37e80a3015607f405083ad065e095408c8867009236c42bc8e788143016c30686fd0146028208cc655246e0b6c230843710b902ae741805a81470cbc64f805b023204e473640a180b61bf4231409d865e223c04e847900b61b7c02286fd0976442436b85c527ae041204ec0ab0dbe016c64f832f008a223c0a081391bfe09440f2809c80b709741bc832f222e24e402d80a1026a0922050c0a104ba016c1bc8217222d028602d825d06f209b449c405b84ba0de449c911704b6094419783bb193e455404586df008a0eac30c90fd0dee0eb42448287051a141c0ae8a8b224a4a6c08688e91352391402d814f048e13141db85550b5e18141978939048e15542af91170476084405080a314362ab45f28c4302b250ca051c0a30baa207c40991751882098432c8c3e8147084427f8c4b189219640e540a184220cbc49c82470aaa157c88b823b0146175440f8819102620fc050838b139a2a740e3815904490286108907f03de0d2c05041ef864e19640f740a181420e242468b45031e2d0a051c21109fe08940518c0b02b22932051c0a307160aec17f8a7081472b3465e8a3d01462d0202dc1e9043a016c22d426d84ba1bec196837902720fb413d836c84c330fc378823884bb1b7c92492b90c35094e326867110c6380412c42498df609ec1f642398802160210bc6fb065a085c5084233890a1caa116d3cb282107f6055809d81160272055c0ab01160b0c0068045167a08b4055808b0586003432480450dbe19c418a81fc845b4bbc63e80ab815629a4055808b0dbe0034322871681530f5405442199c0211620eec2e90c79008601083f90ee1065e0cb8cbe831700a422085fc8313128c29940ab8a2e0624196818b011608640ee870104ee02ac2e28ba483bb062c10c9117047606244dc808b03b908660c4832d0316086413b835f1c5d08660c4832d031608641a38251047632c408e808b193e2cdc1d48233003219ac11688590fda1612119c59904921c1c42c87ed0b0a20642ea89110d761fb42698e72845b458c8b68cda843b4e3c263421983120cb40c5821904ee085c71742198116062c88b823b03bb07743728aa883f7122c17b41dd84321c1a0cbc6d10e81062604581888317022c1b58189951600320c1c5710c6a2e6206ecc9f027604d45bb8345065e1b7c37e867d01ba49841408d8282cb172c37e867d24c209ec6c1415393b64e1c4ec4007925e064400386d6820f28c42b58106808b1f1c02241059db2065c1ce40bf9bd23f842088fd6814321946b7841b143d0276144838903b90116082804506f2022c050800d013a317467b8c1d19e61c6c6768b910b7221bc415933b20e608e204ec09d017e3fec10e808b0142003412e804506f204140b28cf119ea325c14c838916d208e414b8ff71c1e054a0b2c04506f202fc082809d04ba0bb464f92e3026a34a419786df233a05940c1818b07790596045804506f2027412e80a1193e087405f82ed25c604d46948105233a003438d822d04ba0bb464f92e3026a34a4197808b001a1bac38e88730e7621bc415825d06f20a0484f8b6107e63fdc70483bc817f087404580a1001a01141bc82f1043a027412e92e3065e022c050804506f2041405f805107ea05920c1c2a5047105960068db1070a0a5c0b28e1d10de20ac7fb818282cb00341c58adc817f027412e84ed013a0974971804509762554050808b001a0de4082871b017e0cbc0fd828f052608cc0c482610da201246d890a1018e077c0e88539046a09f4866855d1fda39747c3816d02c908ce006871b1db236c4024822d0dd61a1c2468ae4845b003499f421d81160114050800d06f23164630810518aa022c1bc8be70dde228c438881b059d0416306809c8143022c0228379020a08cc99e8233013a0974971811d011616fc197821d0142183460a870910b21fb4129826d14c209cc1168ffb196e473464a427387162b9a136c08b013a028412e92e30b7e0cbc10e82330c1a305438488590fda094c42b90e1020a0e240288b0d17220e2c32b8a770bd204d426b425380a231b450d852f04da04741f1813909b230aa119c09d01420974971808b0b7e0cbc10e81050c1a01141bc8253266208cc1c4808b008a0de404e860d0142041412e92e30b7e0cbc10e8253023a0f8c5ad8e1d10de1fb4276815109b22cc2119c08b008a0de404e860d0142097408292e30b7e0cbc10e8253164209cc1f9823284e7) (ReplayFast.packedGroup 6 0x101c05c8e108547100452b429b8d562dfa14cc6fb0e250a2691c93470e5509f61ca898084eb0c4472042738b4204ea0f8c6cd03e109a6170876084c304cc12b865f0865097e87f80631be5094e24385a8849f15a43768e9d13463af2125c5690b261e2c6d342479c02201211ec2f31d09061e32081870c4908e604980f683bb0cd418a864f11ee4b64153808f074e08c40ee4233866a0ea496c83a5046205041898b168463172c0c68b77049e0254199421d871e273a102c647017210e424e80a483ff090411c41fb945e164452b41f18da21b541e341a3897e08c20cfc4af0a1629fa09ac495048d040609a810082ab147437584010ad22daa0a9d1130e16117a09fc2b918a904d684582ce805319347008029062e3a8a014c64d1c02032c3b980a4803f007c01441038c8e4b4c21f8102824b349404f411f8d5e1172010c00f0041011633880450e56077c700411b8e8215bc0654119810a00343239265010a001c382800d06fa145c323888d0e2d025e04d8983012e06e2081c1fb0c75030632390ef174102160038084815f026c32388c502061a7a042c0850dba25bc01f409d84d208ca04bc10d0d2902161cd85d1007e02bc042809d012e195404d8311118a4ec411d811910b220649c8809f061e04747ac82ab018206ea08cd1c90e1a1c24374813e812f025c081c20503fe195404d8311118a4ec415180cb08722344030884b0206257204ec03f010a026c32a81f0810b0214057806b007d021638280af010a191c01f85d1023244dc04b81ff040a02746d4861a8233191c89b80af026a0e6401f80af04961c141da81990e1a216442b87ed0f8a0464048913d063a06f434f818d1356047434a8a5d0a7a047c0a9819f0236509c1268d910dd20ca44348356823f0e34113815507d627b208cc0af0e1a21643f6803f012e092c04e8da9023e04646e08b3f15fe2ccc83489e8823300fc04b80af013a36a408f8657010a1c3442b824b043a068c2b48118813b191c982863b0556027208fc0af010a0e3441c803f0496094c1c6870d10be1cec42c88030fda20646e08bad179627f42b28bd51246247ca1e89111022151c09283e9057a08f408f85670ac61a8c37984990cc2462a129c0970c8e349c3e4843904c1092e21f8361171639945d9421d95ee151457d4085815e00fc3239137197e4a840cc8705063e04d4339853d1ace35741458281052635146a78d11010a34840488d26842308446ba40af873600fc057809b0caa08240f8c69f118902be01f80af0a0e148c0f8838d14822cca0f8c50714822e7a057c03f003207c401f82090c8e43bc10e870d10b21fb4401838d0496157c05786a51666151c59f424ba71a123c9ea849d1a4d087601f864721de07c410488390e0e216442f87ed10061cec10e855f0d4a02bc5cf85471759087601f864721de44dc0f88209091e4f54969848d093a09cc34d8657260a18ec2808449037107c601f82091d36128c326938d1d4632a404885cc83df0424693413d932e06442cc9285027a345c0f8413f8a52301201fc007007e003409f8981167a016c303889680b7191c15383330132024c12a807b1a2e2a2473d805b087218fa09fc03f001a04fc0f74217854e02cc199825500f6026468b858b043907be45088b50f92260432b865f126e225a09fc03f001a04fc0f782a724a60eb41d5843904a507be01f800d027e0a9c49685cf0d920eca09fc03f1301046e57780a315e1041e25f811b226900fe003803f0dba439c083412b871e2a5201fc39b025604fc01f8da482570e6c09f812b007e0e3c33d8a9e827f00fc09f839b173d04fe09586e70c3d04ae083865524ca041c09f812b007e0e3c1cd8ae2827f041c04f812b8caa4e5c38b86c504e904665a18b0717fa2cd2083c03f0736046201fc007042e1afc09f82172392217c32a8bd3007e216440c93910476092c083838f1735041e09f86e30c3d00fe10b865524ca1b8c8e48857027e16cc10b885f0caa2f4c42c8819272208ec1258a9d151a0ca43de823f118636cc01f882b252a0ac4430881310061fb40f78ad31576147c1f4812b020e12cc398857b04bd092e32a9251063212f441480930cae33f424f8d2683df1b8c09f82172392217c32a8bd303de187c55d41ef8caa0c6425181ee827f001c09f809f071e09f2095c6e30a3e12c483288111a5a14b412587bd01fa04ac1e487810b6e1cc213ed1c910b204fc10b809f10321afc55c83eb0a46174c35d91cf1ca5085e00383b5042e09f414c91c910b220649c885b310be1cec415828912810a6609f897284fb0e441da813f042e001c8e4885f0e762164415881904fa29d453b85b327220a2632d8f971b5e2d2213ed1c910b22064371838d013e2a342d993910cb6189a10bc007042d04fe003813e84ef195c49b42178ba250e410b4249887e04bc3688248827f191c932939723c61b1409f8275854e24049458d2684e72ea40518b9a84db0a9c49b86810765028e1f580a2809f013c90f814284c3195c31d425d881a1e3212dc38f13a1090e2d88f70803f007c12142558b960f82128cdf51b3109265de80af815e2e9a123c6ed053508c61d492c0843b039c162415d82ba0e341c78a6c823304641c68f428233046453d4217827e2512108c4111ad907f632483330ffe01ec04a8d2712021b4c5bb818d25b1)) (q (ReplayFast.packedGroup 6 0xe400881990b120014019810b23ba409c4228e030836408c2d18faf038a48ea036c3e31a8e141c0438f47083a380c0368e6b03e2138a043c039033200442c48005010e06b40bb40879f2200e40cc880d010d05de7d7878f0afd056e34b86b10d52406481482e3234d01b6085804300d900460ad80110cde40920b5c451006d056e008853482931d2406b800523123fba008c149204a004481180330832107c80e8e0309be097a0a4c0112046138480e81158066106c4228e02811300142be826f204d00460088089203e0bf46a384e30d9a1b546c540e3882e380a044c01105fa4094207901c802313843b280331a8e4ebc23d922e800b02247d780111c06038c0448faf0066001481185a3022a083c6a39249117104560448faf000a408c6a381148023001481180891f5e00cc6a38011019b033408ac5a3029d03362d1820f072622e2008d025000a408c0448faf00661d9487f8ef9002205ac06640f9a1fe00440af40f3828e050c08884e2806f351c38b4005800a01047018037000a03be6a391f681db4074023c03300c500160028f4701123ebc07980ed203a011c0028f4701123ebc0198d4700c6380c0b48ef905de0efc00381cd060e1c5c011810f06ca03bc1c240f580c6380a079d0250b8e05ac70191a11df103be1638fa6800b03bc002848d086903be0448faf039e058c317889f072a4432002c0891f5e227c77c8ea10c5e3e440d081cf02be03e4076901d245a444c81380052041038e81285c702ee227c77c404781da407424680891f5e00cc6a380631c0610d414a841f079e014c81284db09c23be40b48f47008e038a076cea101aa00cc206841b203e380c14690ff05223fbc00a9019057e1d340ad875720521cdc1718db481c7446420340cd8cee3d1a044c0330112380c0668f4702ce211477c40cd8112380c0198a352189022603381e10cd2076c04440b5800e051a044c06703c20caa036c0070291011e08a8676806f106c80e403380da408c05c8033204a1064209901d244a407a019c033001200cc05c9029006e489480e4037806e409c036902308d6033420d8e0301da038c07590191d423ebc34c80ef0b1e1fba01bc06d204611ac01980cd017202d49169113203a4084201841b00f2009400a8e03220203b4071815f1f5e40647508f4701de0b8c02c81c3235100ce0369023019a10d480f80ed01c603ac02e8467081a40647508faf203a01cc0778751006640a4171832f0eb900ce076901900ba01b4811846701c63a84077874f0eb21fa43e980cd008e409c019902107961f2c218853f0c3a0f043dd85890d2e440a019c0ed203203ac7d780e31d42351c1e88037202a00cc044404781da40640718ea100da408c0758faf01de1d643f48467019a163c0e2849b0d2e011a01bc63906fe153c69793e2806700dc3d5807300da408c05c82df053a2134019861d1f22409c2a9844281df1d34044c28d1fdd011e036902308ce01740779021008e038c750807301da4064066828d1fde00dc15f80f30e9e0222079c06d019a351c3ad82df202a18e41e6844b06fe17e42fa860d04a24882077c04701c63a84076901900da408c233805d019a02e405b8d4707960a347f780370e9a0afc3a788510fa60b7c21890150c3a1634347837f0e4a183469783d5060101b607480ef1d42380c19f924f00da40a407780f31f5e03a475080f5203203343a2875105823be4701802d00124ebc028874d01123fbc15882b70bc608a480a42c18e8a1d44160868a867f03bc70180f31f5e02d4195406d81de01b49d780f520320b8c0778e0300ae03a4750802d01e63ebc1a09113204211c44268f91067e493a1a0c0ef01e602e405a923f0cd10cae334817306550cfe3a2875101ea40640778e0301d23a8401680cd01120adc199c383202901b60778e0324b2407c036841720490cbe0e081c3065b3e44193c62f1e8d01b692c901f08ea03d480c82e301de380c02b80e91d4200b403980f31f5e033405a83270ede1d1c3ba806d0cd20cae9188ef8864f03cc7d781c50382070c8138f911e8e16744d583a91bf5061e2d9809b190212340c3431b9c021172118c191129504fe060806a802f0c9c19d813f0462195c195801715aa32240038bc90c2a295466c852507d6176411d8c990f4a1b0467442318656005c1cc8397134e380467e419585420b5a00bc32b002e31f466c401787360e5c19589a7032a192415380170da60e14118800706362f220cac39b19e20e5460986ef000e2f241958ce90e4622a414b831127620c6a070c8a310e61cec4548f7701c213520c5c19503150cae5ad838d064f001c5e4431b871e2b7218bc387000e027a189c3c9080a3b04043430f88fa3762183c4e10d290c161a781590e22058418282932416483c7248fe102e63c7a0b0c2ab0952101c5b1802502c20da2182c7111ef90c0626d83f88027004c59742ff995201ec2e641858efa061217bc53f0af9000e29e8002847b08f471342f3870606e2178c3a900190bb629b8b8f083e104c6fc42e5837a06e40868a5c85a7021400642c59c6238dc2a18dd2845308a40038262858714242b484af067d08ae5e6822a857b222c21e41758922333c15e842d02ea36f215ecccf0ffa368a129c4811b16094a15dce1b20a2104482642b98a061f02156ceeb1bce05a479a42ab8812) (q (ReplayFast.packedGroup 6 0x3994326845d023e065470040ad8c9a0b5c16d8805054a25da044c249000e030a043c65b0caa061a03ec65b01c101be907894709d101960038b7880c70bcc16b405983f62942028c04105c90126252916e808f012408681b10285010e95c89f2807b184c4fa403b875e19341d882188073472442b90e10dc6027c45187c913f2198c30889f4806f009c00a8262806b2a7432f8a98806750e44ae402f806600d461186190c26185c638839b005d00ce63c8039006631c40428036806700cc63e8b2680730e5401bcc23006b001c0f5402f98f631dc019802f164d00ce00383fc805f31cc32f83b50dd60c444be823b01c202cc63a40119986002e17d8b3a800b00e48118035006e100c1ec8409001640740028e03005e3ebc0088033083a40942d184ab09d2014201cc00b203a00140a44037801640740028e03006a11ec20d9022801705ac01a83cf000a351c25480390806010c2ff85f707ee136c05e8d170dad0016002802f1f5e00dc90c804108b500160178faf0066351c066803524b200d423d802f1f5e00147a381cf247d0016812901d1a8e0a347f78005241a3a82002c0111df203ec02c803720420f2401e802f1f5e01e4002803b0015001601b90210792004477c84cf007a011c1f780fb005e3ebc002823f026200ec3b64047805e3ebc3eb803b8e6e13bc813815b21f500d60178faf006a073c01d80630cee033c08b8163008e168c21a4047805e3ebc01980470429018e812802f1f5e00d40e780111a8e058c0f882991d19011e1cf8377011100ee0178faf01aa00d680f802f1f5e00cc7a3803509f613c48139025240e0664020802f1f5e00cc6a380e31d4100d67a380372042407c236802f1f5e13ec2789027204a074c2cf8435080243ec03790af0d2e14fc38c80a700c61f2c81480ad0fc500be01780351d4200ec077901c807700bc01a8ea12046106c032402f808e07140088ef9000a00bc0768ea10ac200ea017c037204200bc80e80111df2011c23780f507921774760842e80cb010470140638d621aa4043402f805e3d1c02384fb00c500be01b9021008e11bc0e2807900223be400290f51c0600bc06b80651f2207543ba807d00660b74065847f20520b9c19940659c06004477c80372042066c023c0372042011c236901f08e20024814404780ca4094023901d01be107470140df80223be40329025008e40742679027000a00cc06f9029044632a4750807d12ca03f47c840df80223be4023901d007a409c0ef803301be11f4669901503c20b9c07c8ca500fa01ec7c881b5168e3a8443c884c81f300dc81090150c42407480c828d1fde0a743d987e50061011e0088ef901be114c75081a5008d037e03290252046045401a80f880cb409c03280df006a03e421a40dfa04e00cc6a3847d0b3a48ba01ac0111df2069401a406d9bbe15f2032c487080600cc008806509e600e2032c4870b3a12ac20192390e7e01463078532806f00dc75080651f5e004477c81a5006a0144036406580ca3a84224902301be40740a4806501f30104750406580da004477c80331a8e01947c881a101c7033401a406580da033c7a38065204e444c27d901e81bf004477c844d1d42444c2228035034a3ebc90c8434819f044c33b406d80da3a8401bc44f006d01b6889806d203a1114067406d80da407a06ac033039e03e2067c0111df206a401a4063a4b2407a023c16b006b408c06a80111df200d40028047246a380a023c0472046004477c8035000a407420d85411c061d4c3b58063051a04b419e8fee80c7004477c80fb01fa0cb2028c44900c63a843a987550ed61e4c0678f9107ae0142067c0d100223be40d280cf000a0b34353405180a207642a9829e80a3407c0289026819f00142c4859d03ee0714813406380223be422485dd1d41014627d8326807300cc01c80630072010c25486130a71010e81180cf1c0500e601c901d2046106c70185390c260aaa01cd01d20461064812401180860044028811109c600e405a404381be407c028901d0022409401c8419083a408c7018043000e052c27184c121e5037e028901d002201b6207902480a300448128051203e038c0368051203e0044209902480a30144019810b01be49648114115883e380a085d0ff1c05037e00880cf883e4092008c0df0216004480e805109c2446c3288152802300cc00888451c06042c750802d019e001408a90230b4616747d79027028a408423783c902ee3e440ce81850fc106768108039085e14fc0eb839c830b1d1c9274177833a0c4a0a4c41b1c05051688980de821700cc01c8d4721ce367a06fc033108a10d406f901d0072114c75084e100a200442ce90270b463ebc0028db1028a11147c88b6f204206742a189c481bf00cc42293ad1c0500e606f901d007204548114039807203d675080ed9a8e483206fc0391d42114c06f80470869037e01980f500723a840d98faf03623e440e080110b1200140cc902301be07dc3c9841f204a138402981488073004401c901d01da042c0bb803902d640720bbc5a9245a10d2085c0ed033206b47c8810b113e3d1a085c1851c06033c3a7931281db00e40764087a0520b8c80c406da1ea408a01cc039019e034470191a11f5d00e6008803300da40940438f47108a00e40cc8589000a380c20d90230b4605da043c06d204a) (ReplayFast.packedGroup 6 0x45944a880cd17ea024c01740cd92a2186407080d7019e459409380cd1401038606f80d70c2645945f881271409037e38986cd023a139206bc713023a1b3427291650e261b3c08e834916da459430987130d9e0d245ba859101ab185c5b940cfa1fa1c4c367811d069245945be86cd09ca39445fc40cd824e45940498a0881872dcc0948a968047008c09b810f020902f60bc816f1b8d02de7eb8de302e23cc205acf311bc605a477340a99612021458740938a22024a04ed2691275025697a809480b7016c70e4095812a276404e881f0fe6232a04ec3eb287a184c4f04095a55a279429886130d7a27844ea8329012a205ca1e83e309c61b341c3915113ad025637885b11016090c4f4800b11aa276a049c4950495021e10d82028077011401d406f80de00ee01d8bb7010e02140498bae810f0e5401d406f810e027c1ed806e810f00ec1ca803b00de021c5d78095176e183416881c7176102560438617175d00ee01d83a9012a2ebc043c04502322eda022d2f500dd00ee04e8bb9170601145da803b176201bc48681f318fa2ebc043809f0b8a09b41538937042e04bc36a86c90d9e0ce419b82550d0225dc2f581ba813b2ee45c18045176a01bc04e809f03e631f40438bae813b01145c1806f121a08cc0f9404580de00ec5d882eb013e4ab45db8045005e40e475d864b175d025601d860d176100ee2f3803b177202745db81af10ae438404a8b711722195c037800d109204645d7409580de02a45da864f013a00ec5db8bb9170602d404f87c90cae01bc4868335054e212446c92d9175e1b4436286cb1d0e08ec16c81f3031a02545c440b58cc61f22054c5e7013a00ec5db81af10ae438470e8bb8813b00ec5dc8619176a387401d8bb90c322ed430b8baf00b716c432f886f10e221cc40c881b134100ee01d805b255a2ed201dcbb70dca1c2442c881900b62ed4037864f121a225463e809b175e0c5416d85b1023208ec01d404595aa01ba01dc3af0dfe175c9c883e3013e011401d83b108720c2202dcb8300de024c5d7805b013e02749e286bf005d027602d809f00de205c40c8821107e4ecc0c78427091a01844cf405b80de016c11d8911103a217c74492f5176d024e63e806f9dde0e5404e8bb706f6185c04e8bb7175e01bc387803901522ec45b8853508020564049828924363d8a049c0a9176210045d780b5176a024c4868bb9011a19742468107113101be01c80a917622dc405a8bb5013a2edc87e8bb912c2100405b851902b20f8c0b0806f1ef902de2c8802e816b027430c8bb6815302743098bb6813b4ae45d780891ddd024e0358138808f3c2c3888f228023100428c8304801715c40058aeb07360bc40088007008e0e6c56b40478022002c7338551008e12fc29c4047801621b4344938f1416075c0f440118c26002e0c1801110662be42b88e9b093a002c36686c303f1002e005868f167500469c785710152011c10381ad14161564366800b013a0042023c0a9000e15c45b785150ae2011c36580a9016a001c5b78147060e21d404988c70c35011e05480070ae22dbc1cd8b4b00162cec6cb8147060e21d4023868e816b2dec05a40a9875202a405b86d922821da205bc0a9016e02f405440b7800e1e7c2b880b7167502f60e8800707361e7c006938f0ae219e41be88750ff602e66919140816f1b346ee40b38ff600fc55a40a9816602f405b80b9040e03940618b3b250e19541cd80a881870e6c003868f11ee260205ec1d107364e3c2b880bd00be12142dd820c817b07441d580bc81670e6c9c780f124c6074434682ef016602f659d86cd023502ce2b8848521d21552056c38d13cd010e02189e6814b02944e74043871a010a052c007071e00e204cc3870087001c01cc0390085024e25f855725d61f74453408d8cbe090c845869a807b478c04f4039807200f44fd4039823202343828038811b1c141d489fd011a024a023c8a5097e4bac0238a12807b00f436c809921ce274a04cc099136614ac04f40998c3227e201cc9fb05a600e41d489fc807300e44fd409393f6087c04489ea811b27ec3e491c90cae215c49b88d921c227d436292491c3a27e2044c395010902062008432806747948f386b28053008c390401f8c2a00cc00f864d087e065c301835b0c7e062c0c9867505d23804046401f8c9a007c0198099010218440449439063e3994010839b072e00a2044c0330102024c006808881270ea4308864d003e026404984a3093e129c2b98de08127193422e8093014902660c88d2a8127039c3164089803e186445f40818066193496d80c30aa634aa019c033087e193404088bd086e01fc00f87170d923b640ef82a91c020224394825881131934019843f003e020438b88bd086e1b2476c82a900fe077c700864d10a60962040c5530e2e1b7c06140338c9a1c5c36383830ab5007e326801f0066399432593d704d60c5404082db05aa024c15084211c021aca040c0330c9a1c5c36388dd0c964f5c13582491cca007c956808105420b2418d4081862a09ac32682d7012632a4359849f1bc2349c0068ad68067007c3268553086e00cc38b86c9062a077c1c28cd30126129c0564033803e10ec21b85530102193419c81df070a334c18482a101260b6c123864b0065007e0e5808910aa072c2aa86c7098a02cc04c801e8167)))) (q (q (ReplayFast.packedGroup 6 0xe3c031408d84ee06aa025c08d013e012c046838712b502ce1c38389119d024e1c48952811f49d44b14063800e2412025c04b0116024a025c0b3009623241c792db1239012e03880b9009626c496286c51202192415381ee809702e4025820900f201dc1cd8399072a0e5c4dd893d0dde22bc4db892d0c9e0c6436480630942023c2d482ff0d65012e06288ab0186012c062897b000e24741fd80c924ca25aa064c1270a424b1a062c00707f6005493285348187012c4c6896d073626441ca8931002a141c03a856d0e662272025c08d009502ce00383fa8097012c4d88007016623241cd89bb00ea01e40358191072a0e5c100893d0dde030c4db892d1cbe34e40ef84830b05030e4dd807900ee22ba025c007123a02cc46480710b3206441c688ff054e07f496c87870096345a05cc007123a0e3447f40b3871e027e003891c81270fec911408d8db2001c1fd8716810325244af800b1299015608c83950102015415880071dc501560448055000e02040468093071a22643524093897e4b02046c007010202241588ee301120e441c6803b05620e240fa905c81030ea408c4055800e0ac44c0401d800e00ba001c61900aa18541ca801d2872000a00ec619003a053a02ac61909460e5439e831f0c9a192c93286b3028e02cc05c4003828e02cc001401d8dba0152007c00f00390156034805480fb14c473581611ef901be32691c280cf08b41564045a43208ba01ac9af078500be1c6803a802b0dec30c8007002a459401780d500fa005487e9165005e2df4022806700de100404680350cb9019e00a90fd22ca2df40498044805f005401c8045005e184c8b2806680fb001c00a8045005e184c8b28b790072019e0ac84010a3205847be920f1e3d005603387130d9a138c00a86190c2e019c19d802f00fa19bc4a881471e0e1464165407d867600bc6ed80150c32019c19d802f0e261b3430990fd0442020403e8f0c810337ec91c90f90972084c14882830082211478285ab00023bdc17080d280fb4afc0a340678c32019c00a80450c26185c2548401018a2932033c01522ca019c30c92f502c9019e1f18329008a16c400a87130dc21b3487e838f186e50f440b90e10f8a0d64033861915ce12d44a892c080cf1c4c37084f50e3d0056022801507c6019c4b0801500fa185c30984a90abe019c02287130d9a15a42b68401018a28f45198b250b4901f602280670cbe005434b86130952100484487bf210d019e00a80450c2643f4254806700fa0324523407d8c260054254804508021444842406780fa184c00a84a900ce00bc87e91651e1a483c8428237054501f687e89510a32096a033c61721fa459400a83e3008a303c2d885d3103e1f6c0338c050a221d8a033c04521fa459460785b1002a0f8c2e9881710161c4c37084010be609943bf8657059e306c40f87db00ce01f42468081219d019e02290fd22ca1004033842301031464506407da1fa4594607807d0476090414a8311162101f610589510c2612a438986cb0d9e0bb414388d9078608140e88397199901661ef85bd083a105c815401580b20cec01787130d9a184c2e0840716c6009400a93e71b0d016638986cd005e0a44040809f00fa016204fc02f00120f0c8d08f071e1a103c784408197a2139a03ec0450cbe185c148802f21fa0e3c1e1807d234225443378f0c80fb2afc2c88ad880b32f4478840458c2e0164022861321fa18641c6807d19b633245ae8cef0a22152424a81e10b36203c9de86bf191501f687e86130e261b2c370804500b218641c686cf00fa02045ac85690a221e242a44081a1fa184c38986cf0d961b8402280590c320e3403e8511026901f61da898519762d0c663838f159e01f43c183970282331202cc0450e26184c4a8838f071a0d745394045800e184c022871312a20d747484045800e011487e8613179615a438986e113664ab404f82b5178d00be38986cf0c2643f408e8349005e037c02c8bcb172e18640408951008a00e416189b30249020601787130d9e04741a4861301be01645cb86171776067c0be809f13263a4202cc0df005e1c4c367811d0692184c36c843312a226cc8738e22805f016408e86190c2e00bc38986cf06921b3430990fd080202043da8d1909ce01142be88990952144485e408188022e7c5cd8b9501261974046803b006b157c24685a4805f185c30c8059006a047438986cb0d9a184c87e83290102139401780c3192a320c08085b1192220dc0818c6e8187024c1278c8d18fe040c2d8883718d5020608e87130d9a13944a886170c321b3c1a486e10c2643f41ae8261156a07fc53240598996030c09380810c2643f430b80588187020438986cf023a0d2487e86170b222f0a040c0810186254438986cf023a0d2430c8617019a2a3454383eb12c1020625780c312a2132c01a87130d9e04741a486e10c2643f41948129024e186430b89c704c202042d88822819b048c01c40c38186033409384cb0c32185c52182cb02a9033601a87130d9e04741a49165008a14242b4803902b236b484940c38e261b3c08e83490cbe030c02282c30071030e09386170b22024c51e4035819e18648b280cd01ae038c0948613006a038438986cf023a0d24072861701850396370835d03fe299a071c0cd01be035c8b2812a819b038406f8619019e) (q (ReplayFast.packedGroup 6 0x1c541e78be912ba324c68f8d430bce0f9201bc415083e106c36c86dd006e14e46b640378db21b740508715006d012e016809b1ab6341404d841b1aae1c5420a8d59006f2fa40a94031806e180401680c305020262016c02d01361b6c36c8c630c36179c0258d051a2233fc02b8d09081e342c23d85fb0c0234546808c1900a60f943d08cf90fbe01ec07484491a1a00c468182f519be0c3c2d3405799fe344404d8d050db21b7438a845305b602cc67c404b8db61b640168c630c36179c057847b015a1b6c36c802d18c6186c2f380af08f6489463186db0db200b430d85e7015e17ec300804b083a029c6a48c19231e1d0c28c8b8c809711ec02b809b1aba36046a780d905c6021c1f287a10f4634843ef80e908922fa46bd8d6d006211c46a9804b037e334a057c09b015e02e406040c58b3a14f2061c2811a0d03066ae8d75082235b42298d211ace0f941408d4e8173026c36c86dd0e2a107420b8d691ab2114c16d8d1d01670afc0a840af99fe350420b8d44815b351420e92251a7d029e04d8d05083a355a029c09b0956219c07480531aba353c1f28d2080a71b7467587a6806f1b6c36c861a805b0a2c13d80b31abe341c02b809b1aaa036436d86dd0dbe00141708053015e25746b08445015a105c01b8d63005a359c158846d014e03744288d3b03c6079c3c840b39a0e1b6436e841d111902be36d86c50d861b6449a40ad9abe114c68d40a58db22242050c5391ae9027e29c8d1081371b6436e82350a720a3c6b340999aca10546b04097814209e2049c0851289023e7258f7f02da3f8a046c307034d02061bd800280fb09f406083208097012c3af40798b42005a03bc57519a501d6388835480c31c6403092f500e70ed4003925e80c34bd4003806124e101c6298801480c30e6c00f4043870e09c200fc007175a010c00f8c3b00c232e40038bad071a2cfc13a8089195501860038a3b175a01c463784af003e30ec3098caf13e21bc420080610ff214140ac8395180501c603980711942001c1bd8613000632bc65b8101136632ca038c53100e101ce00f8c3a80e3184c35e8caf080228ec0308c0302b201f2030c5191475010e1c78aca803f0e1c0038bac802f005c36e80070072439c0564017800e00e410e804318fa005c5168071148a01cc52d8a4f003e297c030862123790186003809b002e109c91b809703c2007c52f8a4f00c2123404c8a1d00e229140398a5b000e01d451c80770736298a03bc40b0fb2165a03ac09b246e4b7c28988dc803f026450e8319003e0a5c9d8401f949e007c40b8821013228740398a5b000e4b8432b8cfd0632193c9d8809b0646127c66f87ce803f026450e8319002e109c0398a5b01360a140ab9236802f010c04c8a1d002e297c03a829700e228b4522807314b631f45279279106220241cd8a631a5a007c51c401780e6296c03a8297008628b404c8a1d000e00e400b882d102a0e3c4e7809b10fe4f14527401780e6296c93c8ff7002e293a03ac099143a010c003803906220e3c9d889ce80e3001c01c8099143a01c40528c57015901c604c8a1d0086001c01c821d041201c44c1407380e6293c0038039030202b2039c07314c602641cd8a1c80e7001c01c80730c9202b2039c7190ba201cc04c8a1d000e00e4456838d071e279c4e782a703fa042411d867f01fd01ce04c8a1d000e00e44569439071a0e3c4f389cf18fa02ba00bc60d002d01c635f814701361a7a031c457037206f408683068097012c031885907fd018e003808100c607940464063811e018c401808d00ea01e4039807724ea01c4003809f071e0a9c45d809b27620a3c7524071811a01c412440638126018c1c480c300f201d4401927511ca02341c780c11161024e46f838d0171023e031838701710236046804b0126023c94a4093862e018a046c063076a02344ca809318fa23ca046c04b011a023e416885b07fd023604780b303560314046860d1339031606292b913310316025808f016606ac06286b50e122164401860d00ea01e44ce801f0a9a25c2062c07900ee18aa059c07900ee16e4315408f8096018c1da82f0810302cc031c04b00c61c24373804a80c7018c04080c50192007c42c8803009601d403c9439072a021404789708193012c0448998818b001c30a891918fa10a204fc07500f2027a040c06301020e6c42c80c50192012c042885721c203344998995133a1ba4153871d1c3a195c5ee81aa819b31f406240c980960214415807900ee4b3c1cd8c7d13390316025808510b220ac03c8077018a4b3c95c839b1339031606288f3000e396a062c04b010a03145e288ea818b0e34003804b010a4ae4487409f921249d44854081872a018e031808109f10236025807900ee125a040c08112ae012c03c8077018a216442b882b21c2027c4af92cf12a61f2470e808c813f0ea403184f90096003404f8181129d027e02589270dd2003403a8079007e1c2442c880304624a8c4a440818096192c4a78119000e241404f88b700e202041c681dd11ad020600389050192192c4a78589009601d403c8953071a4a5446b882d10622b5442d88091286472493a80808193012c0648615129e046402a88d7013e22dc03881dc8193254c062885910564a544a7809f116e31f403540c587fe012a061c007119d02e60038908813f) (ReplayFast.packedGroup 6 0x1e200bc00d002d00c6006823c805700343fd401f801a2f5a00dc00d15d10046006801b2572004200cc4bf003d003601392b9001a001c00c83951d59006601380188043155400f40198112001c2e8800d07fe21643f6801920ba0084051801e80430cd403e40198056174400680071302145c00c80310042007a015c119000e260401581a3003d00ae003811900430ea477187af2391002e00a807104124e3401f91af0176014400582ef03d100460138b53000e2f02005c5a900ea184c91c400987560044298802b245200242cf85750aee002c00380cb004200e403192228073024422d81bd009237bc323911080430044298802b245200242ba859f004e001c30b8711010e0084148884f13010086003814700ea45e48ee85a11c3200e41c68a648013185c01585a90016004438885310dee0ea430980210c323a54004802b004e001c192805300ea010407580b100be400422d4053a4320a5402989ee805700ac0088531000e051c2ce889b0b460eb49bf81e8805700442d1802b006611540de402b800e009c1cd8980802301a40408087042612940408011010e084c87e828f013a0dcc90d82810c2e1864013807b11f62d4401589e4802302040498087004e005434b84a524c6020487e809d18ca185c309921b050201ec035806f0056234c00888ee8057020402c84a500e601dc00a800b003e1bdc00382b91b1e15dc0ba893f00fe00b41ce80f30056015403680bf016e103c030406d95fa01b404180bd02de05e418640838c160b845c382bb049a436442881c9085642c203fc455006501ae013800700d600e2039c07f00e501ee040809d00ee020c042807b00e701cc6c740938426021e3098488810b0214043809305663ffc20b90028127412c20b82ba810f021420e841105760acc8044085810e02141598e1b081e385a043cdf705663852041c09d0106021c6fb82bf1b25021e04282bf1b36103c6ca40859bf2103c6fe40838106107420880ab2011020e11384171ffe0afc75c4081852643f203bc28b21f901ce2bb807680c3089403080be80d343f41b9806880db070c0e08b0a80d3488c0a6806d2436488c034820703a243f400a829305160a3c30986170aea334c97a8073005a4802039d0fd005a115c041806f969a0044584406d800e009c00a898080d702544ef40698b5a1144019406182e23792010c021012d016e0108d8a80af0084129405580421dda029c0210455013601091e2809700840a740438042492201ed23102be130c2744031a70a04f4932400d823200840188007001a4b1475640318062009c01e80850a1a0e6c02188590fda0e344ef8425165100f60458085004e00c41cd8705007a007c403838d0152277c29790dd10ae1fdc122403d81160214013803d027e2512021d16319b900fe01087170412018a01ec08b004e008438b84bf012623741048191256900ce0108716806300840458031010a2efc1cd8bc31f1a00f2018c08b010a00cc57a80310042022c1cd8bc307222a1c38b820907320e5c352855f0b5212841c08d8480632bd4018839100d62a1a019c021125900c601092a0803f4ae40108033006230cc4b7801e806f022c04040338042007c04590e712de4ae445940318042439c039402d804225ba013c02121cd007e003801f071e05740138c7d1745009e00f838f004e2eac97a815c804f1744013401f805a2b2430b8ac1003e184c561401f80c2007c30c805b158d00b6016815d007e2b040188181158900c6016803f158218545638a8300860e6c7c6801e805b2a0c1ca8042804f009c5418ac10112010a013c38f07162e8c0448b808043012c01082930149008601380310042015c20b841f005a128c6b9403197ee00860298021004f00b401886112471008601886d90dba00840538027083610440628d72804f029c36e80310db2031401b402180621b6436e80271aea031436e86d90a6600b404d87150d661b7436d80210062167c019806d1ae100ce01885891ae600b404d87150d66356406c86db0dba1a5c2138465220601343f383c50fbe10bc29f872903be00ca013c6db0dba45e438a8021006200b404d841500aa01a4251859f00de34f4043804d1af2009c1e2846d013e350c04c816d23ba34c204fc027013600c436d86df13de08e465440998136356c6238031005a1a5c5c687430e961f4c39b8ca905f610c406d82390c3a0abc6a84087813600c4036c44d01ee32a2034c6dd082a099c02ac031005a1b1c6be847d09461114036802d094e00c423e86c91cf500c601686db0d861b6436e86c70062026404f80870142029c1f1844508a6128c2aa80691aea35ec690847307961aa439582bd06c601541ff85ed10b21d3c40c87d3278610c2053cbfb04210286018802d0c222d8a04fc09f18c635fa04fc031005a1b74251866e8133021c0258d10810f00c436e802d0db2062202bc6d90dba027c025c6d90dba08d2018c031005a026c38a86b30db21b74004804b0a72317a025c03100a500de6b48d6b082a3422018c5070b4a2fda016c04b006200b436d86d90dba00dc6878d0100ae34240438cff0c36179c1f28cf917d2342c209809e810f00dc5ff4057805a00dc687841900a7318c6884037805a00dc0298c3100ad014e016803700a635cc20b805798c635f2029c6db0dba00b40188d4d0096))) (q (ReplayFast.packedGroup 5 0x2c90d803b160e003c537400b8006141c24a80470016482c5768a370a4e05cc0bd4009872a000c00480370116001430984a9001a01c4008802f071a2a340328bc703da10040ac8fc924163d8a008c003002a002400284e100e2486c00584950039003e0ac89068017000c2838047008a00a2004c08b001a04ea002c003002a00141488711001a01c401a400580060054388800d011601c4002861900120c0c45c8549007a09ca004c003000a184c00a8711001a022c03883550812101c063911d004a057c2a48272800b000c0048005002a184c045800d04fe101c00780130e2201c430b8549072a013c17c83550536000a004c00300860054309808b001a09fc203871100e20022002c003002a184c045800d04fe101c3888071000a1864004c30306a900161ca8003002a1c442a4800d0c26022c0098617009e0be4185831d0c3209fc2038071073200141aa800b1a660022002c003002a1c44309800d0116004c2a48617009e0be41cc827f00660c2c18e920f080e01c417b83551a6626cc011813b199600140088b1f058900462089402801b000c038804a801743e40bf4005800637140028f610822106c7b18f670c262d8a002cdc500060054270861309520014228822e801300640104003800e00440014005882a0ee47844001802e00040038003804e00c2000c61706f6001c000800b0065000600a850700e2184c1bd800700060ed40a380091e0e0034023859d0b462d8c78785491dca3c2423981c500ba10446d591a505220a3414180011dfe3bc41348004801b103420d8f09055636aa004c071000e051c1bd80030c26005428384a91e12002402384151b560a4490c83c2801301c48bc837b0006001c0a38015076a16242ce85a321ea114c7878ee51b56000406881c506620e540468b148007003400b800700560dec0018017000e00340158613086604cc004825704c21bac38e886f10e2206440d86870c2e2ad42d8825d2879005e01980170023009c0268010802f001c1bd800a801b047400b801f00e21a841048041036e18bc00640178072487401f85a900e2047400b800700a213a436686d50032016c1cd805300360a4c02440538b521a8422a926480a300fc2d4811d1c7a007a00dc56d0035012604780491ba2059c6f54049823a10440b980b4807f00fc1b78aec807f047403880170092167401f84e90d9a1b5402b829300ce014405a841b0e7101460b981671b8e10346e4403f823a01c400b8049000e00fc00f404989d616b42d390f5165a05d201cc209003f01c400386bf0061006e00f8121003500a67b381671f95008e01480228007001c001400d801a) (q (ReplayFast.packedGroup 1 0xc0028015000214d2002c00306f61afc0018005074200240058003001a022c01b8940801700241ca800d011604ec0018015000a1384006808b00e2) (ReplayFast.packedGroup 0 0x72572009c001802d00023ab2001c9810003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36162 : (runProg 6 (evenMask 217) (s36162,get4 s36162 0) p36162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h43 h64 h76 h84 h93 h95 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36162 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7541,(R u1 Z5 1)⟩,⟨Z788,(R Z4806 u76 76),Z788,Z788⟩,⟨(R u43 (R u36 Z1773 36) 43),Z5486,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨(R u116 Z2649 116),Z6807,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3955,(R Z7748 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4942,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2016 71),Z5777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2864,Z6906,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z396 1),Z4261,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),Z5209,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2210 43),Z5978,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u121 Z3059 121),Z7121,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4654,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u95 (R u93 Z1485 93) 95),Z5344,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R Z2450 u107 107),Z6698,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3445,Z7283,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,(R Z7591 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R Z4860 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5609,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2735,Z6831,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),(R Z4030 u76 76),Z7802,(R u7 Z306 7)⟩,⟨(R u93 Z1051 93),Z4981,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2064,Z5822,Z2064,Z2064⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6961 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z452,Z4310,Z452,Z452⟩,⟨(R u84 Z1227 84),Z5245,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2255,Z6086,Z2255,Z2255⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z7155,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4699,Z657,Z657⟩,⟨(R u95 Z1588 95),Z5390,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2489,Z6731,Z2489,Z2489⟩,⟨Z3500,Z7378,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,Z7640,(R u65 Z62 65)⟩,⟨Z882,(R Z4885 u76 76),Z882,Z882⟩,⟨Z1914,Z5634,Z1914,Z1914⟩,⟨(R Z2770 u125 125),Z6859,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4103,Z7831,(R u71 Z328 71)⟩,⟨(R u30 Z1090 30),Z5030,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2117 121),Z5841,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7016,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z486,Z4430,Z486,Z486⟩,⟨Z1317,Z5292,Z1317,Z1317⟩,⟨Z2306,Z6374,Z2306,Z2306⟩,⟨Z3341,Z7208,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R Z4738 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z5406,Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z6751,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z7440,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,Z7705,(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z4902 u76 76),Z908,Z908⟩,⟨(R (R u102 Z1976 102) u110 110),Z5652,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2832,Z6885,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z344 7),Z4221,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5052,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z5860,Z2177,Z2177⟩,⟨Z3018,(R Z7058 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4562,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1375,Z5308,Z1375,Z1375⟩,⟨(R u43 Z2402 43),(R Z6542 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3386,(R Z7249 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z758,(R Z4779 u76 76),Z758,Z758⟩,⟨Z1706,Z5438,Z1706,Z1706⟩,⟨(R u116 Z2599 116),(R Z6783 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3665,Z7470,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7548,(R u1 Z15 1)⟩,⟨Z800,(R Z4810 u76 76),Z800,Z800⟩,⟨(R (R Z1816 u100 100) u107 107),Z5495,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2665,Z6813,Z2665,Z2665⟩⟩,⟨⟨(R Z270 u38 38),(R Z3974 u76 76),(R Z7753 u28 28),(R Z270 u38 38)⟩,⟨(R u84 Z1010 84),Z4947,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2022 71),Z5781,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2869,Z6912,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z404 1),Z4275,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1212,Z5216,Z1212,Z1212⟩,⟨(R u43 Z2243 43),Z5998,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7130 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4662,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5348,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2454,Z6716,Z2454,Z2454⟩,⟨Z3452,Z7293,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z4864 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1883,Z5613,Z1883,Z1883⟩,⟨(R (R Z2743 u54 54) u61 61),Z6835,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4042 u76 76),Z7811,(R u7 Z314 7)⟩,⟨(R u93 Z1060 93),Z4986,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2076,Z5826,Z2076,Z2076⟩,⟨(R u116 Z2910 116),Z6976,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z459,Z4329,Z459,Z459⟩,⟨(R u57 Z1239 57),Z5271,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2259 36),Z6154,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u95 Z3257 95),Z7181,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R u30 Z669 30),Z4706,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u95 (R u93 Z1592 93) 95),Z5394,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6737,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3506,Z7404,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R Z7648 u28 28),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R Z4889 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1954 102),Z5638,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 Z2807 126),Z6865,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4115,Z7845,(R u71 Z332 71)⟩,⟨Z1108,Z5034,Z1108,Z1108⟩,⟨(R Z2131 u107 107),Z5846,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2953 121),Z7023,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4439,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1337 u94 94),Z5296,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6418,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,Z7219,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R Z4746 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5410,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R Z7446 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3875,Z7712,(R u36 Z156 36)⟩,⟨Z935,Z4924,Z935,Z935⟩,⟨(R u7 Z1986 7),Z5764,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2847,Z6889,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z364 71),Z4230,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5056,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2187 u110 110),Z5864,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3022 57),Z7075,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,Z4578,Z548,Z548⟩,⟨Z1421,Z5312,Z1421,Z1421⟩,⟨(R u43 Z2407 43),Z6602,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3413,(R Z7253 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z765,(R Z4783 u76 76),Z765,Z765⟩,⟨Z1720,Z5442,Z1720,Z1720⟩,⟨Z2629,Z6789,Z2629,Z2629⟩,⟨Z3696,Z7479,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7558,(R u65 Z21 65)⟩,⟨(R Z807 u76 76),(R Z4830 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 Z1822 36),Z5499,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6818,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u102 Z288 102),(R Z3988 u76 76),(R Z7760 u28 28),(R u102 Z288 102)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4951,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u36 Z2036 36),Z5785,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2875,Z6925,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z422 65),Z4295,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),Z5221,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 (R u36 Z2247 36) 43),Z6014,(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,⟨(R u116 Z3117 116),(R Z7136 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u93 Z635 93),Z4671,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5374,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2472,Z6720,Z2472,Z2472⟩,⟨Z3471,(R Z7322 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,Z7609,(R u1 Z38 1)⟩,⟨(R u65 Z851 65),(R Z4876 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1894 u38 38),Z5625,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2752,(R Z6842 u28 28),Z2752,Z2752⟩⟩,⟨⟨(R u71 Z318 71),Z4055,Z7819,(R u71 Z318 71)⟩,⟨Z1076,Z4990,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z5833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z2923 116),Z6988,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z464,Z4343,Z464,Z464⟩,⟨(R u121 Z1270 121),Z5275,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2280,Z6214,Z2280,Z2280⟩,⟨Z3321,Z7194,Z3321,Z3321⟩⟩,⟨⟨Z683,Z4715,Z683,Z683⟩,⟨(R u95 Z1598 95),Z5398,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u57 Z2509 57),Z6742,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7416,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3840,Z7669,(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z4893 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1962 102),Z5642,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6870,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4192,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5038,Z1121,Z1121⟩,⟨(R (R Z2157 u46 46) u58 58),Z5851,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7039,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z496,Z4451,Z496,Z496⟩,⟨Z1355,Z5300,Z1355,Z1355⟩,⟨Z2334,Z6474,Z2334,Z2334⟩,⟨Z3373,Z7227,Z3373,Z3373⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4750 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1692 65),Z5414,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6761,Z2560,Z2560⟩,⟨Z3619,(R Z7452 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z3883,Z7723,Z194⟩,⟨(R Z942 u20 20),Z4931,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1993 7),Z5768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2853,Z6894,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z368 71),Z4238,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),Z5200,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2198 43),Z5868,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7085 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z555,Z4627,Z555,Z555⟩,⟨Z1427,Z5320,Z1427,Z1427⟩,⟨Z2430,Z6630,Z2430,Z2430⟩,⟨Z3425,Z7267,Z3425,Z3425⟩⟩,⟨⟨Z776,(R Z4792 u76 76),Z776,Z776⟩,⟨(R u102 Z1743 102),Z5468,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2635 u52 52),Z6794,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,Z7494,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R Z7578 u28 28),(R u65 Z26 65)⟩,⟨Z811,(R Z4834 u76 76),Z811,Z811⟩,⟨(R u36 Z1829 36),Z5504,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6824,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4018 u76 76),Z7797,(R u102 Z292 102)⟩,⟨Z1027,Z4961,Z1027,Z1027⟩,⟨Z2050,Z5817,Z2050,Z2050⟩,⟨Z2888,Z6942,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),Z4303,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,Z5241,Z1223,Z1223⟩,⟨(R u43 (R u36 Z2251 36) 43),Z6038,(R u43 (R u36 Z2251 36) 43),(R u43 (R u36 Z2251 36) 43)⟩,⟨Z3211,Z7149,Z3211,Z3211⟩⟩,⟨⟨Z652,Z4683,Z652,Z652⟩,⟨(R u95 (R u93 Z1582 93) 95),Z5378,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R Z2479 u64 64),Z6726,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3491,(R Z7355 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,Z7624,(R u1 Z42 1)⟩,⟨Z859,(R Z4881 u76 76),Z859,Z859⟩,⟨(R u102 Z1900 102),Z5630,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2761,(R Z6847 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),Z4082,Z7824,(R u71 Z322 71)⟩,⟨(R u30 Z1081 30),Z5017,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5837,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z2941 57),Z7009,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z476,Z4358,Z476,Z476⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5288,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6270,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3328,Z7203,Z3328,Z3328⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4726,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5402,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2518 57),Z6747,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z7427,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R Z7689 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),(R Z4898 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5648,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2826,Z6877,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z340 7),Z4204,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),Z5046,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5855,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7045,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u43 Z503 43),Z4462,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5304,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6506,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3380,Z7240,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),(R Z4774 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5433,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6775,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3656,Z7465,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3898,(R Z7743 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,Z4935,Z969,Z969⟩,⟨(R u71 Z2007 71),Z5772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2859,Z6898,Z2859,Z2859⟩⟩,⟨⟨Z387,Z4243,Z387,Z387⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5204,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u43 Z2206 43),Z5954,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z564,Z4642,Z564,Z564⟩,⟨(R u84 Z1435 84),Z5324,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2441,Z6654,Z2441,Z2441⟩,⟨Z3437,Z7272,Z3437,Z3437⟩⟩,⟨⟨Z782,(R Z4796 u76 76),Z782,Z782⟩,⟨(R Z1762 u100 100),Z5472,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2644 116),Z6799,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3718,Z7518,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7542,(R u1 Z6 1)⟩,⟨Z794,(R Z4807 u76 76),Z794,Z794⟩,⟨(R (R Z1813 u100 100) u107 107),Z5487,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2651,(R Z6808 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z247,Z3959,(R Z7749 u28 28),Z247⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4944,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u71 Z2018 71),Z5778,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2865,(R Z6907 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z398 1),Z4262,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),Z5212,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2212 43),Z5982,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3069 u107 107),Z7123,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z599,Z4655,Z599,Z599⟩,⟨(R u95 (R u93 Z1487 93) 95),Z5345,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2451,Z6706,Z2451,Z2451⟩,⟨Z3446,Z7284,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R Z7592 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z825 1),(R Z4861 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5610,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2738,Z6832,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z309 7),(R Z4031 u76 76),Z7804,(R u7 Z309 7)⟩,⟨Z1053,Z4983,Z1053,Z1053⟩,⟨(R u102 Z2070 102),Z5823,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6964,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z453,Z4311,Z453,Z453⟩,⟨Z1228,Z5246,Z1228,Z1228⟩,⟨(R u36 Z2256 36),(R Z6130 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3254,Z7163,Z3254,Z3254⟩⟩,⟨⟨(R u30 Z658 30),Z4702,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u95 Z1589 95),Z5391,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2498,Z6733,Z2498,Z2498⟩,⟨Z3501,Z7379,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7644 u28 28),(R u65 Z63 65)⟩,⟨Z883,(R Z4886 u76 76),Z883,Z883⟩,⟨Z1923,Z5635,Z1923,Z1923⟩,⟨(R u126 Z2800 126),Z6860,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4109,Z7833,(R u71 Z329 71)⟩,⟨Z1103,Z5031,Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z5842,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2949 121),Z7017,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4431,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1322,Z5293,Z1322,Z1322⟩,⟨Z2310,Z6382,Z2310,Z2310⟩,⟨Z3351,Z7210,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4741 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5407,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2542 121),Z6753,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,Z7441,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,Z7707,(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,(R Z4903 u76 76),Z915,Z915⟩,⟨Z1977,Z5761,Z1977,Z1977⟩,⟨Z2836,Z6886,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z361 71),Z4222,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1139 7),Z5053,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u110 110),Z5861,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3019 57),Z7061,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4567,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u95 Z1379 95),Z5309,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2403,(R Z6546 u28 28),Z2403,Z2403⟩,⟨Z3388,(R Z7250 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z759,(R Z4780 u76 76),Z759,Z759⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨(R u116 Z2602 116),Z6785,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3668,Z7471,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7549,(R u1 Z18 1)⟩,⟨Z804,(R Z4811 u76 76),Z804,Z804⟩,⟨(R Z1817 u107 107),Z5496,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2693 116),Z6814,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3982 u76 76),(R Z7754 u28 28),(R Z272 u38 38)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4948,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2023 71),Z5782,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2872,Z6913,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z415 65),Z4283,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1213 84),Z5218,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 (R u36 Z2244 36) 43),Z6002,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7132 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),Z4666,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5349,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2459,Z6717,Z2459,Z2459⟩,⟨Z3458,(R Z7297 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z7605,Z35⟩,⟨(R u65 Z845 65),(R Z4865 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,Z5614,Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),Z6836,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4043 u76 76),Z7812,(R u7 Z315 7)⟩,⟨(R u93 Z1064 93),Z4987,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2081 u100 100),Z5827,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2914,Z6978,Z2914,Z2914⟩⟩,⟨⟨Z460,Z4331,Z460,Z460⟩,⟨(R Z1256 u29 29),Z5272,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u36 Z2260 36),(R Z6194 u28 28),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7184,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z674 u46 46),Z4707,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u95 (R u93 Z1594 93) 95),Z5395,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R Z2505 u128 128),(R Z6738 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3517,Z7406,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,Z7660,(R u65 Z67 65)⟩,⟨(R Z888 u20 20),(R Z4890 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1956 102),Z5639,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 Z2809 126),Z6866,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4118,Z7847,(R u71 Z333 71)⟩,⟨Z1112,Z5035,Z1112,Z1112⟩,⟨Z2136,Z5848,Z2136,Z2136⟩,⟨(R u121 Z2955 121),Z7027,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z491,Z4442,Z491,Z491⟩,⟨(R Z1339 u94 94),Z5297,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6422,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z7220,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),(R Z4747 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5411,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z6758,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3602,(R Z7448 u28 28),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3880,Z7713,(R u36 Z159 36)⟩,⟨(R Z938 u20 20),Z4927,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1987 7),Z5765,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,Z6890,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z365 71),Z4231,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z5193,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u110 110),Z5865,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3029 57),Z7077,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z550,Z4583,Z550,Z550⟩,⟨(R u84 Z1422 84),Z5314,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2409,Z6610,Z2409,Z2409⟩,⟨Z3415,(R Z7254 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z770,(R Z4786 u76 76),Z770,Z770⟩,⟨(R u36 Z1726 36),Z5465,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2632,Z6790,Z2632,Z2632⟩,⟨Z3707,Z7483,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7563,(R u65 Z22 65)⟩,⟨Z808,(R Z4831 u76 76),Z808,Z808⟩,⟨(R u36 Z1823 36),Z5501,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6819 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u102 Z289 102),(R Z3990 u76 76),(R Z7763 u28 28),(R u102 Z289 102)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4953,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2038,Z5786,Z2038,Z2038⟩,⟨Z2876,(R Z6936 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z424 65),Z4298,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),Z5237,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2248 43),Z6018,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3120 u128 128),Z7145,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u93 Z641 93),Z4675,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u30 (R Z1521 u29 29) 30),Z5375,(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6723,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3472,Z7325,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,Z7613,(R u1 Z39 1)⟩,⟨(R u65 Z853 65),(R Z4877 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5626,Z1897,Z1897⟩,⟨Z2755,(R Z6843 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z319 71),Z4058,Z7820,(R u71 Z319 71)⟩,⟨Z1077,Z5014,Z1077,Z1077⟩,⟨(R u57 Z2093 57),Z5834,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2928 u128 128),(R Z6994 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z465,Z4347,Z465,Z465⟩,⟨(R u121 Z1271 121),Z5276,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6218,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3323,Z7195,Z3323,Z3323⟩⟩,⟨⟨Z689,Z4718,Z689,Z689⟩,⟨(R u95 Z1604 95),Z5399,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u57 Z2512 57),Z6743,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,Z7418,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,Z7674,(R u65 Z71 65)⟩,⟨Z895,(R Z4894 u76 76),Z895,Z895⟩,⟨(R u102 Z1963 102),Z5643,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z2816 126),Z6871,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4196,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),Z5039,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5852,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7040,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u43 Z497 43),Z4455,(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1361,Z5301,Z1361,Z1361⟩,⟨Z2336,Z6478,Z2336,Z2336⟩,⟨Z3375,(R Z7228 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z740 71),(R Z4768 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5415,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6769 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3620,Z7461,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,Z7724,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z944 84),Z4932,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1995 7),Z5769,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2854,Z6895,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z369 71),Z4239,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),Z5201,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2200 43),Z5869,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u57 Z3033 57),Z7088,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,Z4631,Z557,Z557⟩,⟨(R u84 Z1429 84),Z5321,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2431,Z6634,Z2431,Z2431⟩,⟨Z3427,Z7268,Z3427,Z3427⟩⟩,⟨⟨Z777,(R Z4793 u76 76),Z777,Z777⟩,⟨(R u102 Z1744 102),Z5469,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2637 u52 52),Z6795,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3713,Z7505,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,Z7581,(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R Z4835 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1831 36),Z5505,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6825,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4022 u76 76),Z7798,(R u102 Z293 102)⟩,⟨(R Z1044 u29 29),Z4962,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2054 u38 38),Z5819,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6943,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z5242,Z1224,Z1224⟩,⟨(R u43 Z2252 43),(R Z6062 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7152,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z653,Z4686,Z653,Z653⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5379,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6727,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3493,(R Z7358 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,Z7629,(R u1 Z43 1)⟩,⟨Z864,(R Z4882 u76 76),Z864,Z864⟩,⟨(R u102 Z1902 102),Z5631,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2766 u125 125),Z6856,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4091,Z7826,(R u71 Z324 71)⟩,⟨Z1082,Z5018,Z1082,Z1082⟩,⟨(R u57 Z2100 57),Z5838,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2945 57),Z7011,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z483,Z4362,Z483,Z483⟩,⟨Z1288,Z5289,Z1288,Z1288⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z6310 u28 28),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3335,Z7204,Z3335,Z3335⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4731,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u95 Z1637 95),Z5403,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u57 Z2524 57),Z6748,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,Z7437,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R Z7690 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R Z4899 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5649,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2827,Z6878,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z341 7),Z4213,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),Z5047,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2164,Z5856,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7046,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z514,Z4463,Z514,Z514⟩,⟨(R (R Z1366 u28 28) u31 31),Z5305,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6514,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,Z7241,Z3382,Z3382⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4776 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1701 65),Z5435,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6779,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3658,Z7467,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3899,(R Z7744 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4936,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2010 71),Z5773,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2860,Z6900,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z389 1),Z4244,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5205,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u43 Z2207 43),Z5958,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u121 Z3048 121),Z7100,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4643,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1438 84),Z5325,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2443,Z6658,Z2443,Z2443⟩,⟨Z3439,Z7273,Z3439,Z3439⟩⟩,⟨⟨Z783,(R Z4797 u76 76),Z783,Z783⟩,⟨(R u43 (R u36 Z1767 36) 43),Z5482,(R u43 (R u36 Z1767 36) 43),(R u43 (R u36 Z1767 36) 43)⟩,⟨(R u116 Z2645 116),Z6801,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3719,(R Z7526 u28 28),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,Z7543,(R u1 Z7 1)⟩,⟨Z798,(R Z4808 u76 76),Z798,Z798⟩,⟨(R Z1814 u100 100),Z5493,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2656,Z6810,Z2656,Z2656⟩⟩,⟨⟨Z268,Z3963,(R Z7750 u28 28),Z268⟩,⟨(R u84 Z1007 84),Z4945,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2019 71),Z5779,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2866,Z6909,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z401 1),Z4263,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1207 u20 20),Z5214,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2213 43),Z5986,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3071,Z7124,Z3071,Z3071⟩⟩,⟨⟨(R Z620 u29 29),Z4656,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5346,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2452 u107 107),Z6713,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3447,Z7287,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R Z7593 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R Z4862 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5611,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6833,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4034 u76 76),Z7808,(R u7 Z310 7)⟩,⟨(R u93 Z1054 93),Z4984,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z2071 102),Z5824,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u116 Z2905 116),(R Z6972 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z455,Z4318,Z455,Z455⟩,⟨Z1232,Z5269,Z1232,Z1232⟩,⟨(R u36 Z2257 36),Z6138,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u95 Z3255 95),Z7164,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z663,Z4703,Z663,Z663⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5392,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6734,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3503,Z7392,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7645 u28 28),(R u65 Z64 65)⟩,⟨Z884,(R Z4887 u76 76),Z884,Z884⟩,⟨(R u102 Z1951 102),Z5636,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z2803 126),Z6863,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4110,Z7834,(R u71 Z330 71)⟩,⟨Z1105,Z5032,Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z5843,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),Z7018,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4437,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1328,Z5294,Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u61 61),Z6386,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,Z7211,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z4743 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5408,Z1659,Z1659⟩,⟨(R u121 Z2544 121),(R Z6754 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z7443,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,Z7708,(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,Z4921,Z917,Z917⟩,⟨(R u7 Z1981 7),Z5762,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,Z6887,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),Z4223,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1141 7),Z5054,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u110 110),Z5862,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3020 57),(R Z7072 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4571,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u95 Z1386 95),Z5310,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2404,(R Z6550 u28 28),Z2404,Z2404⟩,⟨Z3390,(R Z7251 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z761,(R Z4781 u76 76),Z761,Z761⟩,⟨(R u36 Z1714 36),Z5440,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2611,Z6786,Z2611,Z2611⟩,⟨Z3670,Z7473,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z7553,(R u65 Z19 65)⟩,⟨(R Z805 u76 76),(R Z4812 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z1819 36),Z5497,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6815,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u102 Z286 102),(R Z3984 u76 76),(R Z7755 u28 28),(R u102 Z286 102)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4949,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2030,Z5783,Z2030,Z2030⟩,⟨Z2873,Z6920,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z418 65),Z4288,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1215 84),Z5219,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2245 43),Z6006,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7133 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),Z4667,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5350,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2461,Z6718,Z2461,Z2461⟩,⟨Z3469,Z7300,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,Z7607,(R u1 Z36 1)⟩,⟨(R u65 Z847 65),(R Z4866 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,Z5615,Z1888,Z1888⟩,⟨(R Z2745 u61 61),(R Z6840 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4044 u76 76),Z7814,(R u7 Z316 7)⟩,⟨(R u93 Z1067 93),Z4988,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R u116 Z2916 116),(R Z6982 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z461,Z4338,Z461,Z461⟩,⟨(R u121 Z1265 121),Z5273,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2261,Z6202,Z2261,Z2261⟩,⟨Z3317,Z7188,Z3317,Z3317⟩⟩,⟨⟨Z679,Z4710,Z679,Z679⟩,⟨(R u95 (R u93 Z1595 93) 95),Z5396,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6740,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3519,Z7407,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,Z7663,(R u65 Z68 65)⟩,⟨(R Z890 u20 20),(R Z4891 u76 76),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u102 Z1957 102),Z5640,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6868,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z334,Z4190,Z7850,Z334⟩,⟨Z1114,Z5036,Z1114,Z1114⟩,⟨Z2145,Z5849,Z2145,Z2145⟩,⟨(R u121 Z2956 121),Z7033,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4443,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1340 u94 94),Z5298,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2321 u61 61),Z6430,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3359,Z7222,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z733 71),(R Z4748 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1680,Z5412,Z1680,Z1680⟩,⟨(R u121 Z2551 121),Z6759,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,(R Z7449 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,Z7714,(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z4929,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1990 7),Z5766,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2850,(R Z6891 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z366 71),Z4235,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z5195,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2194 43),Z5866,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7078,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z551,Z4623,Z551,Z551⟩,⟨Z1424,Z5317,Z1424,Z1424⟩,⟨(R u43 Z2413 43),Z6614,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3418,(R Z7256 u28 28),Z3418,Z3418⟩⟩,⟨⟨Z771,(R Z4789 u76 76),Z771,Z771⟩,⟨Z1732,Z5466,Z1732,Z1732⟩,⟨Z2633,Z6792,Z2633,Z2633⟩,⟨Z3708,Z7485,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7568 u28 28),(R u65 Z23 65)⟩,⟨(R Z809 u76 76),(R Z4832 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1825 36),Z5502,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6821,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z290,(R Z3998 u76 76),(R Z7765 u28 28),Z290⟩,⟨(R u84 Z1017 84),Z4956,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z2047 36),Z5787,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2877,Z6939,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z427 65),Z4299,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),Z5239,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2249 43),Z6026,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3204 126),Z7147,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4679,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u95 (R u93 Z1580 93) 95),Z5376,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6724,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3488,Z7339,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,Z7614,(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z4879 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1898 102),Z5628,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2757,(R Z6844 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),Z4070,Z7822,(R u71 Z320 71)⟩,⟨(R u30 Z1078 30),Z5015,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5835,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z2939 57),(R Z6996 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z472,Z4350,Z472,Z472⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5285,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6246,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3325,Z7197,Z3325,Z3325⟩⟩,⟨⟨(R Z699 u94 94),Z4722,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1606,Z5400,Z1606,Z1606⟩,⟨(R u57 Z2515 57),Z6744,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z7420,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z7678,Z88⟩,⟨(R u84 Z901 84),(R Z4896 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1966 102),Z5645,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6874,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4202,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),Z5043,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2160 u58 58),Z5853,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2963 121),Z7042,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,Z4456,Z499,Z499⟩,⟨(R (R Z1362 u28 28) u31 31),Z5302,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6494 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3376,Z7234,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z742 71),(R Z4769 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5416,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6772,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3627,Z7463,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,Z7729,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),Z4933,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1996 7),Z5770,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2855,Z6896,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z370 71),Z4240,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5202,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u43 Z2202 43),Z5871,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7090,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z559,Z4634,Z559,Z559⟩,⟨(R u84 Z1431 84),Z5322,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2435,Z6638,Z2435,Z2435⟩,⟨Z3428,Z7269,Z3428,Z3428⟩⟩,⟨⟨Z779,(R Z4794 u76 76),Z779,Z779⟩,⟨(R u102 Z1755 102),Z5470,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u116 Z2640 116),(R Z6796 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3715,Z7508,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3780,(R Z7589 u28 28),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4836 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1833 36),Z5506,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2719,Z6826,Z2719,Z2719⟩⟩,⟨⟨Z294,(R Z4023 u76 76),Z7799,Z294⟩,⟨Z1046,Z4963,Z1046,Z1046⟩,⟨(R u102 Z2058 102),Z5820,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6952,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,Z4307,Z440,Z440⟩,⟨(R u84 Z1225 84),Z5243,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2253 36),Z6074,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7153,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z654,Z4691,Z654,Z654⟩,⟨(R u95 Z1584 95),Z5380,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2485,Z6728,Z2485,Z2485⟩,⟨Z3495,Z7370,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,Z7636,(R u1 Z44 1)⟩,⟨Z871,(R Z4883 u76 76),Z871,Z871⟩,⟨(R u102 Z1903 102),Z5632,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2767 u125 125),Z6857,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4094,Z7827,(R u71 Z326 71)⟩,⟨(R u30 Z1087 30),Z5019,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2102 57),Z5839,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2946 57),Z7012,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z484,Z4363,Z484,Z484⟩,⟨(R u30 Z1305 30),Z5290,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6330,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3337,(R Z7205 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4734 u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u95 Z1638 95),Z5404,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u121 Z2535 121),Z6749,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3559,Z7438,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R Z7692 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),(R Z4900 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5650,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2829,Z6880,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z342 7),Z4214,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5049,Z1129,Z1129⟩,⟨Z2166,Z5858,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7048,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4466,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1372 95),Z5306,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2347 u125 125),Z6518,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z7243,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),(R Z4777 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5436,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2589 116),Z6780,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3661,Z7468,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3947,(R Z7745 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4937,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2012 71),Z5775,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2862,Z6903,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z392 1),Z4246,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5206,Z1182,Z1182⟩,⟨(R u43 Z2208 43),Z5962,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u121 Z3055 121),Z7102,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z570 u28 28),Z4646,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1443 u76 76),Z5326,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2448 u107 107),Z6674,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3441,Z7274,Z3441,Z3441⟩⟩,⟨⟨Z784,(R Z4798 u76 76),Z784,Z784⟩,⟨(R u43 (R u36 Z1770 36) 43),Z5484,(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩,⟨(R u116 Z2646 116),Z6802,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3721,(R Z7527 u28 28),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3738,Z7547,(R u1 Z13 1)⟩,⟨Z799,(R Z4809 u76 76),Z799,Z799⟩,⟨(R (R Z1815 u100 100) u107 107),Z5494,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2658,Z6811,Z2658,Z2658⟩⟩,⟨⟨(R Z269 u38 38),Z3967,(R Z7751 u28 28),(R Z269 u38 38)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4946,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u71 Z2021 71),Z5780,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2868,Z6910,Z2868,Z2868⟩⟩,⟨⟨(R u1 Z402 1),Z4274,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),Z5215,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,(R Z5990 u28 28),Z2242,Z2242⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7129 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4658,Z621,Z621⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5347,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2453 u107 107),Z6714,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3449,Z7289,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R Z7594 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z828 1),(R Z4863 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z5612,Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),Z6834,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4038 u76 76),Z7809,(R u7 Z312 7)⟩,⟨(R u93 Z1058 93),Z4985,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z2072 102),Z5825,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2908,Z6975,Z2908,Z2908⟩⟩,⟨⟨Z456,Z4319,Z456,Z456⟩,⟨Z1235,Z5270,Z1235,Z1235⟩,⟨Z2258,Z6142,Z2258,Z2258⟩,⟨(R u95 Z3256 95),Z7166,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u30 Z664 30),Z4704,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u95 (R u93 Z1591 93) 95),Z5393,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6735,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3505,Z7399,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R Z7647 u28 28),(R u65 Z65 65)⟩,⟨(R Z885 u20 20),(R Z4888 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1953 102),Z5637,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6864,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4114,Z7843,(R u71 Z331 71)⟩,⟨Z1106,Z5033,Z1106,Z1106⟩,⟨(R u121 Z2128 121),Z5844,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),Z7019,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4438,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1336 u94 94),Z5295,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6410 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,(R Z7217 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R Z4745 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5409,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z6756,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R Z7445 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7709,Z141⟩,⟨Z928,Z4922,Z928,Z928⟩,⟨(R u7 Z1984 7),Z5763,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,Z6888,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z363 71),Z4227,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5055,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,Z5863,Z2186,Z2186⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7074,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z547,Z4574,Z547,Z547⟩,⟨Z1391,Z5311,Z1391,Z1391⟩,⟨Z2405,(R Z6554 u28 28),Z2405,Z2405⟩,⟨Z3412,(R Z7252 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z764,(R Z4782 u76 76),Z764,Z764⟩,⟨(R u36 Z1715 36),Z5441,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2613,Z6788,Z2613,Z2613⟩,⟨Z3690,Z7474,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7557,(R u65 Z20 65)⟩,⟨(R Z806 u76 76),(R Z4828 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1820 36),Z5498,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 Z2697 116),Z6817,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z287,(R Z3986 u76 76),(R Z7759 u28 28),Z287⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4950,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u36 Z2035 36),Z5784,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2874,(R Z6922 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z421 65),Z4291,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1217,Z5220,Z1217,Z1217⟩,⟨(R u43 Z2246 43),Z6010,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u116 Z3105 116),(R Z7134 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z632,Z4670,Z632,Z632⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5351,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2463,Z6719,Z2463,Z2463⟩,⟨Z3470,Z7313,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,Z7608,(R u1 Z37 1)⟩,⟨(R u65 Z849 65),(R Z4867 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1893 u38 38),Z5616,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2749,(R Z6841 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z317 7),(R Z4046 u76 76),Z7818,(R u7 Z317 7)⟩,⟨Z1072,Z4989,Z1072,Z1072⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5831,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z2920,Z6985,Z2920,Z2920⟩⟩,⟨⟨Z462,Z4342,Z462,Z462⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5274,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u36 Z2262 36),Z6206,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3319,(R Z7192 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z680,Z4714,Z680,Z680⟩,⟨(R u95 Z1597 95),Z5397,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2507,Z6741,Z2507,Z2507⟩,⟨Z3521,(R Z7413 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3839,Z7668,(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R Z4892 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1960 102),Z5641,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2813 126),Z6869,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4191,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1115,Z5037,Z1115,Z1115⟩,⟨Z2151,Z5850,Z2151,Z2151⟩,⟨(R u121 Z2957 121),Z7038,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4447,Z493,Z493⟩,⟨Z1341,Z5299,Z1341,Z1341⟩,⟨Z2332,Z6434,Z2332,Z2332⟩,⟨Z3372,Z7223,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z736 71),(R Z4749 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5413,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,Z6760,Z2556,Z2556⟩,⟨Z3616,(R Z7450 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3882,Z7719,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z941 u20 20),Z4930,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1992 7),Z5767,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2852,Z6893,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z367 71),Z4236,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5198,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u43 Z2196 43),Z5867,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u57 Z3031 57),Z7079,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z553,Z4626,Z553,Z553⟩,⟨(R u84 Z1425 84),Z5319,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2429,Z6618,Z2429,Z2429⟩,⟨Z3422,Z7265,Z3422,Z3422⟩⟩,⟨⟨Z774,(R Z4791 u76 76),Z774,Z774⟩,⟨(R Z1737 u38 38),Z5467,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2634 u52 52),Z6793,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3710,(R Z7491 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,Z7574,(R u65 Z25 65)⟩,⟨(R Z810 u76 76),(R Z4833 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1827 36),Z5503,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6822,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4010 u76 76),(R Z7767 u28 28),(R u102 Z291 102)⟩,⟨Z1023,Z4960,Z1023,Z1023⟩,⟨(R u36 Z2048 36),Z5788,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2878,Z6941,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4300,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,Z5240,Z1222,Z1222⟩,⟨(R u43 (R u36 Z2250 36) 43),Z6030,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7148,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z647,Z4682,Z647,Z647⟩,⟨(R u95 (R u93 Z1581 93) 95),Z5377,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6725,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3489,Z7346,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,Z7623,(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z4880 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1899 102),Z5629,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2758,(R Z6845 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),Z4071,Z7823,(R u71 Z321 71)⟩,⟨Z1079,Z5016,Z1079,Z1079⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5836,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u57 Z2940 57),(R Z6997 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,Z4351,Z473,Z473⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5286,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6266,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3326,Z7198,Z3326,Z3326⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4723,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u30 Z1620 30),Z5401,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2516 57),Z6745,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3546,Z7423,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,Z7684,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R Z4897 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1969 102),Z5647,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2825,Z6875,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),Z4203,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),Z5044,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5854,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7043 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u43 Z500 43),Z4459,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5303,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6502,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3378,(R Z7238 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4771 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1698 65),Z5417,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6774,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3639,Z7464,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3895 u76 76),(R Z7741 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),Z4934,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1997 7),Z5771,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2856,Z6897,Z2856,Z2856⟩⟩,⟨⟨Z386,Z4242,Z386,Z386⟩,⟨(R u71 Z1171 71),Z5203,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2204 43),Z5872,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u121 Z3045 121),Z7091,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z561,Z4638,Z561,Z561⟩,⟨Z1433,Z5323,Z1433,Z1433⟩,⟨Z2437,Z6642,Z2437,Z2437⟩,⟨Z3434,Z7271,Z3434,Z3434⟩⟩,⟨⟨Z780,(R Z4795 u76 76),Z780,Z780⟩,⟨(R u102 Z1756 102),Z5471,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u116 Z2642 116),Z6798,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3716,Z7515,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3782,(R Z7590 u28 28),(R u65 Z29 65)⟩,⟨(R u1 Z819 1),(R Z4837 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u36 Z1836 36),Z5508,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2731,(R Z6829 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z305 7),(R Z4026 u76 76),Z7800,(R u7 Z305 7)⟩,⟨(R Z1049 u29 29),Z4965,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z2059 102),Z5821,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2901 u52 52) u54 54),Z6955,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z444,Z4309,Z444,Z444⟩,⟨(R u84 Z1226 84),Z5244,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,Z6082,Z2254,Z2254⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7154,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),Z4695,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u95 Z1586 95),Z5381,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨Z2487,Z6730,Z2487,Z2487⟩,⟨Z3498,Z7377,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,Z7639,(R u1 Z45 1)⟩,⟨Z873,(R Z4884 u76 76),Z873,Z873⟩,⟨(R u102 Z1905 102),Z5633,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2769 u125 125),Z6858,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4098,Z7829,(R u71 Z327 71)⟩,⟨Z1088,Z5020,Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z5840,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2947 57),Z7013,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z485,Z4366,Z485,Z485⟩,⟨(R (R Z1312 u28 28) u58 58),Z5291,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,Z6370,Z2295,Z2295⟩,⟨Z3339,Z7207,Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4735 u76 76),Z705,Z705⟩,⟨(R u95 Z1640 95),Z5405,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u121 Z2538 121),Z6750,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3560,Z7439,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R Z7693 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R Z4901 u76 76),Z907,Z907⟩,⟨(R (R u102 Z1975 102) u110 110),Z5651,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2830,Z6884,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z343 7),Z4215,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5051,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z5859,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7049,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4467,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u95 Z1373 95),Z5307,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2401,(R Z6538 u28 28),Z2401,Z2401⟩,⟨Z3385,Z7244,Z3385,Z3385⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4778 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1704 65),Z5437,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),Z6782,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3663,Z7469,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3951,(R Z7747 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1004 84),Z4939,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2013 71),Z5776,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,Z6905,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z395 1),Z4247,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1197,Z5207,Z1197,Z1197⟩,⟨(R u43 Z2209 43),Z5974,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u121 Z3057 121),(R Z7118 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4650,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u95 (R u93 Z1484 93) 95),Z5342,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R Z2449 u107 107),Z6690,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3443,Z7275,Z3443,Z3443⟩⟩,⟨⟨Z787,(R Z4803 u76 76),Z787,Z787⟩,⟨(R u36 Z1771 36),Z5485,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 Z2647 116),Z6806,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3722,Z7539,Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36162 ok36162)
