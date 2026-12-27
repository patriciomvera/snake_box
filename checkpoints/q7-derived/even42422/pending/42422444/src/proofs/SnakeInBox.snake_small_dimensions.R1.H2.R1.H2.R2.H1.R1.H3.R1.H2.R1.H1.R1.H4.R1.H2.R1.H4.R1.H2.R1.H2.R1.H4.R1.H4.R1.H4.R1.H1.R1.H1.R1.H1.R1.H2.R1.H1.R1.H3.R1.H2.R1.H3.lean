import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s36480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 819740897981153308) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933327044768) (lf 1035927976699134006) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407277777095) (lf 1103490773510832196) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9740061023700435124228) (lf 3441023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 105557411659816) (lf 22542605918217) (lf 22542605918217)) (node (lf 99739700883462732043010058) (lf 981890278326222912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 8781316788803793485836) (lf 1007735) (lf 1007735))) (node (node (lf 9731940489) (lf 12214951990) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 819749695819005996) (lf 12819243183) (lf 12819243183)) (node (lf 1513262256791076880) (lf 139652607492186) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 69826438225983) (lf 8560081973902582349860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407194837147) (lf 100059182432280) (lf 120407194837147) (lf 120407194837147)) (node (lf 12886417590) (lf 981890277923356724) (lf 12886417590) (lf 12886417590)) (node (lf 121510666272924) (lf 1103512760656707606) (lf 121510666272924) (lf 121510666272924)) (lf 3490077))) (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 864776895999770652) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 12214796342) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266164902) (lf 5903624711100845686792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017446539126980612) (lf 126452897726488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994520702001000833034) (lf 5637619752) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388921869) (lf 112156629172300) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 828744804740546580) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 981896874993221639) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681310224) (lf 8412580083304722071596) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728711) (lf 134705744666728) (lf 1728711) (lf 1728711)) (node (lf 17249059008) (lf 1071957877524906022) (lf 17249059008) (lf 17249059008))) (node (node (lf 10478164982626875817996) (lf 5637619736) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356244527) (lf 125351037141044) (lf 35738356244527) (lf 35738356244527)) (node (lf 17114587343) (lf 1103478676735262756) (lf 17114587343) (lf 17114587343)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 1035913683047972892) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893165251) (lf 119852807913530) (lf 13893165251) (lf 13893165251)) (node (lf 130857723248842) (lf 828752500516749320) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 647185) (lf 1105960) (lf 647185) (lf 647185)) (node (lf 11068262641749675245580) (lf 1144026463994478632) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323533) (lf 9371972922318135263308) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800679) (lf 1044936278552674324) (lf 8523800679) (lf 8523800679))) (node (node (lf 85771907383428) (lf 1138784) (lf 85771907383428) (lf 85771907383428)) (node (lf 100067571941522) (lf 119858310889516) (lf 100067571941522) (lf 100067571941522)) (node (lf 1794139) (lf 1103509461182251016) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 1044943977549987910) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615939724) (lf 688152) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140200551833759) (lf 1144039658134208564) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 1103490771497566246) (lf 15504007331) (lf 15504007331)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 56628540153895) (lf 10469965852) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630345) (lf 1144039658134208570) (lf 1630345) (lf 1630345)) (node (lf 69826438291535) (lf 1044936277747367944) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 6442876939) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486540) (lf 15435874344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 15301640276) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 8191210137324945391642) (lf 1007725) (lf 1007725))) (node (node (lf 12282224791) (lf 864776894657298456) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 100062001020980) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 1103478675661520916) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162391)) (node (node (lf 12819112095) (lf 1144000075715117084) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 864791189650931766) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474179749) (lf 1103512762401538096) (lf 128108474179749) (lf 128108474179749)) (lf 3440961)))) (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 100066027552796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 8412697182392592056374) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 1103496271203270726) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 106507) (lf 85770966892568) (lf 106507) (lf 106507)) (node (lf 57727112241161) (lf 125351036878888) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 12885688384) (lf 13893214411) (lf 13893214411)) (node (lf 1007715) (lf 828753600296828940) (lf 1007715) (lf 1007715))) (node (node (lf 10805715081) (lf 9060384826) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 819749698234925100) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 15435874400) (lf 1728595) (lf 1728595)) (node (lf 14093884496544365527102) (lf 828755801064947750) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8043492070650799079562) (lf 119852807651352) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1573049) (lf 105561169854516) (lf 1573049) (lf 1573049)) (node (lf 53332690034719) (lf 1103473178908606496) (lf 53332690034719) (lf 53332690034719)) (lf 3244321))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 864776898415689756) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 105558753935418) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 828743704423596040) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552868493) (lf 85770967089180) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452195) (lf 918839882200645672) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140421) (lf 112158239785036) (lf 51132727140421) (lf 51132727140421)) (node (lf 1728691) (lf 7010483405318030360596) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 112159246712908) (lf 12013723795) (lf 12013723795)) (node (lf 105564995961004) (lf 918828888426643500) (lf 105564995961004) (lf 105564995961004)) (node (lf 1826967) (lf 1103469878763061256) (lf 1826967) (lf 1826967)) (node (lf 3219847) (lf 1044936280029069354) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397517) (lf 8053538840) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216705591) (lf 139646433132596) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 1103489671851704356) (lf 53332689952801) (lf 53332689952801)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 981870487116922908) (lf 125905692565667) (lf 125905692565667)) (node (lf 1892551) (lf 8053751866) (lf 1892551) (lf 1892551)) (node (lf 130857051963562) (lf 6494001586253917896712) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647215) (lf 1026915282100977708) (lf 647215) (lf 647215)) (node (lf 103915460059301) (lf 688168) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 139651667968076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2089207) (lf 828752501456273430) (lf 2089207) (lf 2089207))) (node (node (lf 10470203524) (lf 15435874315) (lf 10470203524) (lf 10470203524)) (node (lf 1387172460461588500) (lf 11543511084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357895706) (lf 1103472078054785036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 1044957171689521246) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 8053850136) (lf 2214846491) (lf 2214846491)) (node (lf 1144019871287591070) (lf 139646433427508) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 59930162520133) (lf 1103509463195516966) (lf 59930162520133) (lf 59930162520133)) (lf 3359035))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 88859811120682653817520134) (lf 819749693805658152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027366537) (lf 17046683706) (lf 14027366537) (lf 14027366537)) (node (lf 1648386740299874350) (lf 6051198665889813790732) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7600842271574581133446) (lf 1105972) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 819749693805723692) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 983124) (lf 14027448519) (lf 14027448519)) (node (lf 2105589) (lf 828753601639006240) (lf 2105589) (lf 2105589))) (node (node (lf 18143619768329) (lf 1035913683047514136) (lf 18143619768329) (lf 18143619768329)) (node (lf 100617327796375) (lf 100063611633716) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 1103503964429336596) (lf 6241869909) (lf 6241869909)) (lf 3293463)) (node (node (lf 14966579355) (lf 819740897712701468) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744801) (lf 105565330604086) (lf 141300197744801) (lf 141300197744801)) (node (lf 9003056068993060733092) (lf 108864000188486) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3293521) (lf 286731) (lf 286731)) (node (lf 106113677893777) (lf 918820090991296540) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161584323) (lf 12214599734) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 1103509465611436106) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155211) (lf 100064618266648) (lf 1155211) (lf 1155211)) (node (lf 57727649128457) (lf 139646432870440) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416439491) (lf 125357211287616) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 8560081960708442816524) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 1105978) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 981879282807029804) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 126459138850916) (lf 1728659) (lf 1728659)) (node (lf 140204310388927) (lf 8560081975002093977638) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1286173) (lf 426008) (lf 1286173) (lf 1286173)) (node (lf 11585104751532957843482) (lf 112156629106740) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105785658228184424664121374) (lf 1103489671583268896) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 15235080355) (lf 918820092333621276) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 12885426234) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257893) (lf 828744803935240200) (lf 15638257893) (lf 15638257893))) (node (node (lf 112711552966797) (lf 10470088732) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 1035933474257109032) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 8486484170782192386124) (lf 59928551661581) (lf 59928551661581)) (node (lf 958565) (lf 6494001592850987663380) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 9060679764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 981879282807242796) (lf 1466419) (lf 1466419)) (node (lf 14967005383) (lf 1103478674856214536) (lf 14967005383) (lf 14967005383)) (node (lf 3350935) (lf 936849889374634032) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 12885426200) (lf 88521223348365) (lf 88521223348365)) (node (lf 96114251527134608588390430) (lf 1144034160575987764) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859683) (lf 1103503965503078436) (lf 1859683) (lf 1859683)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 10469769244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027382981) (lf 14630469690) (lf 14027382981) (lf 14027382981)) (node (lf 7315497005) (lf 7453232278088559411208) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 9060171828) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 14630469672) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 119854821228628) (lf 1695823) (lf 1695823)) (node (lf 2023607) (lf 828759098526138390) (lf 2023607) (lf 2023607))) (node (node (lf 84022336846697872777953286) (lf 983051) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 9371972904725949218860) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733373595) (lf 134702523580428) (lf 121510733373595) (lf 121510733373595)) (lf 3162383)) (node (node (lf 2080595991) (lf 983064) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 981884780365168694) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162274341) (lf 1103509463463952426) (lf 59930162274341) (lf 59930162274341)) (lf 3522875))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 94563637493800) (lf 127005875298467) (lf 127005875298467)) (node (lf 1908945) (lf 8486421113790339317824) (lf 1908945) (lf 1908945)) (node (lf 16040911055) (lf 828743704692031500) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 139647037456436) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 981879282806980652) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1035947767908532314) (lf 14966972619) (lf 14966972619)) (node (lf 2007277) (lf 6494001601647080685604) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 94560953106456) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 5637619764) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321741) (lf 1103473178237517846) (lf 6510321741) (lf 6510321741)) (lf 3195163)) (node (node (lf 8191210140627843104918) (lf 85767544537116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288670369) (lf 918834385984782390) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 134705074077790) (lf 61029942616103) (lf 61029942616103)) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 105563922071696) (lf 10469457948) (lf 105563922071696) (lf 105563922071696)) (node (lf 15235375299) (lf 1026920778652483638) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 1103509466953613406) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155085) (lf 9060384792) (lf 1155085) (lf 1155085)) (node (lf 10920940892388331913224) (lf 1035927976698888232) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 8043708269824413548682) (lf 12885884992) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 936849886958714892) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 105559559241735) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 94566053527596) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879316) (lf 15436021862) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153061708849987774) (lf 909828290939273254) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15944730714125) (lf 100062001020952) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 112158239719476) (lf 12684992669) (lf 12684992669)) (node (lf 17114587355) (lf 1103509462792863776) (lf 17114587355) (lf 17114587355)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 9371864809538799108124) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 112156629106746) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040878283) (lf 6493974564656153624584) (lf 16040878283) (lf 16040878283))) (node (node (lf 7527046286980976582794) (lf 100059182333963) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 112156629106728) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 1035940071327137868) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 855785094202769428) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 14630871130) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 94566053740588) (lf 3557187603) (lf 3557187603)) (node (lf 14966907031) (lf 1103489669972656136) (lf 14966907031) (lf 14966907031)) (node (lf 3383707) (lf 891817192172601406) (lf 3383707) (lf 3383707))) (node (node (lf 121506572181645) (lf 112158239719448) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200686117047) (lf 8053850164) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789635) (lf 1103478676869480486) (lf 15369789635) (lf 15369789635)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 125354795368476) (lf 1368103) (lf 1368103)) (node (lf 1712327) (lf 786490) (lf 1712327) (lf 1712327)) (node (lf 15906676941) (lf 7453277314084833198088) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433739) (lf 9328820276) (lf 1433739) (lf 1433739)) (node (lf 130303739076749) (lf 139646433230888) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 786516) (lf 7449747535) (lf 7449747535)) (node (lf 206716307144808) (lf 8781505945485701529622) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 10256632915856606773254) (lf 85764591550488) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 100059450884148) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1103512759985618956) (lf 120410684874907) (lf 120410684874907)) (lf 3293455)) (node (node (lf 6375596055) (lf 85767544438812) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421881) (lf 12214288438) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076773038304034852) (lf 1103490772168654896) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3309887))) (node (node (node (lf 22541666164741) (lf 3539325) (lf 22541666164741) (lf 22541666164741)) (node (lf 1035927981061849222) (lf 94566053412904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044949476048404616) (lf 1026926274868314176) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 140203773452495) (lf 7453151215494289850380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957257) (lf 100064886947894) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 1144008871808237612) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 125358956118106) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 8560054952304818077732) (lf 1941693) (lf 1941693))) (node (node (lf 50031738707987) (lf 327704) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076626847213796245654) (lf 475188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 1103489670912180246) (lf 6241755165) (lf 6241755165)) (lf 3326235)) (node (node (lf 53330676293663) (lf 1035913683047710748) (lf 53330676293663) (lf 53330676293663)) (node (lf 7121298999747529801888) (lf 9371864823832450269238) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407277777123) (lf 1103489673596534846) (lf 131407277777123) (lf 131407277777123)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 90117) (lf 90117)) (node (lf 53330676293657) (lf 7084369465202851627036) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602263833815416992) (lf 12214501430) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407277777063) (lf 1103496271069052996) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9740061028098481635332) (lf 3506559) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241189) (lf 112155286732840) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175202411205714526218) (lf 119859653066816) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974947) (lf 828747003226963980) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 100064618807350) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 819749696624312364) (lf 16040468655) (lf 16040468655)) (node (lf 14027448525) (lf 1035953265466703968) (lf 14027448525) (lf 14027448525)) (node (lf 14093884496544902529118) (lf 855785095276511268) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 120407060603027) (lf 3892740120) (lf 120407060603027) (lf 120407060603027)) (node (lf 12886417590) (lf 105559559241780) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 134702523695130) (lf 1826911) (lf 1826911)) (lf 3522845))) (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 8043645193033766928412) (lf 3422871587) (lf 3422871587)) (node (lf 11953940561512599404548) (lf 139650191573046) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870067985174806694) (lf 6051198663690790535176) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136398098442) (lf 1105944) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10994520702000933650442) (lf 6442926120) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551710789) (lf 1026932871938080844) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023603) (lf 828747003763834900) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 981896874993221643) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 105564659515436) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728663) (lf 1103458883646619656) (lf 1728663) (lf 1728663)) (node (lf 3162371) (lf 7674755353052736733222) (lf 3162371) (lf 3162371))) (node (node (lf 10478164980977407000588) (lf 6442926104) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956091) (lf 126450682986548) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587295) (lf 134702523777060) (lf 17114587295) (lf 17114587295)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 10469670940) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 6443139130) (lf 1630403) (lf 1630403)) (node (lf 130857723248810) (lf 7305649318299359805448) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 253963) (lf 327691) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 119852807913512) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 126457528238156) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523800631) (lf 7305766418486741418004) (lf 8523800631) (lf 8523800631))) (node (node (lf 10470203538) (lf 15301640203) (lf 10470203538) (lf 10470203538)) (node (lf 1387172460461703204) (lf 981879284820557868) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 1103512759717183496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 1071965575314260038) (lf 3293449) (lf 3293449))) (node (node (lf 8117414155484147122316) (lf 139646433132568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 15435874356) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859779) (lf 1103492970520854566) (lf 1859779) (lf 1859779)) (lf 3408183))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 139648446742556) (lf 56628540203047) (lf 56628540203047)) (node (lf 15637995657) (lf 15435874362) (lf 15637995657) (lf 15637995657)) (node (lf 69826438291503) (lf 5534689831825006821388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433759) (lf 9328918580) (lf 1433759) (lf 1433759)) (node (lf 8707709974640019669132) (lf 1144040757645852712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 1144039658134208596) (lf 7449731143) (lf 7449731143)) (node (lf 1007709) (lf 6125057710773940551712) (lf 1007709) (lf 1007709))) (node (node (lf 819742003734659206) (lf 981870486713761816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669479) (lf 1026920777309929524) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 134702523645972) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211543)) (node (node (lf 14966595743) (lf 6715389547731715719196) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744825) (lf 864791190456238134) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307497435301) (lf 134702926594110) (lf 130307497435301) (lf 130307497435301)) (lf 3506497)))) (node (node (node (node (lf 286727) (lf 3211601) (lf 286727) (lf 286727)) (node (lf 87046201075363972919820304) (lf 819740902141902876) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 8486484158687564480566) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 1103509465343000646) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 85771235328024) (lf 221195) (lf 221195)) (node (lf 26940786647049) (lf 126450682724392) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 105561170116672) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007699) (lf 828755799320117260) (lf 1007699) (lf 1007699))) (node (node (lf 11879456905) (lf 119855827861562) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 9371765739143089799212) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 983136) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887615) (lf 828759099599880230) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 981871590655615114) (lf 6442876952) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 34638576050203) (lf 1144019866924613684) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701903) (lf 134702523744288) (lf 69825498701903) (lf 69825498701903)) (lf 3277089))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 9371810766343270563868) (lf 15235063971) (lf 15235063971)) (node (lf 15369609413) (lf 105559559241786) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 6051207670890045292552) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95118293049477) (lf 85771235524636) (lf 95118293049477) (lf 95118293049477)) (node (lf 783720904639398026) (lf 105558753935400) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162629) (lf 1144026463994544204) (lf 59928820162629) (lf 59928820162629)) (node (lf 1108019663920054450) (lf 8560009907512451268628) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 119855827861588) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 8486421102795223040044) (lf 97318457409680) (lf 97318457409680)) (node (lf 2023623) (lf 1103472077786349576) (lf 2023623) (lf 2023623)) (node (lf 3252619) (lf 855785096081817648) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682651) (lf 139646432919576) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823216705567) (lf 119853210615860) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348688) (lf 1103490771363348516) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391789))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 119857237147676) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893165251) (lf 139646433132602) (lf 13893165251) (lf 13893165251)) (node (lf 1941613) (lf 828753600028393480) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590002182) (lf 11543863340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 8053751848) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 119853210615892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783927) (lf 828753600967917590) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237015) (lf 15436177510) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1144008871808598060) (lf 1499191) (lf 1499191)) (node (lf 104576584816600607743361050) (lf 1103473177566429196) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 1071984267011932264) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 139646433230872) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 864791188308705334) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 59930430971973) (lf 1103512761730449446) (lf 59930430971973) (lf 59930430971973)) (lf 3391803))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 94561892663336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1908933) (lf 139646433427514) (lf 1908933) (lf 1908933)) (node (lf 13503584176538181550126) (lf 6124985642184786214924) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187857) (lf 425995) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 864785690750517292) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 17046683732) (lf 14966989007) (lf 14966989007)) (node (lf 2105581) (lf 7674593220167616217120) (lf 2105581) (lf 2105581))) (node (node (lf 18143619751945) (lf 10469212184) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 1144014369366392884) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869901) (lf 1103509461987557396) (lf 6241869901) (lf 6241869901)) (lf 3326231)) (node (node (lf 12819095703) (lf 85765799706652) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171377) (lf 864791192066850870) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003074083391570215076) (lf 134703731900490) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 88521290514576) (lf 85767544586268) (lf 88521290514576) (lf 88521290514576)) (node (lf 15235326147) (lf 1144014369366736950) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 1103512764146368586) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1269899) (lf 100064886702104) (lf 1269899) (lf 1269899)) (node (lf 10920940892388331929636) (lf 100059450884136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198019) (lf 9371972915721065496640) (lf 13893198019) (lf 13893198019)) (node (lf 679987) (lf 855785093665898508) (lf 679987) (lf 679987))) (node (node (lf 14027202705) (lf 475147) (lf 14027202705) (lf 14027202705)) (node (lf 26941189365801) (lf 94564442914860) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569923) (lf 9371981942711529554020) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 855785095410728998) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18143888236565) (lf 139646432870424) (lf 18143888236565) (lf 18143888236565)) (node (lf 11585104749883086422042) (lf 1026932871938015284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357932668928030) (lf 1103490771094913056) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 8412634117704157593628) (lf 12013887651) (lf 12013887651)) (node (lf 1026932878448541828) (lf 105561169854522) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638249700) (lf 7305586267904576503816) (lf 15638249700) (lf 15638249700))) (node (node (lf 6346382602072256233604) (lf 85770967646236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926672416811) (lf 12885426216) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939107644646129676) (lf 119860458373196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958549) (lf 828753600833699860) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 139647037456468) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 94564443127852) (lf 3691421747) (lf 3691421747)) (node (lf 14967005335) (lf 134702523547656) (lf 14967005335) (lf 14967005335)) (node (lf 3449251) (lf 1044936280431722544) (lf 3449251) (lf 3449251))) (node (node (lf 121506840682645) (lf 105561169854488) (lf 121506840682645) (lf 121506840682645)) (node (lf 96114251522628260181950494) (lf 125351037239348) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 1103509463061299236) (lf 6913040483) (lf 6913040483)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 125355399856260) (lf 85769960816668) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630405) (lf 119854821228602) (lf 1630405) (lf 1630405)) (node (lf 1941733) (lf 8560036922513145774088) (lf 1941733) (lf 1941733))) (node (node (lf 1433745) (lf 105562444922932) (lf 1433745) (lf 1433745)) (node (lf 130304007577765) (lf 125351037239336) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 1144034160575987796) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583272) (lf 855785094336987158) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256524826167014998022) (lf 1138808) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11437512784544503578646) (lf 126455380754476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 1103486371706159116) (lf 122610245066955) (lf 122610245066955)) (lf 3211535)) (node (node (lf 4228112411) (lf 17046683672) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 100062001053750) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280644) (lf 134702523875376) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162431))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 94564442800168) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712265) (lf 112163071557696) (lf 1712265) (lf 1712265)) (node (lf 16040911023) (lf 7010429357724455305228) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 918834384642424839) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 94564442865708) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 14630518874) (lf 16040714443) (lf 16040714443)) (node (lf 2007261) (lf 828753601907441700) (lf 2007261) (lf 2007261))) (node (node (lf 32437673631771) (lf 3489988632) (lf 32437673631771) (lf 32437673631771)) (node (lf 7010591510958326464662) (lf 119852807700532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 1103478675795738646) (lf 6510321693) (lf 6510321693)) (lf 3244315)) (node (node (lf 1318945) (lf 981870486713958428) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 8412634131997808754742) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273252903) (lf 134705745166440) (lf 57731273252903) (lf 57731273252903)) (lf 3211591)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 85769960505372) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 9371972910223507357750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1103512766159634536) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42334217805837) (lf 119855827861528) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 12214255656) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 139650862661696) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 1044936278015803404) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 105562445185088) (lf 1812111379) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 1144008871808286764) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726246480931749908) (lf 139653412798566) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1153061708313116862) (lf 936849888703545382) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 18143888187405) (lf 12214255640) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565801250972) (lf 1144026463994478644) (lf 105565801250972) (lf 105565801250972)) (node (lf 14967070879) (lf 1103512761327796256) (lf 14967070879) (lf 14967070879)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 981870486714220572) (lf 29139809902627) (lf 29139809902627)) (node (lf 1468229558381068294) (lf 1026932871938015290) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16040878251) (lf 828750301493461000) (lf 16040878251) (lf 16040878251))) (node (node (lf 7527046286980775231620) (lf 126452897726504) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926672416805) (lf 1026932871938015272) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 13690994764) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 909828289731313684) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 119855828107354) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 1144008871808499756) (lf 3959873587) (lf 3959873587)) (node (lf 16577716375) (lf 1103490769484300296) (lf 16577716375) (lf 16577716375)) (node (lf 3178761) (lf 936853188446388286) (lf 3178761) (lf 3178761))) (node (node (lf 6936696433977169445004) (lf 119852807913496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200686117039) (lf 139646433230900) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789603) (lf 134702523793446) (lf 15369789603) (lf 15369789603)) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 30239321546787) (lf 9371972895929856196636) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638077639) (lf 8053850170) (lf 15638077639) (lf 15638077639)) (node (lf 15906676909) (lf 8560081958509419560968) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695883) (lf 119855827861556) (lf 1695883) (lf 1695883)) (node (lf 6936768500368374268044) (lf 15301640232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 8053850196) (lf 5302214727) (lf 5302214727)) (node (lf 1040507) (lf 828750302701420570) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488019) (lf 85765396856856) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 864791188308672564) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253867210) (lf 1103464382010146836) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326223)) (node (node (lf 6375858207) (lf 85768349745180) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 100063611666486) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425509) (lf 1103492971191943216) (lf 128108474425509) (lf 128108474425509)) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 22541666230281) (lf 22541666230281)) (node (lf 1035927981531652230) (lf 1144008871808172072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 12885590080) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 7674512144379207122956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288604689) (lf 981884783385329718) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 819749694074175532) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1026940569861783642) (lf 1712209) (lf 1712209)) (node (lf 1810621) (lf 828759099465662500) (lf 1810621) (lf 1810621))) (node (node (lf 85231410240267290920763402) (lf 94561490010136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 8053538868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 1103490770423824406) (lf 14832853197) (lf 14832853197)) (lf 3375389)) (node (node (lf 35736342732825) (lf 10469408796) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545776) (lf 981884780365381686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108608643271) (lf 1103490773108179006) (lf 128108608643271) (lf 128108608643271)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (node (lf 53330676293649) (lf 819740899725983772) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 1144014369366638646) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 1103509465208782916) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9740061028098951421958) (lf 3539327) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26940786663433) (lf 5637570600) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175256455500754599946) (lf 1026926274868412480) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974931) (lf 828750301761896460) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 1144014369970962486) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 8412535047308448284716) (lf 11745452199) (lf 11745452199)) (node (lf 14027432081) (lf 15301640288) (lf 14027432081) (lf 14027432081)) (node (lf 14093884496544902529086) (lf 1044936279626416164) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120407194820755) (lf 105557411659800) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515702) (lf 1026926274868150324) (lf 1515702) (lf 1515702)) (node (lf 53332690034767) (lf 1103509462390210586) (lf 53332690034767) (lf 53332690034767)) (lf 3178785))) (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 864776896805077020) (lf 11208532131) (lf 11208532131)) (node (lf 13758931139) (lf 1144014369366933558) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 6124985639985762959368) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 9060679704) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 125351036928040) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 1035940071327039564) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 1026932874555457612) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 9371810775139363586092) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827015) (lf 1103463281693196296) (lf 1827015) (lf 1827015)) (node (lf 3187075) (lf 8560081977201117233194) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875768844) (lf 126450682773528) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 69823350956087) (lf 688180) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144036915530023070) (lf 101166076616740) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260715))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 85769960718364) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503777987) (lf 125351037141050) (lf 15503777987) (lf 15503777987)) (node (lf 130857723052202) (lf 7453223270889304653832) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 385055) (lf 1138728) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 6443139112) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 9371981929517390020684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798647) (lf 7674755343157132083220) (lf 7986798647) (lf 7986798647))) (node (node (lf 10000416900) (lf 15301959780) (lf 10000416900) (lf 10000416900)) (node (lf 1387172460461703188) (lf 1026915279752134700) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961290) (lf 1103463281961631756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 1044946176573243466) (lf 3326217) (lf 3326217))) (node (node (lf 8117414157133615890572) (lf 14630469656) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1144019871287656622) (lf 983092) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1859747) (lf 1103496269055787046) (lf 1859747) (lf 1859747)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1144000075715772444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712325) (lf 1144040757645852730) (lf 1712325) (lf 1712325)) (node (lf 1648386740300070958) (lf 5682263784414951669772) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1695903) (lf 126452897726516) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488437388) (lf 983080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 15435874388) (lf 7449862223) (lf 7449862223)) (node (lf 893021) (lf 6493992592248802672672) (lf 893021) (lf 893021))) (node (node (lf 18143619768341) (lf 85768349646872) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 1035927976698888244) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810525) (lf 1103490770289606676) (lf 1810525) (lf 1810525)) (lf 3227927)) (node (node (lf 10671579287) (lf 94568469331996) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 8412580088802280210486) (lf 106115691323553) (lf 106115691323553)) (node (lf 9003074085041039229124) (lf 134703329247300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522881)))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 87046201075363972919787536) (lf 9371765730346996776988) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 119858981978166) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 1103512763877933126) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 352267) (lf 9060024344) (lf 352267) (lf 352267)) (node (lf 57727649128485) (lf 426024) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980291) (lf 1144019866924875840) (lf 13758980291) (lf 13758980291)) (node (lf 1007667) (lf 8560054939110678544396) (lf 1007667) (lf 1007667))) (node (node (lf 14026940553) (lf 126452897726522) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 864785690750566444) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 17046683744) (lf 1794259) (lf 1794259)) (node (lf 141304358756543) (lf 7305703377987562766374) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 981870491076804746) (lf 125351036878872) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11585104751532957909034) (lf 112155823800372) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701855) (lf 101165808181280) (lf 69825498701855) (lf 69825498701855)) (lf 3326241))) (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 918820091528314908) (lf 11476983971) (lf 11476983971)) (node (lf 13758931077) (lf 1026926274868150330) (lf 13758931077) (lf 13758931077)) (node (lf 66527500738601) (lf 6124994647185017716744) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112710479093893) (lf 85770967351324) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 105559559241768) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 981896875395989580) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 6125057704176870785044) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 119856096297044) (lf 12013756563) (lf 12013756563)) (node (lf 105564995960976) (lf 112161729380396) (lf 105564995960976) (lf 105564995960976)) (node (lf 1630359) (lf 1103473177297993736) (lf 1630359) (lf 1630359)) (node (lf 3285391) (lf 882806693846089776) (lf 3285391) (lf 3285391))) (node (node (lf 86322065875085) (lf 105558753935384) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672799) (lf 1026940568519524404) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348640) (lf 1103492970386636836) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (node (lf 94569074278532) (lf 1026906483659112476) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 119853210615866) (lf 15503777987) (lf 15503777987)) (node (lf 7315693645) (lf 7010510420318724866056) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187979) (lf 100064618266676) (lf 1187979) (lf 1187979)) (node (lf 130303739125925) (lf 139646433132584) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 1026940568519524436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023655) (lf 7010510428015306260502) (lf 2023655) (lf 2023655))) (node (node (lf 30238247673875) (lf 126452897874022) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307581975) (lf 125355869110316) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350219) (lf 1103475376589717516) (lf 122610379350219) (lf 122610379350219)) (lf 3260685)) (node (node (lf 4228128799) (lf 15301640216) (lf 4228128799) (lf 4228128799)) (node (lf 1144019320927797406) (lf 918834384642457654) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 59930430971941) (lf 1103478677137915946) (lf 59930430971941) (lf 59930430971941)) (lf 3440955))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 864785690750451752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613961) (lf 8043699256020504772672) (lf 1613961) (lf 1613961)) (node (lf 13503584176538181550126) (lf 6272559594774731063308) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1140957193) (lf 1138740) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 918828887084269612) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 139646433427540) (lf 16040730831) (lf 16040730831)) (node (lf 2105565) (lf 855785095008075808) (lf 2105565) (lf 2105565))) (node (node (lf 1261025489527685128) (lf 85769960259608) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 135802505322663) (lf 105557411708980) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869853) (lf 1103469879702585366) (lf 6241869853) (lf 6241869853)) (lf 3424537)) (node (node (lf 14966579351) (lf 864776894657495068) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171361) (lf 918834385179476022) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892455) (lf 134704134553680) (lf 1892455) (lf 1892455)) (lf 3227973)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 105563922088092) (lf 981870486714007580) (lf 105563922088092) (lf 105563922088092)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1103509466014089296) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1400971) (lf 9060171800) (lf 1400971) (lf 1400971)) (node (lf 10920940888539839889416) (lf 100061195714600) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14698537163) (lf 126456722931776) (lf 14698537163) (lf 14698537163)) (node (lf 111830139851395718072385586) (lf 891813890684928012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7674638256168252833928) (lf 1138746) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416622125) (lf 1026915279751823404) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 15301804132) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708850118878) (lf 882806693175001126) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 18143888236557) (lf 100059450884120) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 1035940071326974004) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357382577569822) (lf 1103496268653133856) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 112160655638556) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1144019866924613690) (lf 1630279) (lf 1630279)) (node (lf 16040960203) (lf 6051252706886319079432) (lf 16040960203) (lf 16040960203))) (node (node (lf 7526974222789667537028) (lf 94567328481320) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 112155823800360) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 981896877006602316) (lf 114912724082885) (lf 114912724082885)) (node (lf 958517) (lf 7010510426915794632724) (lf 958517) (lf 958517))) (node (node (lf 29139004497941) (lf 1035947770123173978) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 1026915279752036396) (lf 3959857203) (lf 3959857203)) (node (lf 14161600663) (lf 101164197568520) (lf 14161600663) (lf 14161600663)) (node (lf 3514795) (lf 7674755358550294872112) (lf 3514795) (lf 3514795))) (node (node (lf 103914654638221) (lf 1144019866924613656) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372719) (lf 126450683084852) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 1103512761596231716) (lf 15504023779) (lf 15504023779)) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 1144000075715575836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15637995717) (lf 1144034160575987770) (lf 15637995717) (lf 15637995717)) (node (lf 1941709) (lf 828759097586614280) (lf 1941709) (lf 1941709))) (node (node (lf 1695889) (lf 112159246352436) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 126450683084840) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 125351037239380) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583272) (lf 1044936278686892054) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10256632912558071889926) (lf 17046757502) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437512780695877238806) (lf 11543707692) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 1103490769752735756) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 6375596059) (lf 85765396955164) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 1026920777309962294) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304280612) (lf 1103486374122078256) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244351))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 1026915279751708712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638077577) (lf 9371864829330008408128) (lf 15638077577) (lf 15638077577)) (node (lf 17114718415) (lf 7231790286609372577804) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731785) (lf 918834384642424843) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 11543150636) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 119854821277786) (lf 14966972615) (lf 14966972615)) (node (lf 2007229) (lf 7305658340891777351716) (lf 2007229) (lf 2007229))) (node (node (lf 50031738724379) (lf 3892641816) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 6442926132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820749) (lf 134702523662358) (lf 6241820749) (lf 6241820749)) (lf 3277083)) (node (node (lf 35736342749213) (lf 85768349843484) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197695649) (lf 8486421108292781178934) (lf 141300197695649) (lf 141300197695649)) (node (lf 61029808136231) (lf 127555697860712) (lf 61029808136231) (lf 61029808136231)) (lf 3227975)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 1144000075715264540) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 126456051843126) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 5460866824533992112136) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 80999653353768227677749252) (lf 125353386082328) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 100063611633704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 1144019866925072448) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007219) (lf 7674737324360576057356) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 12886007872) (lf 1812127763) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 864785692092792876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308438262509764628) (lf 17046683768) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1148553160883421374) (lf 999900283486847014) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 51129505521685) (lf 1144014369366392856) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 119852807913524) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 1103473179177041956) (lf 140202699612367) (lf 140202699612367)) (lf 3457321))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 85768350105628) (lf 55528894275619) (lf 55528894275619)) (node (lf 1468229558850871302) (lf 13690830906) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040681643) (lf 6125057697579801018376) (lf 16040681643) (lf 16040681643))) (node (node (lf 253969) (lf 126453166161960) (lf 253969) (lf 253969)) (node (lf 59926672416781) (lf 13690830888) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 112158239883340) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 936849887495585812) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 125351037239303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 981879283209945132) (lf 12282388643) (lf 12282388643)) (node (lf 16577519767) (lf 1103496267042521096) (lf 16577519767) (lf 16577519767)) (node (lf 3211529) (lf 1044939579503476798) (lf 3211529) (lf 3211529))) (node (node (lf 8117288054694580748428) (lf 125351037141016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200686117023) (lf 15301640244) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892579) (lf 1103486373450989606) (lf 1892579) (lf 1892579)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 126454307012636) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027382921) (lf 139646433230906) (lf 14027382921) (lf 14027382921)) (node (lf 15906480301) (lf 855785093397463048) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302663) (lf 119856096297012) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 125352379449384) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 139646433230932) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 828753601236353050) (lf 1007707) (lf 1007707))) (node (node (lf 10671546515) (lf 819740897712504856) (lf 10671546515) (lf 10671546515)) (node (lf 105015777091751) (lf 918834384642424884) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867162) (lf 1103469879568367636) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195157)) (node (node (lf 10805829787) (lf 10469310492) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421857) (lf 1144014369366425654) (lf 106115691421857) (lf 106115691421857)) (node (lf 125909316706469) (lf 1103496269726875696) (lf 125909316706469) (lf 125909316706469)) (lf 3375425))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 100059182432296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 105561170018368) (lf 50033081294923) (lf 50033081294923)) (node (lf 1144045712428351662) (lf 8191020978444014092300) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5436088337) (lf 100064887046198) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 7084369473998944649260) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 126458467762266) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153055660864929980) (lf 7305703376888051138596) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 85232590831888008332066826) (lf 1026915279751708696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 139646432919604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1103496267982045206) (lf 14832853149) (lf 14832853149)) (lf 3391773)) (node (node (lf 53328528777241) (lf 85769960456220) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545760) (lf 100062001266742) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608643239) (lf 1103496270666399806) (lf 128108608643239) (lf 128108608643239)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (node (lf 87045020344130017658339344) (lf 819740900531290140) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 981884780768084022) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 1103512763743715396) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 79174032212100) (lf 9060024331) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128487) (lf 6442876968) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416455883) (lf 1035933474257371200) (lf 120410416455883) (lf 120410416455883)) (node (lf 974899) (lf 8560027917512914272268) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 112159514787898) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 100067101294636) (lf 12819226795) (lf 12819226795)) (node (lf 114912791199888) (lf 1144039658134208608) (lf 114912791199888) (lf 114912791199888)) (node (lf 14093884496544902398014) (lf 7674755351953225105444) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 711654513434574986) (lf 5637570584) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12886417590) (lf 12885426228) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701915) (lf 1103472079396962336) (lf 69825498701915) (lf 69825498701915)) (lf 3211553))) (node (node (node (lf 1204359) (lf 3244383) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 105563585773596) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 918839882200645690) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 6493920521460625080328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479126669) (lf 139647037456408) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611234467) (lf 475176) (lf 11611234467) (lf 11611234467)) (node (lf 59928551710733) (lf 13690896460) (lf 59928551710733) (lf 59928551710733)) (node (lf 1859763) (lf 828750302298767380) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 13690830855) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 8043699245025388494892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2023647) (lf 1103464381204840456) (lf 2023647) (lf 2023647)) (node (lf 3195139) (lf 891813892698193962) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397525) (lf 475160) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576148527) (lf 8053751860) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690051105) (lf 1103486373316771876) (lf 53332690051105) (lf 53332690051105)) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 1144000075715477532) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 688186) (lf 15503843527) (lf 15503843527)) (node (lf 129757540335786) (lf 8560027915313891016712) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 647199) (lf 94567060373548) (lf 647199) (lf 647199)) (node (lf 130304007577771) (lf 125351037141032) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 13691191372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114783975) (lf 828750302432985110) (lf 17114783975) (lf 17114783975))) (node (node (lf 85771907383428) (lf 125353386246244) (lf 85771907383428) (lf 85771907383428)) (node (lf 11363716796102272647188) (lf 1035922479141093420) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961242) (lf 1103464381473275916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 1044949475108126800) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 786456) (lf 1302559) (lf 1302559)) (node (lf 1144019871287656606) (lf 17046683700) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876069) (lf 1103503965637296166) (lf 1876069) (lf 1876069)) (lf 3522871))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 94561490010152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077637) (lf 983098) (lf 15638077637) (lf 15638077637)) (node (lf 1648378493358686254) (lf 5903624713299868942348) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695919) (lf 425991) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 17046683688) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1144040757645852756) (lf 14027448523) (lf 14027448523)) (node (lf 1711434936395595868) (lf 6494001599448057430048) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 13745439023113) (lf 1026906483658555416) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642841239) (lf 12214255668) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321755) (lf 1103496267847827476) (lf 6510321755) (lf 6510321755)) (lf 3277079)) (node (node (lf 12819095707) (lf 774704905868115996) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 8486367065097252634678) (lf 141300197744817) (lf 141300197744817)) (node (lf 9003074085041039229092) (lf 134703463465030) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3260753) (lf 155659) (lf 155659)) (node (lf 106113677910173) (lf 864776894657544220) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713411) (lf 1026920777310273590) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 1103496271471706186) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 614411) (lf 9060122648) (lf 614411) (lf 614411)) (node (lf 57727112224777) (lf 8053489704) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698520779) (lf 8486529200181396406336) (lf 14698520779) (lf 14698520779)) (node (lf 811091) (lf 828759097855049740) (lf 811091) (lf 811091))) (node (node (lf 11879587985) (lf 475143) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 94563637608492) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 139646433427552) (lf 1728707) (lf 1728707)) (node (lf 140204310388959) (lf 7453277330577507614758) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 981871590588432522) (lf 126450682724376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11585104751532957909018) (lf 981896874993221684) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 1103486373048336416) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227941))) (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 12013854883) (lf 8043699236229295472668) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 1035933474257109050) (lf 15369543813) (lf 15369543813)) (node (lf 1621353597059760168) (lf 6493929528659879837704) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 112711552835717) (lf 85771235786780) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 1026926274868150312) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 8412697194487219961932) (lf 59928820162573) (lf 59928820162573)) (node (lf 991349) (lf 6493992585651732906004) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 1106004) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944592) (lf 9371864818334892130348) (lf 105564995944592) (lf 105564995944592)) (node (lf 2023575) (lf 1103475376321282056) (lf 2023575) (lf 2023575)) (node (lf 3318163) (lf 891813893100847152) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 105559559241752) (lf 103914386186381) (lf 103914386186381)) (node (lf 96111964126363120197550110) (lf 14630469684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401323032608) (lf 1103496268921569316) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642914) (lf 1035913683048071196) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503843527) (lf 1026940568519524410) (lf 15503843527) (lf 15503843527)) (node (lf 7315693613) (lf 7305658325498614562824) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 100064886702132) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 119853210615848) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 14630469716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781943) (lf 7453232285785140805654) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650343447) (lf 1106040) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437260579116744491030) (lf 1026915281094344748) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510733439179) (lf 1103478675124649996) (lf 121510733439179) (lf 121510733439179)) (lf 3326221)) (node (node (lf 6375612447) (lf 15435874328) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 100061195747382) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 134702523826218) (lf 57731139018789) (lf 57731139018789)) (lf 3506491))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 918828887084204072) (lf 100617059360931) (lf 100617059360931)) (node (lf 15637979273) (lf 918839883542921280) (lf 15637979273) (lf 15637979273)) (node (lf 17114718439) (lf 6493920523659648335884) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 9060679732) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 94563637559340) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1026940568519573594) (lf 13893198023) (lf 13893198023)) (node (lf 2105533) (lf 1044936279357980704) (lf 2105533) (lf 2105533))) (node (node (lf 1261025489527668744) (lf 1144000075715018776) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135802505322647) (lf 112155286782004) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321749) (lf 1103472078725873686) (lf 6510321749) (lf 6510321749)) (lf 3162395)) (node (node (lf 14966841503) (lf 918820090991247388) (lf 14966841503) (lf 14966841503)) (node (lf 106115557105825) (lf 8043699250522946633782) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 114361558327376) (lf 61029942616135) (lf 61029942616135)) (lf 3342661)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 105563922088080) (lf 85768349892636) (lf 105563922088080) (lf 105563922088080)) (node (lf 14161633475) (lf 125356540198966) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1103512764549021776) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1663115) (lf 112159246352408) (lf 1663115) (lf 1663115)) (node (lf 10920940892388331929608) (lf 1026920777309929512) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14698504387) (lf 9371981922920320254016) (lf 14698504387) (lf 14698504387)) (node (lf 2023669) (lf 909828289194442764) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 9060679738) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 11543199788) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879364) (lf 139653278580836) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153061708850118846) (lf 891813892429758502) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 51129505521691) (lf 864791188308672536) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953559197) (lf 13690830900) (lf 12953559197) (lf 12953559197)) (node (lf 14967070927) (lf 1103503965234642976) (lf 14967070927) (lf 14967070927)) (lf 3260711))) (node (node (node (lf 1597603) (lf 3539297) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 918820093944234012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1468216364241534982) (lf 112155823800378) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15906463915) (lf 6125039683181291503624) (lf 15906463915) (lf 15906463915))) (node (node (lf 7527046280383705464964) (lf 9060122664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926403964965) (lf 981896874993221672) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301387) (lf 1026932871938179148) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007269) (lf 828759098391920660) (lf 2007269) (lf 2007269))) (node (node (lf 46731190542357) (lf 14630838362) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 11543412780) (lf 3557187619) (lf 3557187619)) (node (lf 16577716423) (lf 1103486371437723656) (lf 16577716423) (lf 16577716423)) (node (lf 3547567) (lf 882809992917844030) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682637) (lf 13690830872) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691372703) (lf 786484) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876195) (lf 1103475378334548006) (lf 1876195) (lf 1876195)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642884) (lf 8486529180390187106332) (lf 125355869642884) (lf 125355869642884)) (node (lf 13356277897) (lf 125351037239354) (lf 13356277897) (lf 13356277897)) (node (lf 1941677) (lf 7305703361494888349704) (lf 1941677) (lf 1941677))) (node (node (lf 1302667) (lf 9060384820) (lf 1302667) (lf 1302667)) (node (lf 103915460010125) (lf 786472) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 126450683084884) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161204) (lf 7305766419586253045782) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10256632915856673923078) (lf 139647037456504) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512784544503480342) (lf 139649520484396) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245001371) (lf 1103509461450686476) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 4228112407) (lf 918820090991149084) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 1035927976698921014) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678058756990325784612) (lf 1103489672657010736) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3277119))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 11543085096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1908873) (lf 105559559405632) (lf 1908873) (lf 1908873)) (node (lf 17114718383) (lf 7305577262904345001996) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473609) (lf 100064618512438) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 94566053478444) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1144034160576036954) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 8560036937906308562980) (lf 1941725) (lf 1941725))) (node (node (lf 50031738740763) (lf 125351036780568) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 125351036928052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 1103486372377247766) (lf 6241820701) (lf 6241820701)) (lf 3293467)) (node (node (lf 53328528793625) (lf 1026906483658752028) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197630113) (lf 112162400469046) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214755541699262988326) (lf 134706147819630) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3260743)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 7527136358968959959068) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 9371981917422762115126) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 828739306377019400) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000833945388945089052676) (lf 125353654517784) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994466657705893576714) (lf 112155286781992) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928820162635) (lf 981896874993287244) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023651) (lf 6493929535256949604372) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 112159246417996) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132681342992) (lf 864785692898099244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1827027) (lf 134701181263908) (lf 1827027) (lf 1827027)) (node (lf 17249067201) (lf 1044936279760633894) (lf 17249067201) (lf 17249067201))) (node (node (lf 10478164982626875818004) (lf 105557411708952) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356244535) (lf 6443139124) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202699612319) (lf 1103475378200330276) (lf 140202699612319) (lf 140202699612319)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 1026906483659014172) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106338197510) (lf 112158239719482) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15235375275) (lf 6493992579054663139336) (lf 15235375275) (lf 15235375275))) (node (node (lf 385041) (lf 327687) (lf 385041) (lf 385041)) (node (lf 59926403915789) (lf 112158239719464) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 125358016593996) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147447) (lf 999900282278887444) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 1106016) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388627) (lf 8486484153190006341676) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568218308758) (lf 1103503963624030216) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 1071964475802632260) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939732) (lf 126450682986520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 140200551833775) (lf 125352379449396) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007363) (lf 1103489671985922086) (lf 15504007363) (lf 15504007363)) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 56628003282983) (lf 9371981903129110954012) (lf 56628003282983) (lf 56628003282983)) (node (lf 1908935) (lf 15301640250) (lf 1908935) (lf 1908935)) (node (lf 1957999) (lf 891813890416492552) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 6442876935) (lf 1433735) (lf 1433735)) (node (lf 8707655931444491223180) (lf 1144039658134208552) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1035953265466703956) (lf 7449731147) (lf 7449731147)) (node (lf 1007675) (lf 1044936278955327514) (lf 1007675) (lf 1007675))) (node (node (lf 12282159251) (lf 85765799510040) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 100061195714612) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253801626) (lf 1103473178103300116) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227925)) (node (node (lf 10805829783) (lf 85769960357916) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 7527136373262611120182) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132901) (lf 1103509463866605616) (lf 130307766132901) (lf 130307766132901)) (lf 3408193))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786663461) (lf 3892740136) (lf 26940786663461) (lf 26940786663461)) (node (lf 50032947060803) (lf 1144019866924777536) (lf 50032947060803) (lf 50032947060803)) (node (lf 974965) (lf 8559955859918876213260) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 1026920779927552054) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 7527091331768779194412) (lf 11879702695) (lf 11879702695)) (node (lf 1513254010252525584) (lf 14630715482) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2089087) (lf 7453277329477995986980) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897410068490) (lf 11543085080) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12886417590) (lf 105558753935412) (lf 12886417590) (lf 12886417590)) (node (lf 14832738461) (lf 1103509462121775126) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 35736342732817) (lf 1144000075715215388) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595480224) (lf 1026920777310175286) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726957799) (lf 1103509464806129726) (lf 135805726957799) (lf 135805726957799)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p36480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5482480808eb71d6c06550b78e02165285ac2ad0655054e033816902a542ce06890b181c60caa857c34b04e93de62d48f78a15b412440650ab85221cae033872aa1531cbc21e507582d241d2853c7510195215e156831c84af095c133469590e2215c34a50a580ce0a04020807ca14741243d850a182d203d414282eb0f31427e033804300fd42761e88320a13716a42804ffb838e0344071870107620f3c196479980ce40a4415879904ca00540038ffaa053019c3a187692051405680a826aa133019c0b48156a12f1c041d847d7909e1f5a84ac0d101c60cb2849c2ad064d424681087728e53006c06587290e4d1e9e41587a68fdb21643f6508f844e0b823fdc7db0ff542361ef832c8e631cc4065508b80b20b2c844c22704991d4e3a980ca8e5b0e2c065872d02f5421e1f883889ef3032c2808f790ea1421683383d6a1070f7c1be500f844a403a840c06701da027403f907fa0921d2a14ec38b05393f9e0398fe6a0fb0a4c3ce8862a0bb1abc82e507b8242071283cc3a307a541de43f87cb90e21f2a83ac06701ea072c103815120e740843c4507181a20cb2837c06f00a23d627cdc06f00a23e6a832c10520c941b6087832ca0d7204c3ed874ea0d30bfc1965039812204141689038a0cf217c3f0506585a20caa831c2ff04e91b5636a90618dce2174438886e8f3b21543ce46d78d5e142c2b486d68e6b1cd440c4fe785fe3f9a82fcfa50b59417635d86d4903f21c440f485f90c2217a7e6c7590195205643888149f2b1ad419a83448f3f1e7c7ca831a8f933f343e4505b866a0d0a82cc1e70799415e3138f6090fb0cec1d4838e90f721f443d8fd2a0ab13b4074505389f21692821c6b520853fce03881eb1fe5410e19a9042a0a30a7c3d0c0cb0e521e82827c8690f3d413611085f504d9412e42c8794a093216439f504780d2054a822c169040d40660349018a0870d0c7e0838ea08321f43e4503f8222085a81ec0e507993fb635a83431fa21b523d7c7a10f5e0c723a4c86b0e911ce67f6831c8e0f1ce4383503b8d5e1ce47e9503980b202ca816c08d00d60884816829f0f26407643587a0a02b40743ca479180d640b2398c75110d21d1a397c7fb01961cc43ad47258f221e64392872f0e761fe480a50378eaa032a395c0cb0ea21d54392872b0e761fd480ad015010140d606584390eaa40ce42c87f4a0631e6441587f8a05f1ecc18e502d8442099a815c40b087d40a603e800502a1409e04e831b0e921ebe43587aea04b01440435023812e139c074501fa03e032a80dd01b0195408642c8764a03f1d9480ec8590ea9406e3ab8f8d02a1406606587550e561d940ac501781961d6418f87b38e5e1eca80ac00908711d864348760a027090c57a500380d2400a808c069008203d40b48feb80fa032c7f5873aa01f0c2c039835d04e91dd642787749fef3fdc3c8500d83a20542805c30b06f1402643487908ee321ac3b847f190d21fc2803c0cb0eaa1cac3fa84369007032c396c7710e5321ac3a9400d82fa1dc43ba87290e5a1d4c40180cb001a1202802c3e50791062e049818aa0070474800c0cb0eaa1cac3b281529fff04040434ffd823e058a3b3c767109e1e5a7fdc15100fa3fe63b08ff790d21cea3aec86b0eb93fd639787989fe70d7c0b142578f32032c3978758849f093c0118256831f024c0c74ff1844209920c7c127031d3fbe18d8fed81961eb47f5c8690ea13fa6039830b1fcf089413a4fe58d761c147f1cf570da53f86012803704993f7e382873990f61ce4436c86d0dcd3f76085832a9eb3042404347c78126063a1e3c6bb1eb10f161e380e307891cde39b87c69f833f043e44fdb845e08c43554fad872e15fc7d646d78a32206436b87358e6a21927ecc57303fa16b27ebc0a7099d3f560ba819e9fa71aec7e24fb59f6a1f227e8c85d0f6f21c43db473390be1ccc3f083d29f9f3e1c01c4fcd8e721f727e5c22700b209427e4c6c30e0d3f1e10183d48f8321f43e04fc58db61c1a3dcc7b907aa1ccc3f04fc390f63f0643e87b49f7f0d147c4c6e71f121ee27dec6af0dad3eee199826106a13ee63bf881790c2205a40ec87d10393ede40e8fb590fa216a7d9c7330f8a0d4a7d8c77f1f5f21843dc4fad8422029c0e04f678d323d9a7d5c30705553ea632a857b091e13127d3c5ab1f4b217c43088309f471b0c1d283509f43089c16482aa9f3f14e429881309f3b01bc7cdc10b010d3dd620a8f749f3332fc663862719853e5e631862b154d3e5643487ac8fa721a43e94f938e3e0e5437e4f9181aa03941094f8f8fee3e3642787668c0b17ec30286aa9f171ac42ec883b8dce20ec7c4c86110e53e1e114822b0d553e1627c80e89f0704247c0c06f010d209643488248433047c0a042158432034410a4f7f821e3df61f8832c9ef713f43f88f7990d220227bbc3030cf93dd604b84ef09313dce0f182129ee3025c20784b509ce12627b7c6e707a621bc43887de9edb197434d8f6b8afe0e6437e4f698d363d9e1cb857f0df93d962a286e7103a21f44364f63845a0aaa7b0c6af0daa175442e883990e220e27afc6151e993d762b385469eb71abc35d86db0c3e188c312865f1eb31b543828f5790b63d5643e887a9ea71abc35f86d69ea31abc36b868706853d3e36f833b073e0e327a6c22d060a09f2369c6af0da5) (ReplayFast.packedGroup 6 0x6421f516389f2458a8b5c36f06ce1aaa8b4c2eb0be2199a7c2c30f1f09459e2db8646a06340c421e51658b7a187a8b1c71322a545862ed86aaa2bf0cd41c6515d895a027a25fc3430f6e1f7c1e942d785b20b5c37e41b9820e06e425f80b4a2b720d43ad873b0ff602048acc009086d455e3cd87fb0875455641a90bca2a70c3c33e47af81f61eba8a8c191028d453e38686fca123411c848817ca29b20ac3345139a2720f0a8a5c713078909562ef8254a2930d2c1e151478e260f328a2cf8704a9450e04091419fee3fc289fd049010144f60298f80a2771c4c1e45139861e1c5289bc34b06fd44d62f99133880e10fa898c3e106fd44be26080b6a25b1b2438a512b8cae0b72894c1eb1ff9449e0e8811d208d0b7e27b80e885b70b7c37c82daa24b195437e47af85d21eba891c03304a944863b0900ca23f0f3c1e1511d8cae0b823cfc08d055e087c3cf511ba042411a88cc1110425445e174821f0f5f1ebc14f44138dce1f941ea441188261044355511580b20b6426180b6a227075441a511180fa3fe480650ed86a2439e3e087b4a1bb01447c050c990ea20cc2d5502781e2011c15c9026a1831e5c7c68158a16f05a480650ab8da20dd21bdd02102b10dce1b986a306f5429e13590a1a06210fa84ec11d02b11d560398754801b023c006479f85d21e7a813c089204d426e04490e684af01ac12b501580d64052383c6db0e0d420607f84fea0e7023c855504d89b641ca392c06d0e4940460e59010853b023414e504381f213f281dc4d7213540b6176909ca057023c86e502589ca42da7f2c2f721913f26036904c9ebb1374815487d8db640ea43cc08921010f1e36d83c690ef01d487641538396054a438c1cb214110e626a843890df0224860486b85e240b2434c6df2085218636f887c90b3017412648558db63f92429c6db1f910206033808080fb019c03e408380ce020a03fc06700fd021603380848a931b742a445458dba15122ebc6b10bad05ee045817a84cb01ac13240a18112028214fc08d053d05f6045817c82ff022c0bf443b80da10ea04ec0890139120e0478482886f01b421b443f80da10fa21ec06d087909a6035826884db01ac136426780d6099a135c06b04d50566034815882ab01a40aa415780d2055a0a8c06902a112060478480813f022404f40a38112028a1a3c6b5068d0d1635a834486931ad41a4451d8d66147228dc6b30a351466359851886871ad41a142a3811a0a8a242c08f09091c0e36d8702871b1b7c1c6454b8dba152a2a3c6dd0a8d214636e8f5c87271b7c1c943918dbe0e421c7c6df071d1b6635786d88a2f1acc28b47058db61c12384c6db0e110a8604682a08bb31ac42ec45d38d62174a2eac6b10ba9213e03890248f8b21843e2476d90c21db2424c87110dd1eae43887aa8efb21c43be478f90b21e3a3afc8590ebd20d643490a68e4721a439147fd90d221223f3c8690ff91f963f387e48fa31f9c3e847bf8fce1efa3c1c7e70f0520ce41a8832904720d44114819906a2062403c835100d1e0641a878090872154421483d90aa20f23edc7db10a5211e3ed8846905b1f6c41648138fb6204a3f7c7db0fdd20ae4158850908b20ac4224829909e20a23c5c84f0f15006e435801a8fd721ac3f546e790f21b9a43ac8770dcd21be43786e690e721d4373472790e61b9a00dc72700351c8e391801aa21f0e2c0e982f3075d3fc60358ff0a01b0474034900ca0c701cc831505b8d6a416a7d5c0951f553e8604a8fa08933025c24c40bb812202ea05bc091016d179e35b85e69ebf01cc7af427580e609d213ec07304f909e6039827884ef01cc13b427b80e609ea155c09505553d8e04a8f6282c701c40b140b5812202d2059c091016502e604880b88bcb1adc2f245e98d6e17a22f5c6b70bd506260498188830f024c0c3418d812606327a6c0731e991e7e3cf829ea21b196437e4f5980e23d627fec0711ff9442e2e180388e7f1cfc42c87b1064106f603881df02c506ee0de86fb0375442617680fb07a20c6a857c07103be42ba7ffc04f00e23ffa7acc04f1eb1441e2d291058a1a1582881d0290fb320ac3ec47958dda1bec1fd44018f2a21643ea43f988021bbc1fc48058fb62012880c7470edf21a43b750ff811203c415c8047013943f6082832ca1f7024c0f490eaa1f30bfc19550f783be03a23abc22504a5032e0658757109e20a42c747a18f420a8a87ac0531f3943ce27a8622a1e31d5c06550ef809e01bc7ff4f8380a63e0a876c11309d203a2875c11321d313ac07440878052008c04350e78e620282857c16300423d623b2c30306591d5603380cb00ce1d5442c8765215e0542872c3d1040d438e3808ae2a1c3023480c47f581961d5442c87f52175437e3f8873aa0e7019c047872f217d0836839820ca1bb102c2425015a02a032a7f8c2f11fe1436e08990d6a1b31fcc3ffc86b0ffd435e04a82fd01d11d4603380cb0ea221a439d8081000e095a86ac10f0425434e06587510eaa21a442c873b0fea01fc0048436a1a301cc17f80e8a193074c04590c8a19f0354866c0e70655432e1a68798a1930474863c34d2031431624d84fea1870d2c1e650c1807a02823acc0cb0eb220ac428866aa15703dc26d90aaa17f134c033902a8873019c21c50b9a172032a85ec80909fd42ee033843ca173)) (q (ReplayFast.packedGroup 6 0x24b604b80930afa157a492c02f04e9232e93985ac8e531ca44a048af9032145a449c091005a007c049814503851ca646588930e5222bc49285650ade159c961892c924b4b840f986af0dbe025c04892fd106616bc27d8f5310ba21243258651124a23e62bf84ca915f0e1439486bf0d5e1b7c0488095115e15bc4558fbd10ba1edc424905b057e0adc7454893912623e446586af0ae61b7c981864f25094c0e04b80952603459c4a248938ae6232c35786df25fe224c35f8fbd10ba2124327894491ff197c382489391fe486409b8892a5ff025c04a9166a5fb1abc36f886510ea3d4c47f52fb9d4e3a8c0ca8e709d2f12b424e8e96a5f321743db8f94a5ef4bcc1a252f5a0b64bce3df88671f794bc6048809505c20b6c32d92d6a5d720f43dd48fd866604d41a248cf86660d12394c6df11fe233c47e889325d6486447c447f90563f3223ec47d08fe1ca21e3c6af07520f1a7c4cf8920b54bbe42e92ed8f6e416a90cc56f0d5e21d439388192431249604b80950c9e2492975c13911f14ba62858518a5cf1464972c34525c71efc40d52e1812200b400f8093028a06ea96fc71f0e3117e62fc86aaa5bb0e54048801f012a00bc7c992dba3b20b8a96cc873107a174a8f1c4db23c54b5e00f802f04a54b561a992d38e6e1b4a492d16712494b4628685990ac54b3e36f8848a5971afc9654fb39f662202966d1a905a60caa95cc7bf25714b2e1a992c99f7a1cde39b886691ff025c04a864f11fd4b1e19a8fbea58b161c2a352c3812e024c88252c1807a01fc83f886e91ff459c47f52bf81b20334195523ba476145a95ec6af0da6217495dc83910921a242ea52b990ce1b4a95bc305045a09da95ad09f25673fe40a852b185fe4aa2957c05b016d4ab611982350d554aae04682e91f994aa61128276a54f136c205843f21b21212391c06b043a1c8a193c10f07e20c9a952c4df081617d421f52a38bea10f2950c2911e3d4a7e17b81db206d4a760f38186a5371b04382529983c203a294bc10f252b078c074529385fa0caa948c2fd05864a3e11382aaa51b0784180928b87ca0f0a43dc87b10b54a262858546a50f128424e8e74a50b41847a951cda39a10da941c6490caa1262940c111020639ea8efc4d506af477c21e434f869e1a1c1ab513787c244da93fc03d0942027a93ec543090149ee02e8144a4f31d1c04e527786020f0a93ad0ad09fd49ce4198874a4e3025418380e8a4df1954321526d9ee239e2935c30b04e949a608c811d1cc9499e2608506a4cb04b43e3526380361cf2800c0692001498603085e104a5497e0308038a4bb0c941ca865d01520b8292dc2e9043e0abc14f525989c617bc21f501f8396407c0ab525783ce0c1c1e1525585aa0cbe08280b686530cbc0698328a4a73ebc3f0525187fa06cc37e524f87523d4c7ab8fc4a49b15fc05881c4a4972f14924ca8d0c5a2ef2923c301079949161308f12a48716cc2ea48839066220a0a4c121030d050e0a48021028549061848fa0a47f041c283523d86661efc1a1523b903221d291cc587246f159c2d65235902a20e42e9868f0a2d48ce368853ea4631b441bb522f86660e941a9522d8b061572915c5b70c8148a62bd848f0ab5489e3c08874a44b161c2a45223903221947de52218d763ef290fc42b099d487642e8fbca43720bc41888152433217c28c86851f79485690a8344a42f16ec2dc8038a3ff15cc8ff52158d0e3ef2909c4fb0b55484628c8517026610740e284cf03e613ec2d7520f8a1a15728fbc56923ed483683383d4a4171b2438c5209a0821dea903c6e70d023ef2902c5990e31480e19a8392a40341847de51ff811602248fec201034147ee41091f990be3ef28fbc50b0a9541661839058a3eb1b2438e51f380d61fe48198ff5206e004413351f18122040c07451ef804209328f6c57f1f5a0e5c074809103811e1e2bd8560840f081c3c3809ca3d7016c05a51e987160eca8f3c05d04a547963a487f2a3c7102c8f0c43f23bf437c04051dd83c604448744f5d80d23d747c78158a3b7066c04e43af85da0f441d751d98d6e094a8ebc04301ee0a4404051d58b7a19028e9c0f123a31294024909aa39f010c21f91cda1be01fa027c04f0169472e09381bc8b2f165c8e4c50d0ab5471e0f28127030d471632e84cca38703542de9152a383075c1a68150a37f04840ee81a7030d46f60798049095a02828b3c65322cd46ee0c3818b025e156a88bc2af222d46e639d8080a36f077c1f28216a36b034419551b382260caa885c041010118462e2910a8c17182c30886aaa36306c402b8148a35f1fec21b472d811a0bcc39647a1811a0bcc1c587a0a35b3fdc1334975871625d28d5c30107be46728d3c1b7234e46a61fb83ef0df9469e196832f01ce02c4283512f85aa44ba8d2c301021e0f9419351a38a1615128d0c21d214a467e7fb8264a06340c4134519d82260cb28cdc4d71069466603881eb01d1465e1f586fca32b00f4256807f232741fc04f51918caa191a8c7cff3231b00847c0518b8b6e17928c4c1eb06020f7c1af83c2a30f0c0c19550f780e243da8c2c3e523070c0483651818e3e1c5a8bfc1ef078545f61c581d302f545ee1ef8301065945e618081ef21d53e160f78f84a2ef19f48bac5bd0c8d45ce2038436a2e3195c17147878e921e1a8b7c26722db) (q (ReplayFast.packedGroup 6 0x3e48ef4f5d83b23d728f4c2f323d1509e26c9080a09b03e482651b7821e46da9d3c047274d4ece03593b2a84b0bfc9a352418df24902995c1d526554c1e2bd9306a4cf041c93352a389c64a8a8aec0f322b9476e02291daa44b159c912519581e6465214ec2f3053940ee07e903aa05b03ec816542389be1212a10c4db205540960ed90249f930bd47e44879807a21e29f6c06127d93bf62698efca7cb07a49f2541f83d24f229d8c04527614de62bf9378a83b0c0c7bf53058cae4c1287cc10b21f1506e1d28852a25f041c897518f8216463a437c0ed10dd505638f9414a457194c915455583d215529efc5fd27bd3e861838fa08373015c0dc4f63860a3d8aa0cc5f50e493bfe045808d2405396627c830901d1391672c8e45050a3bfa72cc27f05023962a0bc22504e950561dc9330a8270bfc13d54118066008412950d3a1a6000c00991cca3031b248c0540f844a09e2a06c8352817004c21b5409a3c209a2a03c6a70c3d50162db86530bcd4a0e9418642a80705a4865540181ee1c929ffc6a906f14ff67fc807ea7f7101c21d53f9855e4422392d1e10e494fde27c81ef0e26169298fc221263d4fd62cc920ea7e701740a353f18d9e16d430c53ef82160cb22aac12f0aa9013e080804ea7db0b0c2f093eb844e09427eac56d1fa94fa62e080389fc71aec7f187029dfb102424e84809deb3bd41428efca7cf01342e78422a7cb13c42ab85a4a7c7049c7f944198caa170c246864086e3025c038837106d23f6c355841900714f863668618a7bf1a7c34c86a51fb64f7617f8276a7b7101c26a91bd0e964f668198436a7af19342e953d58d7a16cc98786d2a7a716cc31386d310ba20e434a86e10ba54cf62fa933c8f1f15fc0e242478e961e3c12353c3a7861b629e8c1a901694f3e2b4850b0a2d4f0e42e85690a164f0a9e6c7031eae3ef29e5c7330db14f262ab8188a78f1a6c34b853ea783072c9e053c58696495a103c0ef040d4f0e40a8516a78303ec80053bf8d520df29dec1cb2777046482353b983b2411a0dac1b50df94ede2bd84caa76b1d2404e4efd85023bf288dc11922354ec60cd93b081670b2c05953b3811a088400d53b181de027a880c04b22014ebe03a80730d9a187a9d6c34b02ad4eae1a68870a7531b3429f53a7857202829d2c58f105a1daa9d1c7f30ffe120a9d0d315232f0fcc8cb539f80ea01c4352869f0a7d4e763df8348a7371b4c7e88344a73303dc14282eb272f20d4800873b000a01f29cac3f123394e4e11082568f230bc43c851a1850246829c8c87b20b94e3e15c8738a5734ae4467538d8cde1c5a9c5c56925d14bce9798f94a7131a1c1a2538790ba1edc46753858fee40cc7c69037001e411a72dc5b50bcd394e72d8e52a707155c3e350cb85ee432a310c7b706911876310869f0c394e060e58e62a6ff1d840a8537d8d761c0a9bdc48f0c814de632e80b1099d3f4e1d18fd2a6ef102c240500383a2400a9bac85d26e71edc1a153718486416a97cd2f90db14dbe06e80cf042e4d7a3dcc7b91f29478600c800723c14db621187eb0e7925063278940a6bf01c4037935ea6d71cec3f88436a3cb479404f53698cb63e4a9b3c25326cb196c37e5363827214728e7d0a50e76098c41a44bf866612fa786c407239d393e03a807300de393c77acef505163c329b0d2eb06854d4e851831c911b22349a98890a6bf3b1c9af8e2900e201bc718c1651c614d7e0388ec700de38ea763cec702d205ac7504ec79d4e059c76350c1a18209b29aec57b22494d6e10b839704254d661e987e51109396e13f8e5aa49b0e6492653578f6e0d129aacfaf10614d4e13088a0a62b037c067832ca6274c4c98a48c9847e090c46453519212234409c8894a69f15f437e4eab80e601bc7558ea5051238829a6d2e31f294d2e14282811df545b68b68256a69301cc03883b906e54b6e37a92daa68f3e040118274a68b1d043fb8437001201fa9a1c63d0c7e18621d7c1cd075d4cce7fc81568e4b1c94133510181e607540cc854322ba440499953418afa071299fc21d267b0be4133513f89fa44fc406533b8b7a192299cc60925514cde25d9335881e1262999c11b033205f2998c6cb0e2d4cbe17780f1206d15562aa87c6a65b3f6c13a532b8a8605fa84ec1d121394ca603481d91f994c9e08181a901654c9628784190d554c8e06780cd081e017c01c53218aae3dd298fc2f104d94c7602f8432829306b40a4531b83ae0562848c1d1023a064c0b290908f530a7c3d487db0ccd4c6623f8666a62f483436c4a3f82421f1a4fbc9f7262e259c09c8a3ea62f04d409d89bc93ef26344fb813717414c5644488990276223a989d313115204e44565313826e04d446b531180e609dc01780e8a61f217441c85d2a61b1b1c38a530b8da21aaa973c6850d0e4b9a96fc6cb07724b7a984c1e124e149062db916724821902983c48f099949ce2da9272a60b16dc1528642a6071bb4375848909954c062b385870a894bf61cc865d01620b828bac427085e00e27c4c3a507a9252e04b809522e9240635a8f88918b025c04a88c522ce18ca462d2c301b200bc13a8385120223144a582611e3d4b0e04b809512a623143169300a50b16d48d6c4490c3d3b468d68080922b3b44785834d1e551ca63948914a4e718c42f247298e52254a4a0c2410bb1) (ReplayFast.packedGroup 6 0x1aac2df93e8ab0703f48aa487b8d7621ea561c56f158556063168ae6aaff18b453d55738d62193cab9557da0d613f2abdc6a727c155e63f38746aaef537c42e55758b421c52ab9c245240d55c63168a94aadf189c3168ad4a43b1afc90e556daa2603a267bccf719b955ae55c856b159d532612294c8aad315bc5d24cd38ade159c669556782e206fa891c05d22455326a648af8aacb04e4a39c7271f7e205ca3955638ade2ccaaa1c56f2a8555862b785671999557e1208972aabb090c53b555ba4a60d12a46c50329190b7e03a82dea8fb107c9e7947d0bb155660df81c12aaf015c0a255558bca018412655539f7a3d5c382555186124602aa7c0e50a0d5536287949eaa97143c221841aa85b1abca1655498a1e1aaaaa3c821102e4f3a972c13925ca4e2aaa2d1750bc9550e2b38cceaa7f54fc66c55418ae215bc5c6553f8aea32eaa9ec571194d54ee27d85830b5554e62da9530aa6f04e49c551ad8d9a46b2a9ad3e12a670c3413a45e98b6a17a2a98c44927c154be2a394db8b061c62665d4db1995488e35f9223279d3e9e7d38fbc9997332c2b88567193d332e650856b1995481e90387bf06861a343439200a58b142c96255198d6a54627a8c517103620643df88651ea1300635f86bd1801510e2bf8659015a510aa96d3cf175d54ae19986bf06a154a62b7856919e9549e18c83d2aa4b15bc28e4cd18ace3342a91c6bb0d7e1af460f55218d5e2122a8fc62b178550ae357942aaa3b024c04881c29f7f1ad47df551b837e070c0818216a40f219c90355198db2217ca38868d0e4d545e3758716aa2b1a142a5551384220ffa9acd3590e09544611f8342a8f31964a3c550f82e2152aa86c23f2971538636e94e0a88f511c340868d25ed542e82e93739ec221743489372a6c31a1c9b05469a8d21b62a84c1fd033d541e9759242a87715cca1d55038c9e540aa82c245048629caa81c24524795406122824314f153fe42f94aa975753fc4fa856d175553fe2b3857313e5511e3579446a9fb1abc9004a239446159c51246d58d5e1b5282fd05f1f7953ee2b88a4ea88f52a43938687288d25b6101896ca9f308fc56954f7866651c2a7ad4f5146e15c452954f58af215cc65e54f1874a3d4ca4b885b0b4e3d544294a33a9e215c42b98a32943f15c42b98a1ea9e715e44ed54f1996e15e452654ef84023e224f7c9ef172215e44fa49ef8ae215cc4f7523d8d6a48f25fdcbfb0ace2ff2599cb310ace2ccaa76c6b5109153aea7585670ada28f2a75cccb0ae628ea399c7330da5530618894c0915f193c424483f915e20fa536c245048629b2a72c57729c93f5e2bf8fd6995f15a42ba8cae971f15a42ba8b8ea9d320ac3fc521982764862a73c1390a313e2e122841f1f1553962b4856f1491538e35e94a8a9c3142c91d521d86661a5490e54df883e48d2a6ec5690ade2eaaa6dc5690aea15bc6564cf78ad215bc67b54d9827251d2a6bc29b05c553562bb94b6a9a704dc4c954d18d2e1a6430c54cf847e2b1aa12c10b28495336972851ca99721143fc54c9848629eaa63c56f140d415e2d986bd20ad2d9635e8b64a98b1b6c35d94a8a4771acc91d54c3848a4dd69ba8f52a98307cc1eb54bf840207ec4c554bd8d8a1ac431386d4a9571af4a5540bb80b202eaa5dc24529730ccc1a1539da73a1b9a91ed23d0dcd201e27980e88967026c43a8807096552de09d9474945b52dca5c8a2d0ae228f2a5cc5730af23282a5bc5750ade15dc51840b580b202d2a5ac201082552ce1d28412a9630c4416e5475a5ce51d2a57c50d246552b60b8920ea957189c369542fa85e146aa54c6b5240120ee41d85d4a6eb0ccc9ba54a78b6a529636686aaa9473e541a2833317a95286a348fbc9fa33f4436c549f8d921aaaa4ec7cd23f31aec8fc549b8d5e1ac45df5499873e5122a4bc3a5289152563e5949382e2480aa48c035004a0512908d2110db1523e1998346a91b14140745085a10a3ef236bc1390dad522e36183a50e0952260998171038548462bf885d10ca20544199210a90f04440e054858e3e1c52a41c6cd0c4550cea19915e9f833f048af54818dbe4b1e35a92c6a8ff0e8c82e8fb522bd51f640c883ea8f71b1c31151fb8d7647eca334fc39f861c12a3cc42b24e551de0f28127031151d67de943190ba1edc40a9430a8e71a4c28c5471a6ea1b62a37c85d0db14e26424872710ba3ebc9c486d2a8db04ec09c896ea8d7058c29f54698c422172a33c50b26013ede28593010d763edaa32c5110d55518e91a885ca8c3057ca2fc511026151762c39390a8b701841295459a4a60f5aa2bc0ff22a9515601282529f6f3edc36954538d2e1bf2a28c32505c9513e07182169f4b3e9436c544da4063f0482d487b90f63ef2a25c42d099d4e1e9c38f52a89348347a944318862092c2f554479f5e0d12a22c6af0d662e9aa21c431099d407e034901e92cb04e409d8964a8830e8c434543f8db6212442e905ca87b0bf41964ebf90ba1b4a75ecebd1d4e16a475f543b8402067aa1cc20312b550de23884590c3950d66cc8e190b523852a19d0770e0950c628c942f8d260d12a16c6db0d764802a15d0610db150a635d86bf16d544fe07c913ea49f1b0c927472d83a61cb23d0c1d30f414f5631393d4a5b71bc496d534581f24d12997c089265d4a7e035929ea3bf)))) (q (q (ReplayFast.packedGroup 6 0x6dc0da500583c2401285cc067217122d604a809105b622d29f3c49d27cd596e0ec93baa1d3043403781ef21d1596604a830501d1595e26d9655881610dab29c3e907ba1bf2b28c1d902b13a7e0b581691d3d593e2db86429daf3b5c3ef54dba9b616b2b26c3b90709592e1ce94daac9303dc04056479066160c2d6472385021c8ab22c5eb1139590e3a0807eac8315bca3a563f89b208148aa529b873e3b0a922c5711091417e07f83d69db311ec3204ed78f963b0a766c13b119d3b0e19a838e929b0cec1a849378cbe4f32488c17110c1239603a807300e23b6476685f51dad23462b7905e916f1b2436686d1116e25344778931004e007445281450272240c4ab80df01ba01d40398917079a3e541d487b51d6a3b0c7aa85f5253522de36486cd0da2037c06e80731222233447888e5079a23441d488b7070a4912488c93f0da2244447b856f29b22242488c6b91f7a21743e587b72c7e244449b885d102a24bca9b88a29223149c364857d241e05c44888f9510c224cc09c88a6ac7f4c4c467563d8d9201d4038850d0b3214fab1dc07300e246e6353869f06f11c8e02087232371498e9318080a5930ccc9648354ac730cec1cf8350ac1b01d403980710d9e583c353837cab3b1854ae3534589aa4d128f4c1d323d14ef60b293bca9d702c4ace54e5a9ca53aa218c65d08614e9e07893a6a60f195498351db81de476aad0c57d2b41526e32d960ca7a71b6c62a53858d6a526a8e7c06b239d11f6047847c9ff70bec7fd52518d624f4a80dc069203547361cb9250a34f041c8d344c980d24e12263c4c90dee131a0a9c169268a3e340a98017000a4732a2cd4591f2922be35888aea5771ac495d5637864a0c8c07456358ad61c9ab19c1fb0a3158c6363867b0e2d58be09d8f94ac5b044482a562b9faa58a67d88f94a41b48343695627866a3ee609a92f68a3315b428581370a323ee47ea562586064a5ab11c3bd077603a2aadd55b2bb9588610085730b59587e2c38852a8a30294a28561d8c863d8c311561b8126025c2b0561982be0de2b0bd5c92b9d585635086a3026158462be9610a9c315a4a704e2f82d6059471756138c261aaa4cac3a313295846acc85610b2e07a4074560f8d9e187ab06c5bb0492179aa27c0d3289d582e0ee87c6ac1307140e0812124f5581e19f87c6abbf577c64e554983c206eaaa3c6d12a913f0e2b88a829d8f551ca334b8f87463f0c82d4b8d971e2e742b58b8c9c77160c7e24e319d8e38ec7188e28ac0b0cd458f5603855e0f4ab00c6df16f9315636e86df18a951963669464abff0784ae88216abfb1bbc0e24cbd8746549a654ccbd19b615c46544cbd8ade15d465e55eb812e57aa566c56f159957ee1d283a315f52c7e1d1838e963b2c742b78b1eabf315bc2d755f787120dd2afac39f16d557ceae4930aab43060cad0530b8a1a4c2a883d1070abd57c617e83030c8557362db85e72b9a01842f2515d80924572aaac6a704525552af7c1e5024e058aaf6c1e70f8d47be01991eeabd7103c01c55e98d5e50faaf3c00f1069579620b84988e0716dc38154458d6a5112af1c30b04ed5786361922eabbf31ac1cf8c24abbb0e8c1ea55db892e48aaaecc1810ab9575e02091deab8b1b3cae486aaab5756acae2534b807e01fa72ace551c824d2c77955d5847e0a4a67bc23f20b5334e6698cf6aba70de409586aaaba3034c06883c8ab9f1b44a3255cd8b6e191c84485e6a4031abca919200ab930cf4ae4435b86b61aaaae5c52f0a461aaaae0c50d2b313956ae08e548e071c0c32155c9867e00e2ae3c30d04ed554e35d9552a79b1aec9e6539980d64e62acfd59f2a35571661983a917d5570e0c18560ab830a2c13f8e4aab7f398479982851e3d56f68ba95bb8da2144419f86aaab73160c7f155b7816223e2adac6d10d520dd2ad9c3a3071956c61cf89aa9cab3c2c9a58e54ab5f0d0420850d380da434aad6c05f028930a661483a917c156ae1d283a317b556a62be81810ac1569e0b092328e130e8c1c690770e1156963e28880ab47048c09286aaa43f15fc90f559bab363c2c1448e54ab3f078c0df559d8afe4712accc57d0ab5565e287841aab2b416c1d18fc0aa7f0cd41998bd297bb4bbc82e47038cae16dc38185e704921794030864707321adc5ee9594aa7b54fc2b7953cab2b103c27980970732126499b857f25fa0c0c19680cf021e00e4926812103811c0e32b959d0cae178493985b70cae191c279867d0b6e195c32384f30cbe0e6435b83030e062f762be95948e07195c97e85b70c8e11ec24c8035082e2f742db86250d6e1c0a7dbc2210f411c0e11c8fb72b2e34746858cff18ce34642c3905b0d821c0aacbd47106624c2a7dbd59f17892f7612486250d6e0d0435586b90472565c5ee8c212b3252e25eec6d310ba1edc82d94b917a62f445ee8fb7179d568628a855cab3f2de45e38b8707462152acec39905c60b740528764897f0e7c25f559b850e0a4472555998f6a1efc7aa88670da6308468e948b1931565e5e28b79178e0f1c5b347038f6a1efc7aa88670e061b4c68e55958e421bf2ac9c3030e2d56463168a76ab1f1b3430d558d8d761afc611558b8c4e2f0aa85c2452a1556261c48372ab0f034c06883caab0b0c041e553e9874a0f4a559c62d1565301e2b48c06a6c34d842ea45bf8d9a) (ReplayFast.packedGroup 6 0xbe403585f51f92138c203834b215e399c738918f1ce611d421f97091cf531e62fa840709c610fa2ffc3991f5517e62ff85f8985b0e6405281c4983f193c3268b2e97cf325c97d4be598f20e8c6224bd797ce31941cf8c1e964b306c649839f18c12c365868be5075230b2586c3a507462f52295cbe7074a0e8c5eb45218a56148435549b5936a2bf458683a9164926d6afd8b0b073e2c6a29bc5310a6e3f6a4cec9952b6226d24cac9951339577ead595deae7b3d4c60d573b9b5e36a42568d48a08b03d482249c39c8e270ab9cc53d0d555cdeae49230abb315f4aec57358afe1312762d7351d8a129473d5735895a127473c573387160a8ab98c40724b11d5e35b8756ae5f407414e572d80c210ca960c0ed25815cae1c48d50ae53015c0a356e580b61adcb72572780be051ab72c40f2dc959a624e9668ae4b0be41448750ae470e246b1472388161c8a6e5cdcb0be217cc7064dcb9b9617bc6e0515585e64552b90d2b725620b8ab8fc4e520215c761c48d32ab7f400426494d3802e10da778ce411e0a3c7c1408e609c833bc414482831c813bc6779828f1c953926b8286aa92d325a4520813913f1265eacd95be932b26544cb4e47a8da534c4ff4b0396c22c0c1228c0e97a70e8c1d28bd29c7f04b40c34e3d9c8e39247788e3d1c8e39247788e3e980b3014625839f18fd2a065408a6d155d3926723828d051e0a0c7244e3d850e38f2b8dc2011fa95b1609d96c49f6b3d4c7da8f4eae3304d4a2357178d763f7ab8ac33525c9441e06d80d7012e024c88357138cae252a7b5c65d1ed54cee04b8095267552d62b994b4ae23059c75c555b866a556a75ac1671d693bc61448291051e3bc2a03c6a3280d5c3e73485cf1ce95c360ca8208ae1740cc21f57098ff65a92b60c6c70b7a5b02b83c43308f15c1601b803506815c0e32c85e4ae035c0450b856f14255c062b9857718855bfe01a85130f0e3a7c2ad56fd98ee15cc51056fb948a15bc52956f98dca5ae631696b8aadb0e64ab64c4dadf231342b98a14adf315b42b38a169447288c2b9856d190144b62cc912cadef0e8c76b95dcadeb122432056f38c4e273ab78d58b17795416b3996d2a5b700bc04a801f01224b6c39454f981f203dc6ee415582320552111c21d04460d0a134c21d050209a25d9ca87176609045794b45aa0a53e45a256ef8d220d0ab76c6b70c6555b6b1b956cadd7437cb2b5061a0c252aab5fc64f2d7d5ba686f8082adcf1fc43f456e5897610cab71c0f32cae12848f256e1821e0b92b6fc0f9213d5b761139660a41b1afc9065665acca341ab6dcce10c4e3392b6cc4492daf1adcb4d56d58d9e0df2b69c44929055b4636186db07523f7ab67c6570b7a190ab66c24317b95b2e96f962528295b262de96c78cde190aa58c39f1e9e0f4c14d94b0ad8b15dc7df56c386164cb2b5fc24526c148d691a8ebe8c471aac3118fdb2d7d5b063378618ad7f0c2c1b28274ad7b05d443456bb806e09d2b5cc24326c15ade3379414ad6b196c2f356b38212084ab0bd6170071589627c9624ad631b242d18718ad5f0ea435f862b129a1cdc82e4f1189f213c48ea4ef78d8e19bc30d4e538a1a57924a6c2611299391e77b8e531c8d3bde77b828505023c0277bcef705163c42719c0671c650cde19b83449c6701a40368e32841716a4105502787a20bb481356ad8a464cb2b55c6f70df207028f3c22523cd0c6eb41828b0635542e35d864f2a154df62c3937c9db71bdc37d82e09d070ea419d838c992f325c76d8e82824b0484092855ca14f0254184962c9dc307240e781cd1dc1325e0cd8e82985f17cc17b90a697cf325c61783a917cd50662719418ad530fc43b2536d80861024252936d2d4f03b404056a5839a03f43ad4f33ad4a3c14799827f1e3d5a96b52828d05063c2ab52cefb050e3bcab51c71f2c461c62b50c6b30aee2122742d1650cf93a0e74281931d053b6e0cc8edaad375a74b4d8ae4ad3f2b74547824514f12efe11f8241177d5a76b4e969f15b52ba65748b63047e2c12574c24304822ba2b4fc62715c15a76315862d1a215a6e68a86291a31091e02382b9048e4e9a492c92501d15a0e0209682ad330a440425697808201fab4ac27b04ee0d8c7ed5693807a0272b48c62d13b95a3e08e817cad1b0e5c0e0568ba55a0aaab44c4f10aae4cd2b43c54109e24cd2851d2ad1f550c6e851831aad0b17f43555683851601f2b40c2f7106959fe20584db087d59f601e807eacf70cec1c74e9f83d2061a717ce9f1c5e389a74ec4d909c63a723cfce6f1cd21e7c73655af806e00d4ad7420d839659e41068150acf305947385677811a0ba41578fee8fdf1fbc3a7567580a6094c126865b0bc959ce116830504e959c6a0b805301a63e02028c0510289211e2f8933f0f36211c317566fa3e610fc009801904ad25be4b78c8d136a07f4515496f92de29540fd89ca92df080c100896ea9d353a4333566d89ca13642d5564f8ca6593a1aac06900d60d52b35c48f0f0d4dce186827aa6c34dcc3419360a6e74dcc369535381ee4d4c040521d8d6a4872b34c4d309fd4af62b988ca90771ac495e86830d0220eab33c4f10931599662b83a9181d598e24b855aa87f1abc2bc943eacc30184af5523f897248fab2fc5992b8159762fa85f11e81500617594009f671b0c7d98852836b)) (q (ReplayFast.packedGroup 6 0x1c04af38e6f0522440c816834b0f62505c82497c7ad0639a2af3ce1d01ea07c473281e91cfa1394be08e73038e038c06e80d700ce3514be3828f1cd239c411294172f864ac41a5836306b239dc30786ab025e104473a909f256a579c39d57c79cfa1394be3834b1fce39a480897c9ace6023473657c79ce639f407a81c720521f647fd510381ea0f44148910307615f16071861525515f0e07a81c701a2038c27090d305da0bcc7378e6d2f7f0b0c19541f1af82071c70e808b03e239dc2f784e30e561d5414782251cd107c60f9814b02e207c46a28537023a5f040718e1d0eaa136473d97bf038e038c70e941706964ad42288e748eab047404581c701c61d52be0c0e501a2038c06e8e1d017e0bd417d82ef1cda39cc737822d261207ac0f38e671cc639940b492912f7f39a4020828f22225ef61a58274ae130be414484d109ea13a4277866b1cfa39ec73c80f92e12163428057bb81f242e2b8fc1e103de399cb8f8e7caf7308bc2e08d452f72148473b57b98c5e399c1168e6d1d020bd404685c11a8a10d427193e10c0e11d47ed8e7b0a3e03f473e81cf2f455ede2a99282ae7f0bd474082e91cde5cfcbca576baed617b49b9576b817e5edc7378fe72ed639a2bdbc2e92f615d5e96197b51ce65edcbab8e6caf6b0bb417d97b4af6f0ba417a97b59cde3a0408984ed21a1502614485f328115ece2f690baaf6359cc73657af89e239f23f5c10b05fe09dc3f58f80aef31fdc7c681568fd71b3c731862f1cce5e7c73f803b00a60154b878e7106ba39cc2398e751cfe39ec3178e6701fa01a408584611cee135420397790fe640cc3f59781084639b49a18ec4af5b0bfc958827b2efe39a2bd5d769051e39a473883611fcd5ea626984090905211600781508c5f18bc2308e7708ee39fc7c18e69108a5d862398e7a908f39ac23b8e7f02125d8474097a91cde43d47c08e6900aa0a0cb878846aec339acbb08e6f2f5311dc73f82870c5f11dc73f84731f0639ec2308e690c5e39dabb0c30302124f9c196462f8c5e5d82955ce8109b203fc2f682e70a5a398c03481d72f4e39ac1828e6d255620ac33587012e495e9e0eb8069069a430481b90192096005413650c1801e004486057a586165d2c73557a38bda112473b806d21515e8617382ff060239ac7398221069a09b43b3909caf3f072c0e697759cc60dac739573f811a185473b806d0c0639fc07580d501a2034c066973f1c3a043408497871cf6399c73784d505d20abc14697750e715cfe3018e7f01d6010414780810e761d0cb9f87b31cde5e7617482af06395cfe0898e7b2e7e135426c8e770c2a3a02b9fc1131cf601042f6973f23be39dab9fc10f1cce03ac033808d0c2a3a0417a9011106a398c0e7973eaf33044c73d84d509ae5cfc73b4ff79fee0202bcac10b1c3a043c73381131cf603ac06997951cd65e64bcb8276af373fe484c579981d6042c70e81131cf6043c73397951cd6034cbcd8e772f3209dabcdc10f1cce042c70e81131cf603ac0a9579981d6042c70e81131cf6043c73397952eca39aabcbcd4509aa135c73b85371cf95e56046816903960bc414091a12022432c1a584d709b239c47398e7d1d020f7c8a5579382d25e460b18e62a23f0ba4157911f0635472e0ec81d5039e398c73291cb1ccd5e3e3f897551ebe3d3473b85ed08793de626b8f78af1b116473d578b9ce2403c734578988ee39fabc3c06f021603a2bc2c191030d5e0e0e682ed10695e0604682f3206d436e17582f11cde436c736577f8502497e73883611cd51046208925eaefb075cbbdce7106c2398abbcc43f24b217b42f98e811cd6021cae3577781fe2034b345775839e072cba78e7caee739bc14580ff05de4adc18e9771855e39b2bb7c10925023874145976d80825da2bb5c28f0082478abb3c3df1ce15cbe17981870ea65cbc73257659a8a08c41178520a1d313848748e7caebf41b49f3c3f11ce118be20384d5086e173c02684070fe61fac9f3862f1cf12116147828d1c3a5d9c737462f8ff61d143fc88452ed23874bb2976709e639bcbaf862eaed303e4040575f8bde3a042f98e6b061a01cc3fd874520664b0c26a806d01fe475cbaf8e1d021203a40e381e1206e0bb473954cba99610fabb3ce712eca0c0c0848f7caecb3a04ad88e6f210f421c738576381fe1402bb0c46d1ce95d7e0478e79011a39b4ad8863d1d012136ba58e6b044a03fc42690331056138c036975b0bda4adc9548e6d06164aac73981d71cc609e4baec3611ce15d6e271843ca997532c3175759a82e39a23d4c2f50f515d5eb39975586ba39c29c9c08d27255d4e1a597519cda495c732574f8a52398aba3c2f909c617d4ba69747109a199aba6c287050a39fc70e974b08ea39eaba5d5b11cfe5d0c23b8e1cae93463c40657478bea138c819904b2e8b10fc00c933cae8703fc17c8285283121ae13f82af10d543a626d84d51cf239ec04b90e8a2d345a4ba0c4e309ca39dcb92c5251cf93b462f88ed12e495cfe29c8e7c9da3000c0088ed0ae13023c2698750a707049c9c155fb851639a2ad8c2ef0bde1354a74843ca5f720ac333518fa06610f264bcc971cce06f4857c127214339940ea8e9d8a5239f264bc1c92bde3992649cc931cfe0a0c87a8e68992711bc73a846308ea39dc74e85f5080e42842378e75011a) (q (ReplayFast.packedGroup 6 0x39fc3e98e770bde25d23e9c087064e038cbb282770fd61b3c3078e6f1ce23a04177862f1cce0d2c11781c71a8a0d741ac8e730d560f4481687ad0fa60ec438085311cf91d56baa8e728bd35d94118c60904ed07c61938e811cc6387413581f104610c9e731822f01a2038c3aa827704ea17a4ace85ed0c060d2c73b89751c3a05a47338e7103ba078c0f08e6524d239f473983272ca125d673f8f8100a6015473a970f08e6101c73d84d529951d5606880231f021d540f88e628eab08941168e6d045e034473381dd03c239947398e7107165aa416d452189ae42e216dce6d1cd239bc16d82af14d50c9e3b1876b203a1fec290821b044a08b47348e6d053a0ab415783271cdd148613b959d0bda39dc270843c8463399c0f08e7303c639f40ee8e65045e038c11882750bd20d2c740900d09ca0bec3b487550fb203dc7fd42319cce078473981dd1cca08bc11689751cd907c670e822f01ea05a41188e810bd208941168e691cda010403e873b0e861d843d985211ce607c49fc92b48a43071c8b843eba4d2411a118ce1d02d203d411781c72e82407c1188003000a010480d8e6905de0bd473783afa52239b2118c169045e407c07a81c7046201f400792b2846309ac033822f038e03d480f91111fd6399417d81e71ce5021e071827501a2021a117c0d101c608c41d79347045e5dea118c22f1cc6034407182311c3a3e04011975d04e908c61178e6301c609ac7408e712d2e0d84a0b422f81c608bc1a58f7d1c3a0ebc13581691d02399cb4b81dd03c6089495492691cfa56742f68e772ca213849ca422f81a2038c13a8023044a08bc7c08e1d04d65a5c740422f81c609d411782311a8a14840718275075e18bc73396731cda02341128e6904f617b40e38e7727c2180c73f828d1ce239bc1f58e7b01fa135421e95bf0fee0bcc7c68e7322e3411c0f3926887d7038c13a9673044a467487c83eb22e14f8673b80e304ea0ebcb398e6d011a08c413d81c71d02138c17a93e10c5e399c23a8e7b01fa56fa7becf7d01a211dc138814b1cfe1fac737828d227a39a27bec0d101c6021c13b475989c63a021d7c1c701c638743ac92a904ee4adc13d8e692d2e39b41a5828b2efe3a0404682f51cde398c738973306ba46741d78e7b1cce5e5c07c81dd24d2406a3accf7d1cfe387403381c70bda180c3048e811cee138cb8f8e6303d607940f681df1ce6399473e8e6705f61c0404580f50eb15c7e7be8e7f0c063a043048e7709c65c7c70e80d101c609d41128e69051639bc19697339c3a39c41458e6f07e20f7c1d78e66ae3f39dc2f681c706965cca7bece1d01a2038c14782911cd239c4737941706c20d7473181f11efa399a2f4c0e304ee180c73f959d1cee09d41a585ed038e03442f4971f1cfa1384bae8e632e675de421e571f83da07bc0f18e6303e2399a2f4ce7f1f0211b402985e92e1e25dab4bce69051e0a2c95ace7f256a39ba9cac76b0ff610f28f4c8290fed09ae13591e91ccd09ae1358e7f01c635140b48e631ce24e54735836104f609d430385231fb54e56ba081691cc614b473b80f5038e019c0f58e7305f60794732808b206e40cc95151e9ae82038c0ef81dd03c2398c7328e7323d239c47358fe501ee03e473793951cf509ae73897410c4a197c071826b1cd647a4731836104ea09ec118852d27c109ae2f8828905f2071c1358e6303be399c07a8ed0a4db14b473b426b85f2071c0b48e6703ba078c0f08e651cfa39cc045834d04d640543cb80f70fae3fee7fd8e6ea3d305a47338e7100d2034407191e901ee49b28f4c1e11ce60bec0f18e7d0e0213940ee8e650116071c07190f10eb61f5c3ed866b0bda09ec95b834b23d239b2936cf7d1cdd407e32f834b01c609d4b39827b044a39b4734808d05ea407cb8f97b91c39407e1a596731cda0bd404680e304ea0894734823104f6197c0e3901f2eca39dc27195bf01fa39ec23a93e0a03f38740f890111cfe138c3048e76875f07c473f8e1d01ea39cc0e380e300ce0ebc1a594172ce609ec7348e6d0c12180c73b8e8109c65e048249696875f07c473f8e1d01ea39cc0718d45075e39a41458e6f256a3a0417d926d1cee182413b92b71cda14dc0468e7d09ca407a95ac0d101c6180c8c3832d256e0e548b8526d838e0bec27184c9203e0234814c0131cda10fc2f692b6875f07c473f8e1d01ea038c1129339255239dc2f686031d02138c78692611ce907c670e80f51ce6071c07180dd01ae35140f88e81075e40a41478e691ce20894a0b92b12f8a0d8c1ac834b0bda183473b86ab2f8639f40f48e6524d242dc95a876b1f1a39d43fd8741082201fc28a8009087210fc73d84db24d940a61d781f11d02387407a8e73038e038c033902906963f9c734804126e609d4b39807d0c2a086c736873b209239dc1799781209e138473e81e92e663992814ce1d01ea071c8148e6900825e6c03e502983e23a0470e80f51ce65f1473b97c3010a39f439d81e90ec21e7e85b8e64875f07c47408e1d01ea39cc0e380e501c639bc17683d10522579c1a5910320521bfc3ec87b3075e44241568f630cfa39b430a838b1cee1e7c73297c303d239f2af3ce1d052239cc1e882ed01ea505c734804106360abc7368f5f1e9a39dc2f6863d23c639e20f8ce1d01ea39cc0e380e32f8207c473281e91cfa) (ReplayFast.packedGroup 6 0x836106959d0eaa0cfc6a282fb05e63a04736863b2b9d567610682e7299700cc13a50db9eba398a802c60d2c25083673582eb1cde021c01682e7041a0bdc739802701d20bc473682f91d0200cc6a28fab0c760c94add83c2841b009c73590db1cf60bc473682eb1cde0bdc73982f91d0202fc1738117010e351427c8e7d29960f3480283c906960cfc73383cf07be18ec2d495d306de083473154cb85f219d474050db85f23a0404384ed21b5507638a869f0c814f8e17384d7010e4f8c1af8e650a5a39dca0e8e790a86595c3fb88290b2a1bfc1e6541d86be5074737838787be0e1aa0ec2ef05d23a04a01c63d1cd94f860ed8c9706be39ca9a3c8132ec53de60e78f788fb717c417c828904ce1e6c40987db2e11440e319969b1cfd1f5626c84e309be39ec73b8e79012e21da1d8c6ff1cce072c1a580eb019a39bc186808700ee05a408a8e7106ba39ccbda83d122060ec473f87d50c06412495497c68fd7075c8248069064e5e04736873b0fe2052c0078017106a0bdc1768e6b1cde1fac70e92b70bda185421c8e768fd708b495b96730c061faa95ac1d702d2460cbcd9269864e01fa8c1c1d700d20c9c0018009000a01040a88e690ed6408495887fb0bda10e473b86151d0245c626c82fb206d42d673981cd1cce043c85a513580d639b4046873b106a39c485ace73039a399c04383f1042d421e1429648a0ab39dc82a85ef2f11415673b840709aa10fc1b8d033101a40ea031ce751cee101c26a806d012e0c9c04384f1216a3a048438e6700c601bc085978721a2435c1808e6b1cda39cc2fa81cd2e165e02031c09709e242d474090871cce39dc73a84fb010e351470e847920aa17b42fa8e6b25620bfc86893df1cd2018c95b941304ee39b401980372f2a5edc1b88e62a0ab13541939054a16b39dc73a8303216a5d7c73350b5810e13c418197871c3a135419390b50bda415682a8f0ca16b135403683270c7a458c7368e73011a073417990372092427c82ac1692e9d40c627e849b1efa3dd27fdc4631cfd3df62a0858e9da30c3c085908c908b0c0c82a47f58f3640243fd873b087e002404146238c46076c0e78e731cce5d9c8c14623864e138c03682f5011a43c441a875b1f1a1cec3fd86230fea17d473592b1282639a41a5804101025eb473194d32ca11fd604682f509c601b419387f48c4701b4193875b0ff65eca150c2ff06560ab432f93df09aa10d46a284f10f3e39e485f87f30ff240743ff882b108a181c7688e6d05ea5084826866d05420eac0bb8e731cca15543114ed185fe0ab42788e79217e1fcc80e8845058e3c42422d2b704ee39b410d87a185ea0a7a3cfc5ed0f3e39ac17f832d06560e54b90865b0c651e7e23b8e1d0bda1354193806d010e17d474084f906063ddc8b186ff1ce61e7c86b80e91cda024c11087a11cc91e7e17b80711cc6075c1a68e71283a4c5473383cf02d20ec43ea87d7204221148784751899210da0f6cff5263d021e3cf8e7b010e135c73e81ed045f149473b4087810e08bc70e426b902640ea117c1ed02b7118473b408784d6399c3cf8e7b064e021c735815b0116000c0078e6503ca079c7318e7302d24ff48e0415b8f3e39ec193815b010e39ac0e38ed11cfe0a2411787509da307b4423c45f1ced09ae3cf8e7b064e056c0438e6b038e211c0ef81dd03c238747318e6524d239cc04582f7069a1d4480d82851ce209ac737941d1d010c9e07c80fd064d056e0f68e7702b6098e2308e1c82b73b440438e6b05ee098c12f8e731efa3fec0ad4ed183da39dc0438e6b038e117c2298e7f1cea0a2476880431d0242e43e9c08d011e1f4c7364ec5808639d20f6c0871cd63b1473181eb1ce60bdc0e381e51cca022c3cf8e7b03be399c07e81ed1cfa01ac26a90f1105240dc81985a901ca038c8188592a15340dc80fd033203d40c621e92a30dfe17b433e8e80a03f11dc2368e7f226a39d2762c79f1cf6407c73380fd09aa021c735806b038e42d473981e71cca022c81890a920621e7c73d901f1cce42d473981ef1cfa16a426a80fd02a638740438e6b05f20bc47408e6d08da10f473a9033101a13f431e8ec4a0631e7c73d901f1cce135407e81531c3a021c8188e6aa16b1e7c73d901f1cce135407e81531c3a021c73582f72f4e40c62f99788a03f1e7c73d84d5010e39ac42381dd03c238747328e7301f23f923cfc79f08e63872806c45b1ced1e7e3cf8c2f88e239fa3cfc0871cd61e7c80680f51cce077c73181e11ce625d41a682890be630bc00c9030a01b1e7c0438e6b0512071c22c8e770be659bc117c2f71ce63df41178ffb9ff202127bec1e103d6399c0b48e629da30a2417c8ed08f3f021c735828901821e7c535ce7d09c225d622c8e768f3f021c73581c703da07bc0f18e630f3e39ca3e9c63d1cf11e7ea018e6687d703ec07b83279cce18bc70e422f838e07ac0f383eb1cc507c6177832082b707840f581e71cce1e7c731408783e2056c70e975d010d056e0f880e31a8a056c1358e811ce20d8413d86132d59056e0ad81f103be399c07a81e51cca07ac739822f01a2038c03e873b0e86413c3d9832704ea59cc10d82251cda39a49fc829d216a39ba193d75d03e1056e0f880e301ba035c6a28041008639a473a822504ee09d4367836902b610420f8c1f108ee0c9c740822f01a2))))) (q (q (q (ReplayFast.packedGroup 6 0xcc043837b05fe185a762c4611c3a1e4c7c687410ed23fd410688031d8a39bc060837a9d8b08343cb82891927117c73f47978f2e0202401c285210e1e5e00382648f270b6c731879303b25c923c9c2db1cc6045c0ac437b85b6398c034820d022e1e4c18082fd1ce639b40eb808d06f640dc193978c8ecf1d9c98f479385b6398c1068117004e00b404380e92f0e03ac0878e1d1cce05a40e5815120361dde7c680032c85185e3ea8e810c2a09da305c2ff0c0f00ccbde4605841a045c01990190a7b0d2c13c453b867e517a29cd1d71cfd0a763bb87d90f4e1dcc8258221069a0a741328319221d0b6e10681171a8a049c094812b1cca022c29e90af0c0a3a04181830f06120c347378e731cda39ac1f5838b00d60b6c73b85391cfa5ab473c932b09ba200a16dc53d0c0a3a041868e6b0c0e0c247368221041a008406983031cde185c13385f31cfe01ac0938e65061e39cc1c583eb025242bc045812b022e00cc6a282db0c1605fc3bb87750f4e43c414e84e1055a39f4128853b22c1182e010853d01a61814740830d1cd60c0c737820d1f02387403583eb215e049c732808b0a82182c39e875309b6135473c8e7b210e3dc4762460b8a7a1814740830f024e0c247328e731cda0e2c186860a8c2f0a147c08e1c8c0f14f43028e81061a39ac0938e65061e39cc1848e6d0716088410697088c0b42bc29e81271cca022c0958129041a35143038e6f05fa0bfc7368e6b0c2e1e4c3cb85ed0f22324c70e8e71051239fc7cf86051ced3e7e735806b010e138c3a9832701ea319673d8e67134b0fc481f47978c2e1e4c29e86071cde0bfc735806b024e39941808e7305fa39b41c58221215e022c10696130ea61e5c73b85f5267a324c70e807b13491e5e29e86071cde0bfc735806b215e049c732808b041a185cb098753064e39ec1808e7305fa39b41c581290cbe3e7c8fa845b1cfa39fc38085f118c9185e0938e650a7a181c73783011ce60bf4736838b05fe182e7358221041a5292303c12b025200cc6a2860b1cd6181c73b861702be09e2303c60b1cd60fac3cb8e1d006604a409586071ce2049c73281290256083401983612ba609e2303cd45052239fc738836104f2181cb4247978a7a034c8c6460b8c160a14ba682871c3a3fec73b460b87d614a473e84e5215e01ac0938e650116083481b90331f9a3fd42968e770bea5d1229ed26d0a7a3a043cb802d004e021c81580e901d6532c73581271cca022c10685f509c6182c73381c923e645b2305c0eb0c5e506470e453da31240ac33e8d45010e04a4095853d1ce6430c73c91890bda182c80a8e76a18718e4b8786aaa02b1e5c0168027010e40ac07480eb0a7a39cca658e6b024e399410684db1d3a022c0ea90c3202946260168027010e40ac07480eb0a7a39cca658e6b00d6049c732808b025604a41068d450dfe1c4438986ab1cfa075431c8e7909ba150c87888290b291e5e016902b299639ac7db8e7f108e14f473994cb1cd61e5c8c48e808f2f049c094812b205600b4013808701d23514a658e6b1f6e39fc2fc96a901d614f4739806b1cca022c106970f0d565c7c3898e7d03aa1d6c40287970c7239e2b8fc087079a0d7c738570f8e220dbc1e65189ae9a39c48c48e6ea05740ac29e8e73010e0c9c73d970f1c3a03dc07a8e6f1cce0f9481f570f864e5d828d5d1ab1ce140ae29e8e73205639c41af8c96a057134406a853d1ce6532c735806b024e3994045820d1f9a40dc3ad8ff5206620148158e812e1e13bc73b85f52e3e006499e974d1cde5d9c196571f89a210fab87c1271cca022c10684d1299639ac035875b100a40ac73c8e8109a2022c106806b0eb620147e6882b2e1e150c73e84f51cee17d4333570f89a2121420584091cee47a62298e74a057134427b84f909e639dc73e87971cf114f6a658e6b00d6049c732808b041a074c8f496970a7a134427b84f909e61d6c73b8e7d1cf220143cbc543205514f68f481271cca532c735812b025200b46a2853d0bda17e473f8fb72e1e1e5c736570f841a08841c587912e131e4ca52d01d05453ede0438287051239bcbc38e1c8f2f18eca52453da3d214f4b4b81271cca532c735812902565aa40358d450a761aac31d8fb68a7b47a4b4b81271cca022c10681d3299639ac035812902565aa43ad88050f2e1dd408b8d451cfa5c2473c854326560e2c736863b0d561214205853d1ced5c26732806b0c7a3ede7db8e6cad533514b548e7d09c2137473b8e792d5b18e4b9c56a99a8a14e473b96ad09b639e23cbd1e92d2e049c73281d3299639ac035808b041a43c4b548e7d0f2e135429c8e768f2f04a409591e9024e39940e9808b041a532c735806b2d2e43c40168027010e134407496a91cfa1e5c6a28e7b21d604347378e1d050a5e3473b84db1cf25ab42f6879128055ab633e86390e1e1aaab54c4d709c25e3473b5697804e00b404380eb064e03a42768e7aa3d3049c73294cb1cd6009c01680871d025a5c075832701d239ec27484eb09ce39dc73e8e790a864a948f49024ad2f3a040938e6503a6532c735806b01160834b099037206614b49518e76ac2704a409384e509c639f47cf8e76a9975d74a6546178c1e185c35555d39a8a401474084e30bda022c64b872aab9f39ec9408113021a399c7378e1d02d25a62acec03304ed) (ReplayFast.packedGroup 6 0x17d4bd38e7306020c1c7378e6d2e9a5e943c88e7b0f361fec9528c791cf23dc473a415981ce0e1c735827d1cfa098c73b82db1cc6045c05e832707d639ec737837b06060bf40ac8e811cda1da42fa81ec8c0b0e1c73582db1cc6083408b830f061239cc73681d7069a438229ec3871cd609f473e817f1cca0b6c731820d022e155c73c808f0a7a1814740830f1ce6075c863460582fe399413e8e7d0aae39e42a083871cd6098c73b85f5254d14f6073827d1cfa0b6c7318117017a0c9c1f58e7b1cde0dec0ac87630ffe18121c3c3870a7a0c14736808d041a0bfc73783eb05b6398c1858e7303ae5e8a302c17f1cca098c73b85410aae508473c453d870e0bfc73783eb05b6398c1858e7303ae0c14736808d0c090e1e1318e7705b6398c08b80332b3a17b421e87f71f1a09d41a5931b0ea90a76013802d010e03ac19380e909d639ea13ec033053a39ac1c3830b2f7a09f229dd25720b21c7c986427d853a39ac1c3830b05b6398c0ec82631cee05fc732812f025a083408b80331a8a59443b587fb0a764064046808f002639b473c843f0bda09f431f836d0d5514ee019853c870f0a747358033070e14ec1f58e6f05fe14f629e870b8bda09da29dce730a76098c73b811705b6398c1c396510ed61fec810829d1cd607640bf8e65025a01a4106803320325e040098e6d087e0c142f6923104f914ee1318e77022e0b6c73183872ca21dac3fd9021053a39ac0ec8069041a14ec80c9781205114ee0bf8e65025e35141f58e6f05fe5a542f6853c870f0a74735834b05b6098c2c1817f1cca04bc01993a904f10a7616d8e63053a0d341c38e72853b0a7473782631cee14ec74085f50e160b6c73181d9041a045c29e90c120310e1e14e8e6f06960e1c738470b85b6398c08b82fd060239b4739834d0ece5942303d1ab1ce51656bd38e731ce20f7c836453b853a39bc16d8e6303b2083408b808706065a5c3e990190a760d2c1a68e67251639ca29dc29d1cde0c0cb4b82db1cc607641068117200240640b49679069a38747688e72853b0b6c73181d904c639dc034820d07d60a7470e853b1d021f4c854453b87d60b6c73181d904c639dc10683d98bea5d34b37429d87d60b6c73181d904c639dc10682852cde17d474087d305b6398c10681d91ce2045c800901902d20d2c1a68e67226239ca0bfc17f0c0e3a0416d8e630116098c73b820d004e00b404383032d2e0a740749787021e044c70e8e671cf605a426a9002853b181c74082db1cc6074404582631cee01a410684d109e61d6c73c87fb2ca905fe3038e8105b6398c0e8808b04c639dc034820d1cde0fac3c9875b0ff605fc27996551cf105fe73783eb05b6398c0e8820d011601a43c9875b105a14ec735829d1ce20d34739834b02fe181c7408087228e39f41e682db1cc6181c74081d1006a021c6a286ff0e1616542c985410a8639e424c863507860f841ec8e670dfa16a425b8e7a8f270b6c731853b1cd60a741a68e73069639bc0bf86071d02098c73b808709c2451c73e429d9cde05fc29d8e6b04c639dc16d8e63004e00b4043829d1ce61e4c26884d521d203a49408e1d10e2399a3c9ce6f07d63b1214ec17f07d614ec73582db1cc63f941318e7705b6398c013802d010e134426a80e91cf604349408e1d2756399a0bfc3eb0c0e3a0429d8e6b05b6398c0e882631cee083408b8087061e0c247398e6d069a0e2c14e8ec502fe13842a08e7d0cee414a303c53b1cd6098c73b86072e8e39ba303c60704c639dc29d8e6b0bea0b6c73182fd2f4239b2303c2631cee14ec73585f505b6398c04386071eba0fac29e8e6f069a39cc3c98e709ebb098c73b84e30a7639ac2fa82db1cc607440458069041a3f343ad8ff50ff63d74737974d2e893d7616d8e630a7639ac7ae8e71069a39cc30380870f253e7e85f8e789ebb098c7cf8e768c0f098c73b84e30a7639ac2fa82db1cc60744045820d022e0d2c80c853d84c639dc16d8e63022e009c016808701d60c9c0748e7b09d6139c73e8f5d1cf114ee01986070a760fac9ee8e6e8a7705c4303853b006614f4762453b84c639dc16d803309c63a04186853b04f9181e01986070616182ebaa82748c0f0b6c0b896150066181c19383eb1cf639bc83182ff08e6467419f83771c3a0fc407a8e668c0f39cc3038e7f0bfa180c30582631cee3a047cfc4e31d8b0b6c731808b03a2045c10690188c17098c73b8e8109c60b6c73181d1011601a41068117006a00cc1a5860b1cde0fac13a96730ea6039c7368771071605fc2a092828c0f05c41318e7705b6398c013802d010e1894762830d2d2e181c26884d501d239ec94095cf02260434733873b1cde38743b090b702d20d2caf3460785b6098c0b886251d8a0c34b4b8e6303a2022c034820d21e23e34303909c9d8b5854abd86190d4a04c23c9c3df0785098e22482628eef185430bd7411d010dee16d8e63004e00b4043837a84c7098cbc6437ba2f2044c73990d1069a39aa131d725064e0b6c73181d909ae098c16d8e63041a045c1bd90470eee40021bdc37b06960b6c73181691ce2399c30b8e6b069a44dc7394617806609e229cc1691ccd0dee16d8e63041a045c1bd84d109ea13bc2748e7d1cf239ec0ec808f064e40621bdc7931f1a1d042308e1d1d8a39ac1bd8e6f08a6117c29c8e7486f7)) (q (ReplayFast.packedGroup 6 0x87473443af80c60dea1b4d2c300c63874043817f060639ec074832709ee13cc73b8e79217e1fe47fa83690796478c0208e69256239ac3c883ae8797018c70e8289051e39ac9588e6886d3021c961817f1cf6018c70e84f31cf213dc73b90bf0ff61d143fc8ff52066023c27c8e7d09a20c9c1818679079639ac30983692f5601fc7318e711efe14e21b4c0631c3a04bc6a280050086010473a8e691fce0894208834b06d2436a1e5c0631c3a04bc0438289253e50240428e7306965e4c1e5815b87ca399a031c9a50bda105c0318ffb1cdd018e20b89a50bda118473b80631d0211dc73f92c300de021c0ad8e7b09da11a40748e75061a0c242038e6b1cda0a1c8ab879082b7105c4d285ed08c239dc0318e8108ee39fc961806f010e13540ad830d01d213cc3cb8e79101a102cb854417934a17b42308e7700c63a0423b8e7f258601bc0978d4501a6042c0868e6f1cf6135463c8e6b0c2613241468e691ce2014ca0b822506b200e48028411080a105c73a843f1cf240ccbbb44c9934a042c737810d1cf6118473b84d50bda132473188770c5d13260858e6f021a39ec2308e7709aa26942f684c90c5f5d24bb144c9934a018c7408c791cd618340868e7b021639bc07585ed08c239dc3178e671a8a16a473e84c905d20bb47368e732ce64fdc1b2930a8993072c26a806d09921fc441a8013087d13260e584d50f5a0c8410184c9087931e62308e7708ee39fc0868e7b09aa042c73780eb01aa034c4d285ed258618bc7338fb705d6400c53549a588c239dc23b8e7f258618bc7338c791cd617cc4d280d301aa03ac085810d1f6e39bc73d8a6b05d61354801c877270259ba4d2c4611cee11dc73f8c791cd617cc0318e81258618bc733806f010e056c4d28e6e82b739ac23080631d0211dc73f92c300de021c143815b01d213b429e8e7a82b711dc73f828708c239dc2f980631d0218bc7338309061e39b4739815b0f213fee2308e7700c63a0423b8e7f258618bc733806f010e26960bf8303134a39ec0748e79064e135427c840b1cfa10fc2d49033101a13f49438f9d80aa3e0263cc0631d0218bc733830d26e64adcae392a92f3e39b40118e691f0202342308e7700da11dc73f80eb021604347378e7b05d20abc14684d50e71103601c840d082a31e473a415ba0961ec4816406388ee39fc03185ef02b5018e03197609ee339bc7348f5d85fa5efa768c32b055a1e82031c4611cee11dc73f95b11cde0c9c3178e6708da39d44229055206639f4406806318f13b16bd78e7898f359a473c4a6b85d613542f99763101a40cc825916e934b13cc181978690ef18bc73385a91d39211626a91328f2f18bc73384d509f239f42d497628a7b39dc73582eb00da0c9c268974b1d0213cc27c8e791cfa023c2059007025e021c0e781d91cce398c3178e1d2cae1fe43fd8ff50e8a14f43cb47d39d0213cc73c84f91cfa102c047806d064e13441168e6d05d2401c3b391ca8f2739bc1f58277044a08b47348e6d051a445a3b3c1d903b65dd23aac32706160c141868e731cda3a040eb808d22e118fe043860521a1182e82297851cc9181e0b4977a8c0b504c0878e67022639ec2cace7106960d841ae8e63256a39ca29ec34b02c514de08985bd01ce139c19591d5058e192225bc5b70bd50d6e0b185230a5e0d6a1d8d29d1cc90e1e186860326210dee70e831b81ea399c1f58e6f064e39ec04389a51ce10b6e17f860a853b5d9413b427d8cae0b92131c7f12cad08362288e750086116c73f92c309d201d404380e910ee03ac73780810e761ff48b441ed82b229aa0bfc113108905667338e1d02d205fc0ac8e6f0c0e01d473b84db1cf2030406480731cd639c406f80cf09a235141a691a11cd20cac16993a1096e141a0bfc17f010e07b418190ea82ff025c9618e791cfe136c806415982b2021c039817f1cd507b67338e1d1cde0564268808701d207b4735820d1ce609f41d8834b1cce0f4470e8159018e13440438d450b4a098c73290990ed21f648878e6d0c764c2c1ac8e7084fb39cc1e88e1d02b205a406080c92bce505c73f8e690c060c6c7a6977084c73514131420d9cce38740f6820d1cd5098e9f28e7909b639dc30a853704ed0836043871302b25d541e641ed82b2021c0bfc87127560d2c8a38e7282b30c341878e6b275639ca097cd4504c639dc0bf8e65025a04bc0ac84e309c2136c7408e7d1cf218e4355870f27c905660bf8e6505b6398c1068117004e00b4043827d1cfa05640f68e810fa613e4074829d1cf64a0487d810d1cce39bc70e816927810a7614e837b1ccd0a761318e77070e39ac016802703da3a0413e8e7d2c4a39bc29e862f1c3a50042f682db1cc608340348159053a1f4c8ad81d722c639ca29ec1ed1d020e1c735827d1cfa009c016837b1cce18bcb128e1d050a39ba1bdc15903da3a043e9827d1cfa0a741c38e6b04c639dc16d8e6300d208340e58153206e407c70e41ed84fa39f40ac829d02fe39941318e7705b6398c010802703da39bc87d8e7b06f6399c0a98f9d1c390dee0ac827d1cfa07b473782db1cc60e1c735829d041a098c73b85f50b2907b61318e77070e39ac2fa827d1cfa056414e82db1cc60834013802d2e9a59bc0e58e670c5e477470e97431cf505661c38e6b04c639dc16d8e63041a14f40ac86051d02) (q (ReplayFast.packedGroup 6 0x18c70e8067025e021c6a285ed0bfa10e41ad90330eaa398a151c25702b6018c70e82df05ce0c3474083051cda0c2c73980e707d6021c1c382a30f5a40b41908e67079e40fa151c08d07d6018c70e8067010e413c3f387fd106a19a40ed81d30dfe0eac73e8e650b4a0a8c9f285410032508c73c4387861a185a193c041051602043a187b32f390a860318e1d051639a41129260853b5df485c425780e6021c12b8e7b204639e4150829d1ced0b7e1488c2e8543095c73d8073010e13a407492c308b639fa14ec2571cf601cc043829d1cfa13ac07492c3185d0a7612b8e7b00e630bc0ad80631c3a021c96180e909da3a042f782ef20e60e1c738425780e6056c188808704ae39fc96180e90f2639fc14e84471ced0a760ad95b10ce23a0212bc15b00c638742f48e7709aa095c2f686031d020bbc1318251051639a4426866684a30fac0318e1d2ed200ec0048043008210e473a8e690ff2178411287b310ae0942131c73b0fe25d6a12bc5e91cee056c18880631c3a021c9548e6900820a2cbb487430f665dcc13b87d32621056e73782631cfe056c12b8e6b05fe17a212bc2a11cf639bc0ad8075010e0b7c12b84d909a63a0473c8303012e03a212bc3af04ae39b4178808d00c6387473882a11cf60c9c737829d00ce40dc825844fa63e105e1a58384879739cc1a69790875f39c4737917b21690b7e12b8e6d04420bc40318e1d1ce20a8473d83271cde056c03380e709a213d427b8e7d1d020b7c1c3d3e103b2398a16fc08d1f9a1e9c768425780c6387412b82811ee1095e1508e7b064e39bc0ad8075053a021c738838721ae0b7c26884f509de13dc7348e7d1cf23a0410e808f267e0be47fa83cb04ad0e1e73882a11cf60c9c737815b00ea0a741318e7f00c6387403380871cda0234178879120963fd41d7838701d2134427a8fcd1cfa0f2e9f093291cc50e1e04b838711790ebe736808d064e018c70e806706060c047408e73216a45c21c3c5fb0c02192216fcf5d1cdd0a8673782631cfe116c0adc263185e0a8473b829d010e39ec16f8e79070e39b404a90d721a239ac1e580711cc6018c70e815b209a0bdc227415b8396075c0ad43879cee0a740318e1d1cf60b7c73c90bf0ff23fd420b83871cd60bc498f83af209a11a61a58c971cc50e1e14d82df0542098c73f808727be0e1c324441785be39e473b8e7b082e41a47354417853a018c70e90bf0fe6407411082f1209a1d947388e81216a1e84180909285bf39dc73d84d500c6387419382a1053a019c16f83cb1cda0cb473883011ce642d48c797808797021c98a90d685bf0a84043809721a239ac73b829d05be3a0418180e900e2398ca0183af89aa018c70e832700ce39c41ef8e73216a0d34bc0904b263d0b7e26a80631c3a0c9c14e8067025e021c17c83cb050239a473883f107be399c73981cd1eba39b489a97812066412c21f8fc900120d2cbc9807e854339dc07382df065a4334268829d04c6018c70e82a11cd64f9c73380f5185e39ec20b8e8109f213cc1d78e7d1cf240cc047929f089f5d9c739441780c6387417c83cb050239a473882c307be39b485a8623209a3b121e5c0631c3a0c9ca0c43af80c6387461784f31f3e39ea150d0cd0df61bdc1318e7f2e42180c74082a10a6e39ea1bdd6731fce0b8a150c26301ce39fc0318e1d054239f43118e6d2ce65d7c1abc5951ccd0b7e073832b09a2039c0318e1d00ce04bc04382ad05be1be419682c705a639b4734808d043e39c47bf83df1cce071473980f5039a5cba16fc0e7065a35148cb8e7082b7056c739429d853a39ac16f876506ad0da6bc98e6685bf0a7473582df230e0d5e74085f51cee098c64942df84c639fc4238263053a39ac6178e7b064e0ab473f80631c3a17d426a879f1d020b7c736863d058639e4734828100820c6eb75808085bf39f419380631c3a019c04682f104425d9c73981db20a10a761318e7f053a11c473d429d8bda098c73f92b71cda0b7c740829d1cee018c70e86230f3e39f216fc2ff230e0cb41ca86572e41098e0318e1d25860c6c2f683cb05be39ac31f92b1075e39a4020829d1cee17bc740808109e61cec1318e78853b0bfc14e42df86364b0c04385f10be63a0473b830305bd0c6e0318e1d06ae01cc7358289063622ea134c26900823fda18dce7106ae0c6c06f908c8637018c70e80731cd60a2403a8e7700e20c6c7318625025e021c739960d05ee075c39290cb09aa5e4c6328e7086af4b0c0318e1d025e021c6a2835705120a3c1e58e6b1cd239c486882ff1fce08941b184d106b20c6c2088e75088e39dc78686071efe399a1abc3691d024b0c3128063010e11a41ab8e6b0c3a105c86b80e91cda0dec180808d0f2239cc82585252e824a7c73e435788d20da4961862500c6387404390d109a2113c73b957b0a7239ec27384eb2eae39e473e862f1fce39a418d83568c5f018c70e808f0ece0c6c395453980c63874961812f1a8a0c9c1ab8e691fce089436784111cea211402187fb0e8a5da2234d2c300c638742348e6b0c7e0bfc9588e69075e0d5c14e8e7689933f6c13b435780c6387402084d106ad11a61b48e8100c6387404382f9082e435c736837b0f22402439d84691cee138c392446980c63874040804323d1105e17c80631c3a13441d787251cee1f6c1108e6d2522) (ReplayFast.packedGroup 6 0xd8c00a931a863b08c40318e1d063a010473483ab844a056c1b4c0d304e90c7611882511cc639cc0eb80631c3a019c0ad80eb04ae20d439d80d3282e0eac7344257846239cc1288e6302b6034c067812f011a023c00180111cda39e412b8e69044e598473a8357063a1cec8048363282e39aa1b1c34d04c90d5e0ad80d300c6387414282751cd50c760ad80eb00c638740978087064e01f4940836884af08c41288e631ce6018c70e828b04ae39ac1a688b884af5f24118c2511cc639cc0eb815b01d6033c0318e1d025e0d2c12b8e6b06c60234047800f1cda39e411682311cea598473483571cf64a040898e671cde05a418e4357825e0234736822d011e39e40ad80cf2cc239a400780030696094473183571cde0eac39d876126350eae0318e1d05160d660ad80eb01010c760a88ff92d0508c61b1800f00060d2c1288e6303ae056c07580631c3a08c4737810f1cce05a4959807e84630d8c0458e65011e39e40468e6d001e0d2c1288e6302b6018c70e812f010e08c49408e6707a25e1483a423182b603ac0318e1d06b21fc41d587430f6608c473f8291063a0ebe1568f62846308b40ad80d3256e08c41d743ab82b6034c0318e1d064e475c1458e7f256e39a499c83ae86b3018c70e815b01aa351439d880923ae39fc95b8e710bfa1b3c1ac86ab2102156424d95e486c70d2c1288e6303ae056c07580d300c638740338835206e1cec3c2903320420eac1ab83631cde39d419391d7051639fc734933925520ebe73b85ed10890eae1288e6303ae056c0318e1d025e021c73d92810226399c73790b707a2182a1b1c2511cc6075c0318e1d02b603ac06780cd025e35141ab8e6f1ce20d641b1835f1cd2010414590b886bf0894208435782b6018c70e810f06ad095e1a582511cc639cc0eb815b01d6018c70e806704ae432c8d08289050a39a473f8e6f06b70a7441a901b0e76001403f429d82b6094473180eb00c63874046800f1cda05449f68f8d1cea098e3a0909e84af018c70e815b04a2398c0b48e6704b20dcc73980eb025e021c7f28e65030e08441c4425182b603ac0318e1d00ce04bc0438251021e399c12b87f106b6098cbc986071ce239ac1af852d1ce639dc0e682f72819098e131829d1cd50d6e0ad979904a10c161618328854716a42c94263aeba09440ad80631c3a0a7473586050d9a098a14ed26d04ae1fc40ad8251021e399c0898e7b01d6018c70e84d52546595c7408e790c7a39b417890d3039e3a72131c2570fe2056c12880d300c638746a286050bda4cb429a8e772f3242ea12bc15b04a2018c70e8d4504ae39ac30286cd0a463f6c831925f04af1cec0318e1d04ae0a241408e7f1cd239c409780871a8a0d6c2ed85bd2205095e0ad8251021e399c0898e7b0a5a14a473b8e7d09aa073c11782f71ce24f8c7394251a4da39bc1288e6b05d6018c70e828504ae1cec3f8900904c60a7413380190875098e12b873b0fe239bc1288e6b05d6018c70e815b050a40240978e7b022a135421b801904ca0d2c0de4257825e021c0b18e6f04a239ac1a58e9d05d6018c70e828502b6138411781cf1cce4a04bb48803001246bc3cd422f82b603ac0318e1d00ce59bc14e822f1cf5094609780872eba058a117d15b00065da20adc15b04ae39dc13182a282b70c1473d822f04ae39dc03a815b04a239ac17580631c3a0a141f5812f010e0ebc73683ab1cea010c19390b90e76023c00890091cf20994277834b24e20f2a1d5c3af1cda02541828e7b045e095c73b807502b6094473582eb00c638741f58067010e0eac81b808f1cf213bc93880e91ce60c2474092ab04ae39dc1288e6b08aa25242f88e7e875f08bc0ad82511cd60bac0318e1d07d6019c04690370757018c70e815b04a239ac14283051cf641241938e7504ae0e1e2298e76864f010cbb443218396399a182c25712e90b7e29682a38a4a398c0ec8e7c845f095c73b822f1cfa135cbc6422f84ae08ba131d26d04af095c063826285430d2c0978087029e5e4212bc2571cf6018c70e815b07d6094473582eb050a1c9414ec5f3185d098e0ad82511cd60bac1f582631d02138c1ec426384ae39ec0ad82511cd60bac0318e1d050a30bc2f990731cf218f4736879120121cec8eb84651ce9095e21a815b04a239ac17580631c3a0a141f580872e8614f426a8e810e4a17b412b8e6d012a0c2407480711cc60a744438262853b075c1508e7284af094473580631c3a056c14282eb09aa0fac39285ed2e863a0421a853d04ae39cc187829d0542398c8cc809321410a860ec91631cf90a761288e6b011a13540318e1d02b60bac14283eb04c7019c8ad425784a239ac110808d09aa018c70e815b05d60a141f5806722b613540318e1d02b6094473582eb050a095c132879b20121cec8438009235d095e0eb846884a3095c1868e8102b60a8c73d84d9060a39b4046830b1ce60b9c06c807307d6018c70e83271cd2089415082511cee5c940318e1d00ce04bc0ed8521106a00ec404840c84a313641f580631c3a09442f6940f053a089403980631c3a04bc01d8043007239d4213825284a356c473f826304a10a860318e1d02b60a4473f845f1cee0a8473a80631c3a056c73882911cfe0fac12b830d1d020c1473683271cd20a8c73d84d900ce101c16f940f06c2398c9ec875485bf)))) (q (q (ReplayFast.packedGroup 6 0x3c1a580c31cd6018c70e8015000a056c737811505de0ba40088e811cda39dc6178f4d2ed6189430993431cf1003e0618e6b04a2398c0318e1d002a399c0b4800502b603ac0978087001e39bc08a82e905da39b47398c2f045a5a640a8873b22423992007c0c31cd600141288e6302b601f4739800f1cda5cfc734822505b5003e03e8e73018639ac00782511cc6018c70e80151cce05a40ad80eb025e021c11681511cca444401d80411cd20b0c126407d82b6044c73d80c31cd6003c1288e6300c6387400a8e6702d2001406480c501d60bec8c18e8100fa1cec3f5937e82a34a747d587c70afa30b2061ce71000a0bac73782f71ce60f7c1c082511cc6018c70e80151cce05a40ad80eb018639a4852873b0ec2001406293ac8187001417b8e7305d639bc1ef82f1060a39b2007c00500c638740078e6b05d60bdc17882811cde39cc7368e691ce20f7c182400f802a399c00280c902b603340318e1d010e003c73982ed2f6a39bc73d859504ad003e00280c9001d0056002815b021e39bc1768e7305d239b41778e8105d639ac06480152f1e1cea00ac15b021e39bc00282ed1ce60bac735976f2f15004600282ed1ce60ba473682ef1d020bac73597551ebd00160ad8005002a39dc00880c302a24a02008c1591cde018c70e8285002239aa061c00500c605640ad81151cce005473b82511cc6034c70e80c31cd608340f68e808187030c0ad80d32eb2094473180631c3a05a40ac8e6f0186056c07580d3010e5a0c3a187b303e239b49fc911f1ce507c63a187b30e761ff40ac8e6f0186001400a8e7702b603ac7a68f5f0bda3a040f8902d079e39ccac386ff0cc900460ac8e6f000a018c70e80112bf50566002815b0226056473d40c3800a0d2c0618e6b02b20944731815b00c6387473d92810226399c4388e6e81870d2c06382511cc6056c07580631c3a030c73481591cf64a040898e671cde05a4999968282b3005473b815189ae5c92061c15b01a6005473b82250eee09da00ac2511cc6056c03184d509c6138473d92811d02056473e4011844a056c06980631c3a09dc0088e6f052239fc99c86030eb239da008c15b01a6021c08987d51cf63a0426a86151ced001600a80111cd60014007d75504a2398c0ad80eb01a6018c70e827b1fd239a4145828f1cde39fc089810f0c1239ec73381531ced00160088e6b002a094473180631c3a00140b48e711cce0d74898400584a2398c0028321000a0d8c3a187b30e761fc41288e6303a2399400a80111cd6003c14e8e6f025e030c1b2836d05be39dc0a88e69045e39b4116929d1f5617fc13e422f82b603acbce415182b64a0406980cf019a04bc6a2822506be39d438588448187056c00282511cc607447328015002239ac007829d1cde03ac06980631c3a04bc04380c31cda447cbc540c3a53a084492b4005802a0044735800f04a2398c0ad80eb00c638740338feb000a010480d8e6906960eaa007c2511cc6056c07580d300c6387409780871a8a0234047808b0186000c0078e6d1cf2399403e822d253a1cec7d587c70ec2195c2a88151185a594c8a44011802a094473180631c3a04bc118822f1cd20b343a0878b1ce200441e783e11cce072c82290110322022c1d8401180c63874043822f1cd208740ad80eb01a6005411882cd0e764024132834b00220c74737911f1cda099c1288e6306ae495c8e781d11cc900461288e63045e39a410e8231059a1cec80482651ce200540ad80eb00c6387403381690542399c41a83e100210b361178e6900c63874020823106b108be11882511cc6056c06780631c3a04bc1ad81691cce4a04166873b064e39d4117879b1fea1fec1c3808d011e39b4b6e8e78870f018c70e815b04a2398c0b48e67250203ac9948e7d0a4a39dc8ac9768845f08c40ad82511cc6018c70e835b02d2399c94082cd0e760c9c73a83cb04ca0a8411783868797018c70e80072ed10b3600a80631c3a0944731835b1ce205a473383e10462056c0758067025e35148048011106a0a840e881d904ca3fc47328e7d043639b494e8fab1f4206ac166914f2ba10046046808b002239b473293c504c90d6e118815b01d60c74737835b079e1cfc118836286b70c747378231002a0944731815b01a6018c70e808706ae0d6c0ec81cb1cfa399c94082df1cee5d0c89d8e8086c7056c0758063010a38721adc31d1cde09447318063273238721abc2511cc6056c07580631c3a023404580c31cda39949e28798863b08c400a82511cc6056c07580631c3a043c73381cb0f3239c41a583df053a02340459750853b0944731815b021e399c0e580eb00c638740339396846300541288e6302b603ac06a80d3019a018c70e8067050a3edc1408e6f1cfe39a4738810f07be399c0b481cb053a20d439d8231000a400214ec2511cc6056c0878e670396018c70e8169011a022cba9829c8463056c075806300fe387200ac2511cc6056c07580631c3a019c73981d7002a39bc0878e6702d208c4735834d21960a248d08e7f06b639a2118c0151cde08c4739825780c638747f38e690082056c1288e63021e399c0b481131cf6075c07580672ce639b4bc0904924d1005611880631c3a0054145828506ae39a41128e6a802b056c07580631c3a019c1288e631ce6075c12b90372096408418e8e6b069a) (q (ReplayFast.packedGroup 6 0x33a464c85b702760b349738f951dce107425887b51a3a12dc9f981251eaa0e8c71d4f01a5c60d1a77bcbc51da21bbc37a86fb073216dc77383951dee160c5bc8b87178e3be61d1887a9def1bbc37a86fb07323b9c28686f9241e05c48e38ef70d721b447de885d0f962de45e3886116cd3bde29f845f08a61792773c50d0b324fd43648719293e3b960f38e3e9dc72dd45c18fd3177512c637d86f50dde1be420e84b10bd60b5c0024ed18c9a1b94764c3991d8b29645de8ce1296e345274ec96f1d4d3a46100955a9d1b14a48e3920e964b3f4c52dcce329aa296a586cb0d16493a060b8922c9cff0ea44294a3b839228ea3cdc5bd0f35201e32688068ffb04443fe497583b625d245ec203117929ae1438a6a9cfb122cb7f4e7b872e544a73cc62d2d9939de0e590449ceb0e5ca284e738cb2487a738c57323f939be14292a09cdb136c9bb4e6b893a5ea2734c4d522e5399e1658fca9ccb077c81f4e638b7a3bda71cc0ed2cf938de01e96a69c6b139c91f4e3180e6596228ec1a70a393876329918a831f07940c74d458db652ca668c50d2c2132a635a9206992f1af49284c938c9a51f263cc3bb2aa131962b492c4985f4e949dd4c25820647aa5cec10327a12c7e02e8fce947703bcb8649bf85625a4a4d2c06903ae3f324cec2271f552656078938e92eb0bec84b496980820a3cbb444c58d424ffa185c42b098909ee185827a929f15c420f923491ff3e947ec459590ea538441185950a8922f6aee9067244122ee2d5854509f611ecb9a48b9a8c61b620d7c1af276d19963328836910f1f141a848839106588243bc5c70c6521ce10884028bfb1c7c2fe48718d8a253242bc30d282d1a2636a86d30d124c3a426c50b25d2151c423c1332acd20f60fd95dc900f15d4a6f48058d6e4d92401c1e703151ff6276822e8fd704ec2bb819e8fb734040ba8a628fab42ac0b147d398fe04ec51547ad8b3a03a42cf96a28b3b167433a94848f43584424a80e90f3f166caec479b8cde475432486571ec51e6609483408f2f191c3208793861219f23c8c08d20a11de68f793f28eef043c10b44c9866a0d1a1bbc37706f20c2c26447679dd23b2c0b48e4a8bfb17f438c47658d7e1b5225bc653096d0fae1ce83ea8eb31b7c19d86948eab166439fc50d24511cbe26a84fe8e571ad443986e7107a1efc38547258c9e091441c87b70e175bbc2ea46698b621a0c47f86428ccf099c352966a82db01a4033816c8b4f0e8ca16922110f6219c2d386648c7f0e8c31f887a8ccb1f94aee46239f6621fc44287b70f961f943118f948c7f160c2d3920f02e25bda317c6c3074a0ccc35a86db10921b9c3838fbf0f861f7c3e88587245e188eaee9091163d187697792208c2715bca54460b8ade1ad4ab2444780da111a1e4cf351e0e09fc79143659de63c0c1a68ec8822b458c1b286990dd21bc4311860b061e07bc3898613079218741cb81c50242024c27c844927ca45dc82c81152c6e3eac0118144822b100c1ae960f00a211c408a4365861e07bc38983cd061e07bc3898613079218741cb81c5024257b4311860b0c5e458c8e1930b06ca1494a03462f861e07bc3898613079218741cb81c5024257b42aa86230c1605c404984f90cbe160c8b185f9066218941ce80512b5a4c1c23881152c6e18bc7f186d910ba1f2c1c78c688c5f0f9c37e8653073a18bc68b8bc718d25324434462f8ca6192c36d8bc519522d5468a8ce91f16331a311c7130b06188c312865f129e3f8c4aa4623a2c61c4c18784f900ea01cc3668e848c3b0c3c0f7913a82a713540a94617839608221e4d68d0791184e2be93f68c171c4c0f7830f1f0a024c1e4968d0afa414a303c60326e5181633c87148bff189c35e8fec8bfb1c7c1fe83fb2c4a1c5a2fdc30b22fd17a64b485e9026e04ec4c745e9937e04d45d140b9820602e22ebc6c70e31174e89c871881831fcc39e8437018201fa2cac49d094643222c9c4dd24f91546bb484d526d514f60e08057037d14e602e8059038514de39386890ba514869138fd4831304840c4451d824207740c444efab563092274c4f3266d12ce32a937a883300dc155830908310f2e12183cb069112062e2826688d311a42408e3905023b9a240c28b04fe38da234cee51c6a0a147714447ae62138c397443b866a3fb2206c6891ec10fae14d838c87b30e640df43cba5d6175a1d8c1351f7d0eae340942a870f168cad3436d806a009409f4363826e04e44fa435f86be04dc09c89fa86bf290c09a8ba486b70d6c51d813517390d6e09b813913e50d6604b8073061a201a1abc09709e24a520a8c1511d223a1c1578e8c864f298409a8bc4864332cc3268cf8863b0774b59430583d21f1a16fd5c70c850b6e1789392859b15dc09d934d0a390a8632884b2853b196c2f54267891e4642132d6fb0aee15cc66d4257aa52334466d42518cba56da118c4d703b620d2117c30f253108360a18e3083e326544ce83a50752267a0f6c19b204d056e1cb83fe82b3135c07984a10a8605f43bc8775100a1d342408009013d05460a88f25056a3c020a8c2b905623be2097c6ed2bf903260f39548818703f48cd408780b657aa03ec67d09e6191a031c105058a4a4a00ac489002319548ea400f89764aba002c00f0696030c73582511cc600140ad80111fce39a4b9f97b08023) (ReplayFast.packedGroup 6 0x49441e850d0aba160c1d18665220a0ec424794f48ccb19fc35a8fc51772220c4fe43b18db61c1c34386651772294c1d889c88ccb212441788cb2c4225b22d3c6db0b06322c5148b890ae61ad4424882f1fb226ca258c5a7096208341ca8399024a1bec882942d091e287a2d3c395191212c62588bb709621bec286820d0aba160c1cc81250b4e1abc36d899913d512c637d820d220a0e6425886650ae615c431f848f1421199637d850d041a15742c18ef918b112c609294c4841b25bc332820d0b06049436d817109621aeca7e44b18d760e541cc86fb096215cc4e589ab18560cd47dc89ae93970e541cc837f1dc647e444049ab93565c02258c4b113ea285c51289ab9fa641dcb0244b1896226ac4f588bd12b526ae31f970092df0e641bf896f135629542b78a46935715cc2bb8cdc92df19941cc837f024a25bc5be89ab143925be33286af073208342c1839506fe049436f89cb191a25bc46549cb824a1994357839906fe1b7c424882f041a160c4e58bbb2c4227fa4e5c6df0cca1abc1cc820d0b060e541bf812512de232c4e5971914a926a62e78b248ccb0e641068583072a0dfc092866514ca343c5e48c9d18d608042b986b513431b7c4654665873208342c18171072a049436d883d0cca322c5148b890ae60cd44d4466593422ee44fe9621040219924d0c3a30db61ad476196f70f9a1f447d786e71f2a06744b68a52907b316c6198a1b13d22dea106c39902e20e541bf8125041a099452d86db107a26a419a89a1189120f61bf8a5b0db62dec41e8ba694b729945e48c6b19da1f4e36f8622841b14341cc91c70a7e11841ca821502e20dfc09287d312de0e240a1820d13863a9a3e9c6db244250b442e97010962169c3e98a5b173d26aeb8c89aa93531b6c35a886d208226a45149605143526a635a86db10da41047df8135136658144d44be18dbe50aa193c32713a12f2e4fe8a0d13fd13be5e58bdb09de3b0a5e5cbcb10c24a6c64e4bcb98d630cca778a1a96bf0e7cb3d4a0da85a15cc4f585a713d920f63598a5b0fbe20bc50685770dce1e0c5af8bbb170620f44c54b5f96be264c501898496bf15dc37d81fd026e3f64783819e941b256c4ff89f5141a27b252dc6b310925a8451cc56f13e928361d18fc694070804aee49a18d662684a3949e98d6a266610092bc8c4715dc09d92c689635bf42bb856f14490dde675856f1a1907e6353833f2a8904960fc81250732188a0fcc6f5072a0e640fc84b10b362664286966b0da20e248e38e3f06ed266628685bd2cd638fc985498194b62f024b0ca3929aa32aa3e9d49d2c091da65f28ce28c471b944db8b9706be329ca3a8cc6896314341cc86fb241e05c42ad837f024a0e542478ef7136d0dfe28686fb0dea1bbc2cc912d09623b9a0fcc3950df61bbc0fc85991e064fd20fcc6e507320e545e587d306fe07e41cf83a3141a301409d947509dd07e64b08395073225bc4b0837f0fa60e541cc8bcb0a1a150437d89810402080c10281f90ed23b0c0b8855d0b06188c4ae4769855a0e541cc8bcb06fe0cd43e9895d0f961f7c3e888850f9a1f147d794b92bc23e8ca45834507a64eec17c827f0ed1260619a85411302188c2c181cf241e05c494d87cd0fa23ebc3e28885068a5784a45816509ca30ba4c0ca0703f626624b0c39507322f2c1bf83350fa61b9428685410df60f543ef87e30f6e1f2c41983451d8605c42ae85830b5a258409d8a550c46281a4b0ccdd0c462ff21bfc7d3072a0e645e583c506fe2dac4f483a316c208044f48b5f0286260410a8f6086ff0e640a187d3072a2f2c1cf83c5042a0dfc4c58b9f13ea07ec1b18ea886ff0e640a187d3072a2f2c1e286fb1d1a25843e98201072a0e645e5839f078a0dfc7764961873e256c1bf8ed28fa70e543e98b89072a1f4c5ad8b8b07322f2c36183a90df621ec7de858310ba483c3e589108fa70e541cc8bcb0dca143437d89610fa6280ca5b8be092c30e544b08bea935b58a43f549618732050c1ca8bcb078a1bec746821506fe30d41d48ed31d7226b409d8960986b085463f946d1d391f4e35f8fbd25e6217442d87d30f963d541d488611d02214a5e5cf35186a2f2c3618b6d141e0ccc4cf8fb918653cd61e28f3516fa27ac5ba8b7116b20e941008143042a260c7b0c1371d513d7e50e8c4b29aa31aa79ac14313420e0c79a4f4d840607ec50b4f35842a0f147538eb912de07c41018bd293432684509813912bd268609d813513413c966238f23943204ec5bc4623873e0cec311941a9d2304ec7484f078b0652b23b4d02f0ed13c0e364871903ce174a769ceb91dda05947694ef798e6332465d8b97187a28d40fe96f685e70bdc1798f089da32f4c6444e3b938e26c4100896a916308e4a2044b18c72156a164c1932bb9049677b812509623b4428686fb2c360e641ca86f50dde16dca028e1d1dce08e412582c9084e4dd4b27865f116253545318a2714321aec5c748b1925e57cc60144b1824a3bdc768850d0df6586c1cc86f50dde18c42db84b11dce10bc21388b129aa24bc6758c4715923394af996af180522c653189dd14ba286445896af2be62822258c50d0df6586c1cc86f50dde16dc25b8ee70472092c164924126ea593c24a84970cfa037caf98bd90c3a308a092cef71da21b941cc83950df61bd43778c6714c2))) (q (ReplayFast.packedGroup 6 0xe74b02881d07321bbc14c8ca112c2142c364952e85331bec37c842b23164714312847b2a2a4e6a123c16d00160cd40f8812507320e543778247190a2934677856d02ea3e543da881d20820e3c5af9605073a303c68386d10e32160c2a3850b19a9091e1ca8c89048e1934372816d00160cd40f8812507320ab47ca87bb0f6a1ef43df879d20821e0443394ab066e293c6788fd502ea55bc56a81fb071e068c12183d125820a6219bc16d03e2002c7ca87b5208204941cc8a51066e0d6e0ba8cf2866f0cd494d960518220fac686424782da002c19a86df03e204941cc94e51f7d067e3579388801731641ca8c31024a0e640b681f10dde002c50a8c4d033e3d344af419f89620e740cf92f7068a1ae435d87bd12da28720cfc68706663ef450088650da220cc2d692390b061c6450e400b824a0e64626816d03e2080400583d7210a1f7c343935680170804258839d0dde0d6c00594a106921ae435d87bd106658842c1871918d1002ea23820109620bb42e6828d066e3ef434383450f7a1e04419819f034a47fcb1085af03a6135c25789950016091a19bc85d10ca1df43db8833034a0cdc2d784af048d0d6e10084b105da511c15686d928d22174432877d1066067c0d296210b5e074c02380f109ae12bc487909a853b193461e416f8e3220cc0b7416d853a04941ca81f10dde05b44c18989131626140ba820128761e0c3c088370fc6280c1ea8993073a1b2438c816f8b0658820b6cb79176e0a740928399175607c45d781fd0dbe1abc0ba8fd50a421dfc3bd878310be1db440e9041106e3ef40b6816f1fb216bc342868701f216242c2854b071e0e4c047849f22a90a761cc89fa841b19bc8ea41f183e21b440928399053a2eac1ca820d0dbe1bec37c835b2586238c46988dd11b222ac1008175133250ac36c885d0efa205440f93cf23ee319420e84a308f62e2c5cd8e71013213321adc39926260a74092839906c6104c1ad89f286c70e6414e836303e21b440928bab041a0e545bf8987040622f45d4899903e20a7492489671509104e1cc829d06c607c43688125175608341ca8963130a256c4cf8201082626644b992490c5625644c74963853a0e641b181f10da204945d5820d072a04dc4f68203133e27fc4b1899886c72e7c1b1898a92cf18ac4ac8ba292c70a741cc89d503e24924315895913f107c614e81f116cd257635e862b0da5222e3188e5a853b0a7409a813b138120f61d1883c853b0e64521829d1115256631889a091170e6452845e9905e1f7c101896f1f8d0a76106833503e204941cc856f0272258c445895d2626256414e85e91346217436c86250c5a26844b349a38f6e205482d93cf048610744d1429d8d7a18ac7de947110ba08e4121881512ce16dc14e49a38df249cc76449a18dea1be4a4d92730b6a56f21f5c6ef0cde4cc41f596ce933f161c77c49998db2219441986ef262e25beb2585ac92db20cca6d42f19dae0f5214ed3cf083a0a72106c3991e4907c61ca839905e225b40928c4d06961bbc0f88a1712be3d4c10188652892525c419839d143a16b436496b112dd07c61ca839905e225b41a586ef03e22dd41008f532892525c432839d133208320f8c39507320bc44b6834b0dde04d44d182011ea65124432839d03e2266641996b10d9258844b7c5830ba525b65078b6d026a267a470c42b096d0bc61ca839905e2289c5c3813513610bc619d86bf055a0e7c7a994492596217442d93bd0f961f043b18f4f06a24074110c2f104420a7a46fc39f06763d4ca2492cb10ba219c0b281cf02324ef43e587e520423d3cb3d83d30f1202341748193212203ec9e085850411220e2798498907b0f54833905c8fa7391c4e18a47026a2ea2383cc3d0c9a317a33fc1750ccb04ec4d6463f8ce64752317d49b2a89169e06c95c90b4d184e5ac8a0102762f3a2d3c6d120165cda1adc35b137604ec4c444ef8ada05d409a9629033d12c61ea87df0fc21edc42f921488272ec4b19899287634d349c542658b06482a106d5f516f9049610686d10d9a1ae41ca8399024a0994209437f96da21845ad426586fe0ec4a2286fb096213bc2d382651452286c3178a0a8b4f1b6c2d3856f2401169e5098a210c7e5312277c6db06fe1bec2b9884910da1f7c82085a70e0e160c9078171240213ba2d3c6db240256aa258c6db288a12c45e594b5141a56aa258ca0d1711104e1ca8399024a0dfc10686b90d9a1b441d886db288a0ab42588bb9170627d45cf8bb516ea237c4708b6117a615dcb5787072da2104c7b784e505de073c0ff8738896308343688399024a0dfc35c86cd07621b6ca9f84b1142e5b1462144b1841a1b44a9f8399024a0dfc35c86cd07621b6c25896c514a6293c50396af13b512c610686d1073204941bf86b90d9a0ec466d8cd717fa5abc56243b187622eec52a8c5d19ba54fc36f96c48763296c1d886df1ebe2df21d8c3b113fe184c52343b18ae64802106c39507320dfc092850d0df608342ae85830762296ca22837f0df212c45dd89ff17162df42b98201134112c62588a5518ba1f4c66e44b19ebe1b7c2588573109220bc90c962118fd12c650e8a2b148e1b7c2b7861310922404a1594e30d0a21fc11c862514be48ec72d89a887631bec286820d0aba0e541cc81250962169c36d86fb0a1a15742c183950732) (q (ReplayFast.packedGroup 6 0xa4364963d0e321f1c2c188d10b5a1a1441788312436205442f81330a2e1b640e1841d0c4a38f423c91d924ce1bf2234c6af0d2a1c7c49f807300e2242436f884d11ee1b2c1be869d2c7a11a437e892b1066192c2b38874909b24fc7a98865106611a634a871f0d9258f438c892b0b0648da16ac6950e3e07cc49f807500e24d2416a88f71ea6219441986c92c7a24ac2b385ad0b0614fc38c869b2ca60f9432b825485ab24fc2b786950e3e07cc039806f116e0fcc72a8e4107ca1b6438c964710c902de34a8397127e0374013801d016e55640a2838526be229444c889105aa229cb1e87c687e7007401489a904990f9e2b7858710990f2603a80732d5e0ea449a86cd1eb50c2e32b864285b301d4038853f0d9a2254b5788a085ab3d4c42e881f0d2a0e5c03a8071037e05c4632889b0a1a2254b57924f1142160c9d440b7804e00740a280b708e2038406f80cf00e601bc00e80290a0e49341958992816f1a541cb801d004e05140e29559116e037403a8071005202dc16a91d904a60b641658f930f8e143491993e522cd0b5634a8397038a037403a807300e201bc013830b05aa38f44d0846902b618941ce83b90f8e14349198583135638bc0b2816b13310b5634a807300e20b5437e869d2106268a185c69500e601c418583f307ce0dca185c6950e3e1bac07080dd00ea01cc038806f130e267c23483e306fa1aa43539265246615049f287970bda4a9c72283c91d9e3c3c72880ff02a502de34a8397003a009c0a281c52ab222dc06f80cf00ea01cc038806f00520cac12680b711d238f44d0830b07fe0df4375871f0d5248cc9f2846b2e690c2e0b8869501ba01d40388027073a0ee43e393510a1a21a491988c927ca196418549a180e601bc4d089ad1c4a09fc71349ad85020a2c75849ab914a4e4445349a98d2a0e5400e802923b24d9a4d1c07300e21a7434b8378934301cc0378ead1c460a14757425580e601bc00e80291caa09544cb499f80ea01cc0378ef51c9e395c13f8e42933338b413f8e2a9327093471e469587121a524c7c4d5086d262e1cf96031e9d253e36e963482db0ccc0b6491d873202c432e82e4817b02f403f48bb8c9a253a34ac98b11321a544c5888e8d2b262c48e898f116e24fc03a807300e2229498986950b0622ec35d86bf0d7a229c44888a106e658ec3899482917715bc7d38fbd10ba216c4328815103e3d544198993114e58f444d86dd0a164f3ca7e841d0956192c45d88968d2b15bc359807500e2262429f939f1122142428686bf06664dd47a9889b0472217436e922310921a5420e85c90c9659124cac1cf0411264e039807110f6506c1ce83731121263e4c588a52c8224fa4c5c027003a05149b7498980ea01cc03884c52465261e039806f1ca92616337947a930712cc352922892e7588c2fe496f8d7a1afc54c496d8c82191c184968a8f8b1f14b1c494d88565c0a2ddc5bb044a179a39bc39f129a1cdc4ae496b894221ba4b3cb45176504c634d869d026123762568049080e2114b7384228ea323740ab4013ab7e004c3a849638aa613c4af2466b89b20bbc335496186322d524afc4d3094213f483580a092b7101c48d4959aa8e585a48dc06d09c640d23ddc5150a2600e2307cc2119320e7c633460d80a63e0406992a908da089430786030c1a59d2307c7bb08c6183a3ddd67100a63e0406992a9044a1eec129460f80a63e0406992a908da08943079674923332445598c9891c7136428048dd89c64e5246cc5b711a718fc3cb48bda7e65c9c2f548ab80b2094a428c57129e520de5e394d519d5205e32b85c5054e190a3f5d7111cb91f8e35a857702764e723ddc63127e11e0e04a8e588eff022c889476d9f5254ec91446c19ea63d5ca4545478db648f2290d4c9152209041218af88a330d7c4b5813b132112c626c9456895f1c5cb128718894f06ec9a0818e893f02341749036882745cc02196e885e339b486c96568533193c3268b2c846f090c9b886292a0d07c60b882f0824b0a9c2e282368017002c1cc8a61001604942098299093e316c0f881351391127e005812519fe127c0ba800b18cd127e14c849f0276104c100800b024a1fac3bf8faf102e4e2cb178c5289471b042c38fc4893f002c6744247826a091a209c00b072a32621f5d3550b5d0e9e0fe851887231b7436f8b7286c70a6c1c8435b970227b40ba8b6c8533002c5e242658f96207c1c7869310a1091eb14971a83e333d47ca87bd0f023f540fd89c682db1afc9cd400b83e205b41238265024a0e64a72947500163e543de878114865c6c667426582da07c40928399072a288ca3a8c7a848f05b4005833503e204941cc8395055a091c1328a231902289448c817518ee142c14c8be31f2a19fc3da87bd103a41043c0881923ee151c1c781a30a3613740ed83a701de474214cc3950016246c49f816d03e2256464386bd066a0e549cd862b15590996005812504ca0d6c0b681f1024a0e64a729475147909960b681f100163e543da9041103a0cd409283990dde0e3c5af9605073a0a641328a0714aa1b4438c94e5147a160c9444299824a33ca132c16d03e2002c7ca87b520820cd41c7839d2c0a1ef43c0881d048e1b7c377856d1f7e068c04c8299094e47dc2a4826519b90cde23d9166853305b40f8800b1f2a1ed48208335071e) (ReplayFast.packedGroup 6 0x16fe28785be921b08e4a6b490b8f8254aa132c3a92c3e161c0ba826510fd09fe285827e9213125c3204905816215fc0e04673875205d433985cd10d119ce0ba856d0ce50b6e1d4833b0d761b047a9949910ba216c433924f039e1f2c3e087e509ca3a0c1a8907901f60b6a339c86d208221821f1c57f07c519c6338867301d1240e31380dc91f71b2490248f78d8e19bc38e48f18b4203a2477c54305e112be38f83e5095d23a61dc87291139181636485a10c0901be03781c28c6b597c31a912c91cb056cb26840291b752e446788d78472235609988d085ab123c16a48d1a49a530448e425d87320972064c5d301921c623c1c4d703b60bb4a2b401d803a1e0a466c01d12e51eee00e87ba919300744ac48c7803a2c7a257c01d095d169e00e85a68c5f007431741f9803a07e23d0c01d0f411ff600e87fc8f5b00743d645fd803a17f21abc01d06ad16fe00e85be918300748114087803a021a208c01d082122ee00e966082ff00740bf422f803a08ba45bc01d2ad922ce00e95c4915b007490b48a9803a5b2a453c01d2d45229600e90a69147007449248a1803a58da44ec01d2c45226e00e962c91330074b124897803a334244ac01d2bd5224600e95f2911f0074ae4488d803a5232444c01d22e921ce00e9308909b007494b483f803a49c2418c01d23e1201e00e91ec8fd700748ee47b9803a3e123acc01d21f51a5600e90ea81d300740744039803a00e2333c5c32a9919260fd81350f7118468dd855e8b9319747c945b187a60a6c18892fc8b5f1f2c2d2cb5f1e9e05c414d86668a6348ec34294fc88fb166496f44698aea107c45d86830d0a20fc9eb4421900e3afa20bc5690a1604e478094e687e714c4b4543e3873202c4a7581c308f6543a1e4c5bd2c390d9632a96c685ab1954106427f8eb217249e7425d8cba02c41714255803a17f41de89732c6e21ca0a7c80728dd0536b608e631eea1e6a070c5bd0cde192206ec6bd0da9033e00e87bb2cc600e205bc6ab00f7007430840798cde4c3203ac57b091e1954914855f1ed214540c340738cae1bf2038c5bd0cde190c375930c80df582c0e240658dba3d92015c35d2ce500a6087943c804f101c210401d9182228c474801d070a009c0148565125e04e4a3a8917076224ea013c029079215f405b401d916e00a437985650dda1bdc49f80e101ba033c039807100de01940158027003a09fc0a2935f042606ac0da857f0afa126416a8075120623bc4988929127604e47148eb31d423aec03d807904ba096c0a6814f08f901d6070802b09320074013814526be07cc03a88d7119a235412a88da80eb0384015849900e20074013814526be07cc03a83651ea621744328815106616b42c1853f0a12539c4974365a6be07cc47b88fb0272486c75d8ea30a8616b213fc0290de6159437d86ed0dee1a54070802b111e226445294b7111215fc2be88970932226c36e850b04fe0ff41ce82d511223d4c90e885d10b616c440a87c1279e54ac20f888d113a18c49d742d58d2a038406e93490b4a262213fc89b127e223ca5b88890d2a038406e81f3036a095444884172692169212acf5310ba219440a8833279e3a5c2d740df84fe34b2014c02901be095416a42d99f1a4d1216ac027003a050406780dd042624fc039806f070a4c4c7148eb31d7a0a242388ec084ab009c00e81410d2a01d403980710da2262491986a926260df41f183df07e6268206fc029016f009c00e81412626033c06e82130b0624fc039806f016e22cc45288ef03fa3f647528e21105e0a0431040b7a626037c2b780b681bf009c00e8141115a22640fe88ff0c4a3aaa05bd21b016e51d445440b7a96e3f644474029816e07cc49f802904aa037c44c88a705aa160c2c384691122226c28682d885ab1aec46840df84aa00a405b81f3127e1a54039807105aa24cc484922110ba21943db883301be21ec92785ad073a23dc2b88373123e0fc41fa83f311ae247419a9511118d037e16a80b7005224cc23480df11ed0b5649f8255005202dc0f9807500e20d943f586bb11a2160c2c3846905aa23ea20bc69500ea01cc03884168fd724fc2b781f3120a11a42d6921b027223c2234c69500ea01cc0388583082f2624368923307c24efa1e4c07500e252ba1b2c93f04aa00a405b81f30d7e23444aa80df927e160c03a80710b0e037c1d4890b05ab143445b853e81bf24fc2c3858301be0374014834b079a095405b807500e601bcaa9865f05aa242c907939f237e520c486826111ca3ad472642d5927e09542c38f5310b61f042c180df01ba00a41a583cd0d7e02dc037833b06a6105c3f591bf273e483c1e442558d2a02dc12a83f107ea24c44528027003a05141f988ef0272268212ac0290d2a02dc039807100de0954481837307ca0fa41f98e5484ab245c4ab869501be0374067807300e201bc1a583a9079a378c7898e5d05020a141b292cd122900a605b893f05aa24c44188695114a15bc38f81f30d9258f449d802907ca11a438c40298d2a0e5c039806f003a00a44cb959b1caa08e48ec86fd04aa177c7b58947192624a2418c2d5127e24c42b78695016e229438f81f307c21b24b1e8719127611a62c185ad105e2054a9b88ee85ab1a5405b81f3072e0b541f883e108d224fc2b786950e3e0e5c07080dd00ea01cc0378027003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3242443ced1110d37be2de9530998319343278b28945333043288b50936726cc6f78a28885310a401c4e2790921b9c3ef87d12961260e2c1865f1305186e2de926f1ec6186a66eccdd16a938963278b489c4338841d483a5184d38865e683a317bd323632789e498bb388468a44198b861064683488798ba32341cf8c1291031b0c38288871101388e24b841a8883105422087969c4319346634c29adb633a25e7cc2907460e945e743098caa464418486409bdf07f40fd8c8a9bd31b7c63449b7936e19344e64cad8ae632b269ac6c90cea55d2689c97f13ca2c5c59b8b49074e2d02627c6dd0dbe313a686c2ab00f9341e24691908b2f12542cb44918f3e124444b4cf58dda0fdcb464cf19cc23bbc0b48ed498c31b7c6304cef85322d343288cbe99af335c4bf4cdd8c9e345266dc6a30d5214fa66bc64f1399335627894848a7f117c29f45358a6a0de2668c65500f9333635f8bca996f28b436a45bfa8ca16fc01c4caface6181cb274491892203a22f8d7bb217203b474c45ef8bde17c42f98f428bdf3c5c2f78f2080fb01f4321430986120aaa655c6430c8a025c03d4ca19de63a2415a8f08993b42c41094c93807e00f40024c8f81ce40f2643c1110a0d3206af1837898ff100c1fe9247060246d2524c57d100915ae2b8856b0af22922518c56d0ad628c2164d60505923e5263bc64d2bd12a6654c8c028d1f05d41d9453790ba217c41c853684ff205413f451b8d1e146a635cba527162eba1f1d38b279e04cc1f14c53812a02441714c07826608e46034b458c622d12626c5710da92dee5bd95610ad233ba621c575199130ee577856f15e530d65b8856f16e930ce1cf8b5f03264832617c39901622f92615c243297130760fd8a50980f4934602c91d0052097252dc63114b52ff6a4c8b7896ff14647534b01ad422dfa575c2851e5529b69bc889504a127065368a8104822baa478cd351bd237bc20385508a3314641af89c08b47168c4784ad5ad7e2c024fad4bf13e928be56a8a2e94a3289c1018a5097f71afc96446358dd618d24b9c39712e5238e07f88e28e6f1af439b49bf81da26fa206c68108190a8e26b82a2841703f4105415381ea054a512c63114492fae2bd8e7c836706cc0a14be58ade48425f1c6b520c114de358853697af019c7f54bd380ce498a150c57905412f2e2b786d489630bbc25847a18a1a1e8218dc04306351036370840c979303ecbc140c3839e030a151c1cf054509a6140826882b307540ac4bb385f25062105c1cf0415240636f89009763194cae647038cae1c0a4fad43913e92e7e608856f18052e26671856f1a0d2e0e5ff856f181d2e065fd856f180d2deeab08cd48b4346042d0889c96db318c3138c5e96cb2a9c3168c5e87c710741f14b618ade2b4a5adcfc3150d2d1651295332a7127ce4f98ae6865f0b441974b33957a18ac66149f993f229da592d6f313992c7e670862d15912b8e3df950c95af19ec7a98b6694bb29743138a58949f19ec60b862718392906520856f0aee293a520ccd70ae6290256ac56714612ace4ee862b14b9299633d8a6515352ac633d8c170c5a2a6a4f4c9e92b15290e5588a430ae63362558c56f0aee294254cd4d5141129963158c1c94bf437cb3f4a5b8892526c2da9535144929561998bd8948f1afc35e8c148a5714ac5eb4a3d88a614fa51cccaf194615ac66649a38d7e2d92497c57128590dfe49789a3196d0d6e1ad837e93432684313862d156128aeaa08b9f0aea2e42502ca0517e215d45fe4a058ae215bc5f649d98f3e1434ad0946a8f0f1e1c5fe85731409275e4ec857713ad28963669284944719ecab88bfe944315e4a7d40b5816a0b724f4cce513d252dc52e473598ae15c461d45178d7e3ef439a85170a61287e0a18004943b026c09d80048a2f1a2c28b47878aee531a0c2c7bb030a1e1a50dc6bf066604e497b4a178f6e5432509d563166615a459e4a0fac9e459c33a8498941b02a42654a0b959218ac67249f180b201740e24931926227c42b98b9e940f00e445695469407547c5464a01a9b225e24ffc5992391276655a857913b1275e2ba89d693fb189470e49f98c562d4a4f9c62b1a35271e3129404938700dc4e3462f8cb618ba33dc9f30cf64b0c31286531c3a10bc213842b111e270a4f9c625280a19ea4e3c035004a3f8432d89c693d71af468d49e999ca15bc68449db85fe46ca4eacad70ade2b224e5c0d301ce141a4c4c9891591272635b85b72b750b7e95b82de938f4b0c3128889115a17924e1c6d10d6e4b0c31285b71c3a56ec31786ab085e57348448e5309e6190a4ddc2772b8e4c124d7c6df189502d605a82e0935b1a9c4d649378b0624da4d6d5550bcd26ae17f96949353193492249a1991e18ac557499f933e26824d1c57519a9268656f862b1a25267e313862d15c51e7e286879e9333083c1fe49938a1a166cad349898ade15d455c4987a0665e024b9c211037d256698e847892af55fc5a8495585ba22ac17049478d76159c2c38fa6926315dc51c467b8cf618b456b8ac9249624c44bc493fa5be13e4a0a493b8dbe22ba49ad05b24a641e233dc67b1a0924ce138960e8cf72ef44e6893119c119e633d867901d124c62b794d8925f15c42b78ca292570bb41184929823e0de2492c3b701d1247e20e876c922f5a7448ac4492d81) (ReplayFast.packedGroup 6 0x5ae4141840d25be160c5db89fb11fe26422ffca750e0e19bc12183350bfe3aaa1d5c283081a3bb451986b907561b5436f8c5e8d73388c96f858314b223fc4db440d9dda10342ddc9d70b7650ac36f8aa6881b2a2c35c8243081a5be439a8caf0e551cd654586b9048653da35cc2830e6a2a2c38f8eed0d7220ec40b926b15723aec4d146b995721ae49c689a2957329d44f786af0da62a4e42e8f350d5e27bc42e8a8708d227bcabb8b9095173bb4541ca8317792a1e9678b6e94eb19345cb483b877a0e5432b866f0cea23143199373113a228471e810105c91cd6776873519de20ecb5c8a29ad7e29da41dc9ef151a33bc41d40dd81ba2a2a41dcaf5048220ea3d4c333066a2a4a3cfc83b0daa090436e8af08e6b3bb456d8eed19de28cc5de8c5f12020a6611f8b4c85073bb4357873505322b4c35d82830c5a29c44c4879f16c90a0e776829915a61cd41bf82830b7650b2141cc5f15620ea4910861d10b60a0c485479f94ea2ac212dc25b0f510a663cf82990e6a2104b5c8ae6928b5ae456048418c9a33223cfc2991dda345a14cc6bb0db61cd4776829914e21e7c5148bcb15711e7e7768a710d761b6c62686db20ba217453d8c772df22b1214cc299150e3bb46828cbf0cae417442e8815128a3384420879f19f12ae661c8e79157129ee2ba8a7a950f1cd47768ae3150e29c63268a710b752b8e51995e9136e1aec383962714b12a1eaf48fc713ad28d6516864d146a3d0c6534a8394b253546704a7b8c9a53b2538ce79187928a661b8e7915691cd6776924b172e28a439a4a67972e28a65db84691749250632b879e908347ec4a3849d279d1cd67768bbc85333bb4420873505322504514867b2d7e5ae453d4941978e0a66420867b20ba217436d87351dda2504a858a710532299a538c67b2a1633bc5414941928219ec5438a7095772e5420f8ba2950f417442e8839150d250633d86bb15da108457747359dda345c420867b1dda1b6c35d905d10ba1edc5a68cef177a1b5455d8cf70e692106776884112822b4eac08d1692831b6c49789410c5a26249259503156125061bf8cef285924beac88b4c90833bb44978eed17262b4c5978a9110822fe477a8b9a9083107c23489411776304c5718840965f2d2c597846916752e4e7768fbf20ba21743db8ed120ba21743db8fbf169a3dfc5c94a7185321b6c82e885d1576299ca858a8c94cf29bc5338a710aea53b2569cbc118363bd45a84a91ad7e2ea2543c941174a107c5cb4a83ad7257a4577857515d929ceb7c89ee925f0a643578a910db6417455d885d125e542c5418a86925f29cc4978a6e952329ec56f96bf15212aee5698abb0ae23b3a7e3d5e92d7227ba5c9cb932a1a2fca768ced12bd13f1613d8ef09f870e5c1c283fa9f7f0dfcb7c8a2a9da3193c768864d18562bb27dcc30f07fd3edeb8293249f67024c04b855e9f570e5c9a74a49873229227d4c23f1df5257e079895e9db3197c76c4fa190ba27ae369905d13d5310e6218cea917b568c45e4f9f8d5e5c5a137c26f00f93e2e3288b56950749145414f85950e2f2c5424ed798064f0c60649858b6e3b5c4c24f7f8ca257a2557c605155d3dc668093cf19d53d9662893cf188d1e7e3cf8e750afa0e642cb87a111420a9416e4f61966e4f3c5a04f5faa5a2e927abd42b1e9b2bd43288b969e8704ec97394310da53cd69678b709d9b2b2476689dc9e1f19bc8c04f0792f22a6c47e89dc9e074e6c95c833517b13c06758922a942b1b7c50a4ef982ea2eba308c48f096615ec3cb84f901ca184277bc50d12d93bd611f94f69ddb3b4c25b4ee395ea279458388fd12fd3b5e3008f7524553b4e23594049da319343278afe94eb1b7c31283a91fbe197c6f7969a85330a6453a4ecf8d761b6c82e86d510ba29d4457864d14dd29d653a865115752aae5558b169d930344aa74b49814a521a4b0cb490ade2cda45aca730ade29c206dc96115c9036606b8095019a036406d93111f0222d275fc88d099d3aee2de866f2da522d696180911169396636595b51cb20df245ac1511c7a22d2038c07112c6038275ac66f2c9d3ac697f8ab6957f43bc87a82e094f3026c5aa49df93be2afc04d8a7892c3258464c48f78c4a398cb4e453b80e223dc337853a956f19dc33a80e8955f168c453432f80b20cba556cab72ad52aae3288c3c95532abc5548aad08d22aaa2ddc5bb15b53abe38f83bb2c611e6e2de866f0f365b4a756c6bf06764b52755ccc30c9a3442754c5bd0bf719bcb69866f2ce65b3c2fd4ea5872647dc751c29b066d3a86583865117ed3a7644684c6995f19345fb45bb8c9a2af213cc65304f232bc2dd4ab78ace15c455b4e998f8221c274bc6dd0dbe2c42728ce5116a931e663c928e93b31b3422489d89c4b38946824e8d8a1a527a032c50b00c93a062798714983f307c01c4e7d8c8e190433b928e9cb7190c32285c30931396628885331fe61c6272bc18b03ce07a438c4e518ca2331a2cfc59f2bb1124e2498e4f8cea1902711cd050c9a32ea387c70f2cce190260fc7bb1c4528a660f8a28921332ac04a807b121200e2726c4f90f2d3236646864f02ea2d022fdc5bd0cde1b1c7b180710c8617eca8b4e478c9e2c1a722cc5f0c9e2c5a721cc3d0aea311a717c56f18ad38b662c856f188d38aeaa18cf30ad23362714cb230c9e)) (q (ReplayFast.packedGroup 6 0x171c5b3835b04ca27ec5bc8b5f073e32341ea819711510d6e3e5835b0b4a2de21adcb8b13da38a436d8b0084ff522c4c1941a84cb0d6c5c541858d761afc45994288023004413283912b19004613286250022245429b40118a8e099413f92c30a6e004452193d31f7a53f442e85cb0b9a20547b88f5f0c3a3d92008c5bd0caa15ec428848f17d618fc0088267054e00e40c28671111a283229bc62713d109fe132827f0723171c312891684ff0994316827f106e278213fca43244250b442e864f10f9099645f827f11b2099434086bf0f0e50aa132c8d904ca151c35886d310ba14dca7288490dba1b7c1c894d5188114de32e848f0f5a083420e93d5148214da46cc8d90d7e2a6246cc54704ca1d543698f0310ba3c943db905b048617447668ed687231b7450a426584ca33aca6a8a6284ff22fc46189310a8e09fc1c848c58b7a19bcb6484492ce651ea1c8c66d083a1eb41c8942a8f5b1c7c1ca865d0af6123c9ae930725ba1a5c34c80a90c8e0a943d6427f8d622e945b38b790d7e1b4c42e827f0eaa2eba461c265178d22fe45f96bf160e5574a7b48bf84ca22e45e385470eaa0e445d5942a9173193c57a48b3ad7e2c2a454c6b110924aec1c882451d2d2146057842d260d20ee9be8ed926010996428883b20ba21743db826518563c1a132c9fb175e2edc1328b78910b417442e86db115e21f63db8ee290a320ec6068a091822161c47f899a909753944fd8baf174a2edc9c5858718ca064c2d6483b9076151c286905d10ba1f2cb35817110c228645bc94d5188d20ee3c38a0916ce3d0c60147e3896648a432f95b8878f417442e87cb078e3a0c32f829b24dd151e2e385468aab53dc65745478aaa18b42a38abc8aab15540cf823929ee067c11c8caf26c115565cb85478aaa28b441d819f047219349b085470c4a245456945478db6151c3f18a089077067c11c864d20ae28846544555a49219342aa47e38d5e1c9c3f18faf2972288a3cdc33514a91d9642e88670f6e1f2c3f282c88ce72214a45439b8db631820cfc19f1dda28cc76241ff80160e6a0cfca2d0ce607fc33d879b0eca067c2aac5550db11e6e0ff867b1dda28d427a419fad72067c09d8ab48ecb2f8450846b982760d242e8942e8ce7193433996b913ae193433996b903fe19ec336841f03fe19ec5f08aa08d0716f445946738ce629cc0ff867b0c9a19b420f8ba48ce707fc33d864d13de1a0a0ffc1ff14e619cc0ff862d0d721afc369885d0f6e30ac77686af09ea2a1a35ccb5d195e5ae2339c67314e607fa339c64d03fe18b4b5c86b90ce61d9235cd5e900e22dac5ac86df0daa3aa44d14689853656ca0ffcabd00e23bb432686890c4e214435c891913ba2a6c57081ff2ae619bc47b892f2ce65b3a35cceed249107fe57388c3117e07fa344c9d70c9a19b420f8a950eca1b7c55046838cda107c542467380e22e1c10a838313ea36320ffc6af0db635141d28f6f03ea07fc7cf887d05de139498c466d8d5e1a24341868125b117f6b5f8b4a8aab28b43578a9289eb29d45de419f833e1a04346939a89232e8c55d88b8806300c424844a78ad628ba0c2c021030907e632981f886cb16f41b244938b86124a206c56714610eae2e18d06871f1b743394255872a0952141c0fd1ef1061606b8184819f3ecc06741f981ce236206ec33d03f101c614180dd2d6e0a0c06e9415071e0c0c49f8eed00e20eac1cb840d0cae129c454820f1062025417144a7864a505418192df25c2168a206c28301ba0e3ca0a8eed06060ee403883ab25be1b2c1cb832b257e42cc1088113020a042c2fe840d09ea07140dd84a70de6581c2aa89ab06f913d63199491263a11fe2928478881b0a0c23e80dc871f0a0c06e94150cde0a0c7768071075603741dc871f1cf650540ad820f0c662adc06cc01f01b10376141840d0cde0a0c06e838f08fe103419283bd118a2ada23fceed050601c41d5839701ba4bc41c7840d077a11fc3cd8ab688ff0eec35c440d850603741c7883b0e3e10341de930d0cae5c4c78888a0881b0a0c38f8eed00e20eac06e838f081a20ec94683df07760ef40c8863304f623147828f1f1dde22842688f4b05f20ab437f865708fe13c434a84f50c8a3d1cb2e82c501fa19b474d884b008e4ed223fc4d11e960be403586ff1e9250740e78f7509ce59747a389490cda03f423f483b881a0a0c1c78eed00e20eac06e839725e21e6c44e87a98e3e34d23cdc397042239d405286f72d561cd60e281212bd91ae62be86571cea3e4c96e86970f5916ee3509598871f03741418eed00e20eac38f8fc3064a460433788c52d622ada06ec0dd0d723bb414180710cde19dc1c783850e690e3e35c82831dda19dc038879b07550376776828300e20eac2be86b90cea19bc33b883b073a23a406e83850b750376677896f01ba1ea4369939b10ba04cc3e5897314ee05c4392838f154920ee33b879b872e1c7c7e1832b04221cae1c283fc8d731034776828300e246041dd86b9070a1cac39aceed19de18cc2dd8df5155a25bc36a472b8b7a1e6cb6996bb2ccd1ae614185ff8d9252122ddc27b0c6616ec7ee8f328b7718cc7e240dd81ba1b7c53f440d85061c7c89640dd96b60372038c71f0cf65a6c47b86c70cde16f4b39871700e2190c37896c287573bb42dd8283081a505477683ab0bfe) (q (ReplayFast.packedGroup 6 0x1ec1c18441041a08862e3864f1172335ca6c8b36841b1b6442e86b110924aec3368df5009a117c23b847111e107d69ba8c07270d06162478221041a06140b681f4844301ec36c885d0f6e0d543e585c7049e0e043198df51e0a259ca15856f180208845d243558c9e0d5445c41f5a9fa57a436f8b7d2d7e2c6a0b6c07b030a1b9437181f502da2f3c5e5888684435afc03d8b1d0dc600440c885c7088a2f2c58182211625111658785a515a9110650996bf0921033e2be95a1019d10ee24684250b86552a201c50d0ed90fe62828fd680f701ec1c8c62d0b8e492c4bc862d0b8e2ac47a9885d102a1edc58f89d502724d8c2e7948e82e70e5c2bf86550e3e514c1c884af02e5065e31685c724962ac4a618a7682e7083c10881970caa0e5c7b3817307f5065e32a857f072e1c7c7b39453032e23321c8c72907210f1e32a848909da5cd21c8c655072e1c7c1fe8f6707210d4e222844085b719541e4845b0c3509961ab8e8080f7004413285c700f60d4c16d82078afe197496e83970e3e3d9c7b680b1249a5a3409083c7040e0ffa1e3d5ed09661c4c914435380f61c7c00882650afe0e5c2e383530422224c1c283c70dfa514c6f988cd0c0a18ca1a9c011072e01ec38f8353079b0e14201435380f60d4c0088265072e0f1c1e680a71f5a044c7eb878f024256b21e6c3bb06550f1e32a826487230ef41c880a7032e23a21c8c57f072e0e443c7435380220e5c03d871f0e55081ea2987190e2e07a418186950f8e155c265407b80220994103807b0b8e0b6e1cb857f1126083c16d832311422234244825085b71974058857f25fa247415382a504a610b475f420780220994103807a847b11ac2389378840f4934058857f2d1a048432e82ad072e0f3c0c896092b5a0514af78051070a097473a94eb26f200ec15288c1038e11c47778cf1040e3a6a0fac1f5047a33345488b3a80f70994008872900f607cc1a983c70b7a1b6442e8865106610ea03dc72904ca1954008807b05b50e3e2478655014e14149db42db8e5209940088397070a0b6c1c78c7f07f2099c8598063079910eea91853714262c5c57a88150d6210ea29bd6bf092224ec2a343c78d4a1954247966b03524c1c23293b686a70044108820f03e609942bf853727a60f1c509835328550f1e36c886510662174b5f83c70a8f2dd45be923916e514de32a848f0966099c1848671003a2294011879700ea157c993930285b7099432a8011072e0b6c03dc07b1ecd0b6e008857f05b60e3c247826720b2157a1f3c655091e12cc2aa86710f2d01ee2de95230da6217400882650afe0e5c2a386a5091e59acad48183079a02b403d438f802215fc35886d910ba205440f83e72d7e284c1a992cf071d0f9e36c885d103e2054008857f0a6e0f9c1e3c93b19a60f1c5c0453796ea14dc5be45558afe123c0c0855e8a8f548c0088547103e205435896bf14260e3c21dc43b259e17447b043e795e62be457783e715e1151e45c93d30922480229bcb7107ce2dca248d4dd17490f362bf812f07235a3409095ad260e1f1a1c7cb1116262c6c1f38b0e86b70e146f943559c8e30ac53b43538b8e391472383c716ad0b6e0f783cd060e0c3c93742658db221743db80710472099441c85550e15099613286d910ba20e403882390b8e067453a82db1456490cb398ebb09210b6e53a85d92486195cb648aba84cb01c411c8a6704ca4d82164c03728a909962e38a711081091e7ca88471d8508f62fe8bba83eb22cc5b5419d849e01c20cbc655156e5bd20b9cc8f045e21cc937416d90aa260c9c84011832e06740b68547002219540b988c50c4e171c4d08a5d18c60e7c3248b2482e7065c0ce86bf02da171c00885470d6207d411e85bd048e05cc9e98265073e0b243ed8d0116be21a42b687d10b9a1b9a164c62d0d620e3c56842658b8e2d920b9c5bd16ca0e7c324817313a5091e3588c3119360e3c1d48c830966099c32f829b286508f6008819d02da18b431385c71342346c16d8c62833b06740b641f5ad2205b20b9c5a502e612ca0cec5c71561065e0b686250022151c4fd8b670d7e0674ac58b8716f2065c73187cd04b21f120cec01102da189c5b3862d170e2de416d8bc682e71f4432f867282db05cc35f86d310ba1f2c0fa819d02da04d400889b11866269a0fac19d00225afc0b994f7048608f435f86d310ba1f2c0fa42218d7e1b4c42d87c110ba1f2c0b6839f2c723d3c756920d0e6608840b280fb0f4a1e2c30b41f58d7e289c50c8f4f073e48343d78732833b00440b9854713f61afc369885d0f96065e5c38b790b4a3be45af417396ce05cc5048bd900222fa42a38755181a3044123899a82e700440cb82ad1186067435f833329ee05b4369824310ba216c43387cb1eaa1f043f2826502e630cc63486bf06aa4fa4a458f8928363e8c07d82eb09ca07d4489873882e71afc369885d10b61f040b68c3119361f2c3db88fd06661afc1d48e8310c254ac1a9822102e6446c3d1426580221afc36988670fca21743e594f70472151c32a8a271432002ca58419d9186067482e8c22833b06745048bd90eca308a0cec01117d1065e00881850da6217443387b70f961f940cb96bf136a09940b68b2307aa2794619819d110a2c6a132cb0b13c62bf41648afa832f00440c286d310ce1f9442e87cb0a8e) (ReplayFast.packedGroup 6 0x1a6455b84b2892338bc62243d38b7a3bda106c20d2a790d8e0e1829b292508361b1870b04190d8e106836312c109fe372827e86c721fc2b786e5174a5ae44ea420d92c2083412b83630eaa17421b1ca430b5e16941cc85651162170a106c20d0c9109fe24896b90ce508364b0887f0dca083461a96b9154508364b0887f148602c413f83990aca1b94106849126c208e43dd420d92c20d8c521887f04fe1b9446a820d0472415c16a8bb486c7290c13f836311aa2eea1b1c39920ba20f41d1885d10ce07cc3e587e5120a0f4c188817106c64bf246ac3350db24be4a3888d510cd21fe521842912dd09fe13f87288f7709741c9829b026623440e194950fbd0e4e7ca87b520820cd41cc825d123a0a6c188839328b205c40f989048b5f31242b78c5a86ff1eecae1803884ff192433d8a4304fe332c214816d16f509fe33d827f140a16bc1bf8eed145608e472194b9097e26241cf87b5050e242a2d7c27f0c5a262213fc67b148610a44bc816d17062e24a78827f18ae16bc43f4979948610a433d82d516da5bc40b681f1073e2e0a123c1f3048d10b601c842d098d25c60c185152cd5110632b839905ca44ac055844092df33842b78d0492db08e44e3494b877a5ac2314c6291c751fd644790aa8cfb3ac433e45cd8afe09443ac855a885310ac11e8e1c802b15fc35b85c901620e6432d85b7224a4bfc21496b5002a58248d48211041e4bf415280e909124c0c41b922a885316dc21892ff07321fd492689050242173412e84b7054e10a22e6d2ff0bc2173446c47f58afe196c35b91a90422083c48e92fd0bc20a94a7588c126f1005697f85b7016215fc1cc865b0d6e5ad4b0491a90422083c97e87f5002a38c4ac74949ac5e1ed440e904123ee3a8c90148d584721f9446a45b18dda1bac1cc80a52dc230b20f8c1f102663e543da87b720821f7c2d8915e83e315fc0588399249a070c0f981f091630e8c05888b10fbe1edc3e58f9529123b0a458d5dd20f207cc1888905123a05c445848fd8cba22340fa8a6c86a32234128425b86a23a0c2c5825a8e5715cc09a88fd03fa1caa28dc8190a350cde14d83370a951ad635a92ce8feb252c33845938aae599a204c409094a164cabc809e870719ec03d8382800f138c2fa87f5267a006400396e9087d24c68b9843d1e7e17d478a4929872a4bc248fcf8b199124661278db3122b2454b4f491793e2093248ac915177e540457b491595ba2efc5a748ff872e1adc38f873291f31adc50345778aee3d0a474cfc11f29214e36183512b4a214a0dac1b51ee517a62b781390bd21edc40a88e88d7320543db96a10aee1ae247bc23900e123c609a81fd2c5521c61d4887091d30d1434994e68f5b1eb464848d98496092401c48cd992601fa461c7990d5522fe44881628f3308a43cc48778d563e1c09688ba8fdb03d4042469180da023c26d90368d1312b4334c74b0fda40cc2038845084617b443b4051838a07040908050888b11145408b85047e2c82314ca5103fa30746444611966a533c5d045f78caa18421e3c6910d1219a20fcd16703f24a3a059c42b096e16dca3c86590f2e459c91580d50a060f1c2638059016515562aa80748b6718a42d985f691730b0c12748b5895a3dec42248b381a603441e148a990ba216c40f8f55107503c6078849e84df4adc13782de910f134c24e9042910b21143f98749237a090446e487d8ec21fc427094d3277121ce021807f2dbe03d47754869a4ee0c0483847a5838a1e940e148618eee038c8364847a64a12621b6c06700da397a09fc36d027e223c494483789da19f23edc4f921e51f1678b84e11e391ebe33d88548f5b2b6c18c8b4c8b4f0804afc4277885e109c444815f0bb2169c13b47a583ba1dda2ecc6d10bb11e7e2478bb08f1f0cfca3045478a1a1adc2db85468f0f16dc259476d844a0b7a3b2c5e50bce018446447338afe4432358c6b113511cae7d881a48e53342c385c56f19d11a5659c813b13cd1a069bc8251083a11ec76346738ce62b142b48ace8ce7159c561466daad22eda324cc890ade31ea31fc31915e917f62e389670ade18fc12085fc8c7f22d41218c3a8c37186c8098a768c3709041228a8c8bfb091454244a7894e17f2302c52322d517f64b8824312f5132632b85fd099208e417282dd01320a6c0d2920922bd17f63da87bd20821e048af81a50536026488e45d9867e58622e8cd0f0ade33b220dc42d015a4c1a1dbc397076e26621a9c65506a6123420d45cd891a53aa2e1cbb90ade2e9a2d2cc7d0ade322a2b5c6db135d151e247896c881b15ac20645378caa48a42478196894f0914aaf440d894e103465644cb959a2b6222dcbbb0ade2ea2222c5c71381009eb738026875710941d5848d05960a9474e42d38cba0b4c0cf4441854e033a1aac09501220b82196c50d123d091e3db87cb048d07d62bf80ad289500563388014832f3934320416d80f600442e3816d032e492c0fa8ab0832f065c0b64221891a00e20b6c07b0022171c0b680b10442123c983846504a108861069411016215fc1cc927b00dd083605883990caa15fc602825d123a49340e082a5054e4674090832d11f24c8c2674185a0fe38da0b6c655041a06140b6820d0db2217422086b12d722124340879e82db05b4106c6e5044105b61aa807b070608343aa816c86ab)))) (q (q (ReplayFast.packedGroup 6 0x42408780f102263c62078c1091c96043c78582a3021a3c6c26b80eb003213f4405874910de0ac41bb4019821e3c2c084808900da043478d84d701d6035406880cd1b76126c256863d0c723c54784840f266a0ba400c87a3203a1e9c82487532652132c0ea8ecb00c23b7409388be80330ac4174806d053e496c10d80191de622ec9ec80f103aa076476e81271d950e3e044806d021a3c6c14182a3021a3c6c26b83d31c96042c78582e91e120e3c406903309210f4e0e7810d1e36135c07580d507a6203441384fd093612842568f191e2a3df499a43d380ee07cc0868f1b2066412471c876702d63acc08f8e6906df56b478a42a39e420dbc785810f1dd201b40868f1b07a640ec4068809093e209433182a2893f40ccbad43d39dd2022408682831e350dbe044806d021a3c6c26b80eb01aa03446dd831105de238c141880d1016202477490490e9220d4118877f0212132c0ec8f131dba392c0898ecb007a3c6409383d3093612b40b18f1506de394c7c388ba8823000c78b8f1d08223c640808e4b021a3c6c78e84b3093e3c52259c88710161ffc735449f9e32102c0818ee9039e0414785806d021a3c6c26b80eb09663c249ec849e8967016c78c81050202043478d84b309960b2c9f585e11761132e7258e552eda3bca259c40b021a3c6c26b936a88af18f47904411820a3c2c0868f1b09ae5d8c0818ee900da043478d84d7101a202481984b32816030a001cf1d0006115c78c84111d1212ce08284b288233c7400184571e321044725810b096712cc785441188ae3c642598f0b021e1042259c2ef05d20ddc790441188ae3c64062810d1e36135c07584110e761d1441288132061104603b841088af043478d84d70966203440590490ffe1d2422b8f0b020a043c0858e891c9610462088e3888af043478d82ed05d23c4c2658e890a0a3c5422a84df08ae392a282cefd22ba15042a1819110063b7226fce6f1c6d132e784810d1e36040472584cb1e3e25a477982cb1339132e0868f1b08aa39ac78a44b3821a3c6c07584fd09423a2408297631e15000e0868f1b1e3a135c0658e89020204140818f0b071e392c774810d1e3603ac2088067101a202482480c3000601fa1c7c10d2ec63c6a065c10d1e363c7426b80eb011214b4765806903b2032a089ce4b007a3c2c0868f1b09ae034c250895f227e0ab41588e55251e3c22065c835019620242a084fd0936128408942359d660e3c78c41139eea3c62086c0eb020e04347448e4b007a08d4089807e871f06440ca8edd02424f221bbc63d1e11044e0888ee906ee116478b87410f161cec3b08235071e3c840868e4b00ce044477481071d12044c78580eb0966136c3e28f190a523b2c89390471dba045c9f2941f0e2606448728f1289671cec3f8904901e23c24248d65707eb18f478c4235821a392c03381071d1200f404481111dd2044c78580d1019a36ec3b3816b04ae3acc08f852d0a523c5c3e28f1d039e0fd439d90490fe22f240789173086e3c4c7848f15080a181411a805f00710fd6075808108e239ba1c7c10d1c96041c744803d022203ac1fa8f1d071e01fc22dc5290ecd0e3e22d8f1709c60fd478e81131e160bbc0868e4b00ce041c744808902223ba4075873b071e20d40e48edc88b70fd42928f1c87eb11940898f0b0cbe04347258067020e3a240888ee909ca073c997903320920fd2208c52d0ecd0fd67258e390ece14b44988f16871f1cf43a4873b08ca3c540898f0b05de04347258067020e3a2401e808902223ba4075838f179220d478981cb1d96049c1e984a51e32155c0c743d3813e064494e438f89c6137c78b8f190a0a4c821bbc1cf039609fe78e82678a523b2a12bcee91c961d9c0b58ffd1d6509066b586fc841b1074a7541af891e19542598537032e1e5c34d855f09da06bc892401584fe38ac4ea83771c5a095c31282672a7a195410680150dca19244b78cbd074609043ef87dd10721f2c7aa83c70ba9099ea9e848f041a00543c391670cbe0a6c3248319197a0e8c3ef93590f961a1cad942579c5a27541338015063254f4156879f04ae0ddc49a866c84ff54f43aa8e2a84cf1924106c20d2a79095e00a82ad0bfa259c2b78610841b095c39483d30cf60e3c00a82ad0dc61b94133820d09961aec7c296bf17ba2d84308426784ae1ca41e9867b071e09fc82e885d0f6e099c33641bf87ea06fa12bd47904ad0f9e24781f887a738ac12b8015055a0f9c37586e9091e1b341e943e78e5201ec521839712de1adc399438f948638ac38f8655091e0e3c2aa8f671ed2190432395a90039095e12b89d484ff2e24b7c845a84cf005437296b919ee124212bc2570e5225bcb7c866c84af38b452188ff06ee1ca400a82571a1218ac82e885d0f6e33dc3364257948638ac47f83770cb2005415687290ade3394b578b9f0da2151a106caa30ade2a8200ac26704ae0834521953d12c2005413f8b7a84cf290c106953d12c202c432e8015072e15942478971260e169412891070b5e13b42e6934f0822099c2e183e68b9b02c498380150d32099c4a085c3854e516a1f3c65d091e234c12880b1123a39d467a875907cd1046353869f0b8a18ec208825c8b5f02c49838971091e197425988170c8a1a9435386990d3e0a94b3585cd082209f22d2c65d040e172496e8211041e) (ReplayFast.packedGroup 6 0x13f44058809101e1d243c580c50416027c0008047007a030c7798e4b21ea3c2c18a80a2818b042c75980191dd203140688191032a0622078c10d1e3612b40788f148217043478d821b1e3a006477485a909ae03ac022819b07a63c54078957d013d03c6062810d1e36035424d84a1266a3c6200cc00301aa03440698831021e3a247858019055a0ac478480a184660aaa00cc0190e96034406980d510623a240848e4b007a03140868f1b01d646f44b580a11e2a3c6424d93348033042c75980d101a603544188e890212392c10d8f1d2066412471c81671d9614b478b80192cae03c2085c0d101a603544188e890212392c01e810f018a086c78e80030d461aa40868f1b019a36ec091851d1dba075408581130452231c20281d9132e094c12685c70bc20ab478a84ad237a1fbc21141d98006044c11480d101a603544188e8901120424725803d021e3c2c0868f1b04363c7426b8e370be21cf417782e90e923c8478482ab0c7a0ab44b58f188227034406980d510623a2404481091c9600f40878f0b021a3c6c10d8f1d09ae39547798e370be20ae439e82ef05d21d247908f0912d60fd2085c10f1e16034406980d510623a240848e4b021a3c6c02e805f1caa3bcc78a8e37057241fc8de40c58436000c354810d1e361504062810b1dba157437b86fb0af6044c744819503323ba47598109021e3c2c0ec805d00be395477982e51e2a0ae42568a6e83b3000c2a080c502163b740898e8903323acc09191508227000c2a0810b1dba03140c881031dd2064c75981232e51042e06281910006034471f40c5821a3c6c10d8f1d09ae03ac2828e890112042c7748109021e392c7858067007a031400c8f17022614b476583132d1e3b741c781d9013a3c4c4958746862700f403380890ee61dd4824874d21e238dc189809c83b3043c78581091c96000c772838f034e21e40b38eb28227086c00c8f171e3a0764065c52d1d9503160858ee9021e04242828e8904363c7424f80c50196044c78b80f181e23c6224fc0eb021a3c6c10d8f1d09ae163c414880f0a01042e2828e89021a3c6c10d8f1d09ae000c07580d103e616a40e7810b1e26127c1e98f150b1e20b43c6820908da1d9a1e9c4ad2afa4572085c21b1e3a073c0868f1b0b5207cc2828e8901d6149c104820b07a23c2c0858e4b0ece14b41e98f168a4f086c78e81cf021a3c6c2d4808909ae03ac3c2878d104a204c2c884fd0e0212847908f190c7a0bcc065883500da3c5a282c10d1e36086c78e84d70006034408281031e163ba42d481cf0822127c78983d104161e14412858e893f04a41b381628823043478d821b1e3a040c77485a90202392c0758ecb0ece185c3c48785209221f443984111e2e115478a438f80061a8c35480d31b760ab4158849e8437043478d838f1e2a141410d8e4b2dbe1cec3f88e6909651416282821b89660e3c78a81011d1201240868f1b095a39a43f987ff0e92086a282c529071e3c540868f1b0a4a3c5c06a80d101a61d9c4188e89095a151a1c7c10d1e360e3c26a84b38a4a3c5a24fd68b1e1110467258e390fda3a240828996871f000c0868f1b01a20e3c29285291e2e3b2c208846d1c960a8c9a28ee91f1a449c76e8ee524ca08442cc95fe882311b40018e4b02ce3acc09195ac871f3c4c06680d501a61044774884d1e160bb41c78e890212392c01e80670112000c07585250a523c5c76581d700261d6c85c81670ff6395475996570452048c45d8f1888231044241c46d1c95104608682a31e350e3e08684111e350a8e292838f1e2d08d62698f188437040474481091dd24ec475980eb01a2027c11a8191032a15040c4c1891db9000e0868f1b01d6086c78b84831d12000c78a84ad0a4d0a7e28284fc800711b42418e89021a3c6c10d8f1709aa000c06a80d3019a392c24f8ee9109a3c2c25982a30a8e0a7a265c4cb0e95151e0868f1b01d6149e3978505901a132e8198e688967033406a800301a6086c78b8483093e3ba44268f0b1c963a240868f1b095a3c54259904908d6137a259c49b0006120c744810d1e36128478c84ad1e2a103c2c98edd12c6033406a80d304363c5c24f8ee9109a3c2c26a806d1b76149c29486ab1d9618e40e8932f1e41127e725810d071e3c6a248cedd2d123c6211ac0eb01a24ec404f8e6d0469120e0868f1b0006104610d8f170202392c0818ee9071f14a40a98eca86ef1fc4734421b8a4a000e0868f1b01aa03440698f1d09ae000c2d48ee9021220c40878e4b1d123c2c00c8f170436117c151c10d1e3603ac93a84de8437000c00c8f1701a2034c06a810d1e363c742d48ee910623a2425684531e29006606880d301aa043478d8f1d0b523ba44188e890212392c01e810f1e16086c78c82a3093612b400c8f151e424cd4177837726a611ac73743779e3612b478a8f0b055a0ae4158809b1de63c24030822727d6033c2f0899713b90a8e10d8f1901a2034c06a810d1e3616a477488311d1202240848e4b00ce043c78584d705460ac4784863d1e420bbc25894270b1a453440842a381a2034c06a810d1e3616a477488311d120424725810f1e1621bc3a590332092137c734829f88d63c5210dc10d1e3616a477480d101a603544188e8909ae102c0868f1b094203ac24187e72179000e78e80031e2e1044744838f1dd2)) (q (ReplayFast.packedGroup 6 0x101c2388f1f02ce3b2c29487c503523b7406581df007e022c08d80911e16265c07b8bd321724784173889b0bdd015601480768063000c7748001042643bc72580031dd2077c02a8eca805300a487780031dd20004018821303be3b2c0148e4b00ab059c02a403180623c5c26a806d0052000c77480011b7606440d881a9036e3acc76e811b0146392c07c8167007e3b2c0ef82170196030c78a84070a523c7406b8f13086e022c3f990330ee240dc8b8817d05ce3c842a1883109e63c6206bc1b7007e594c8db83e90a5e148c2a889971caa01642ef82d72289032e0ea85291e39030e1e78e4b01f2022c6dd80c32ca646a47898f0b0e5a0bb478497bb132e39542f08e668187016c000911509863bcc9579255059e3c2c72a96771e11028e877802881433c5cb2b843d1e3213a42f74031805243bc01480031dd200c402ad1b11d6500c67258167019500a674480031dd2030c0ee8edd014201547658e4b02ce3acc08e81e11e26028c06b803100d203cc0a18191041e1cb40148f088143028478a80011f39033625088ee8187028c0018ee90eee028c0018ee907ee01547658dbb0002028478a846d1c96059c75991851e26075c0348e8901e6084c0c881a7239a3b7408e80c31e3a135c0ac872d1e3218dc78440c381e6022400085251e2e13543968f0905fa00741ab8f211e320bec398927e80ab14b474480031dd2077c02a8ffd1d660114af78edd0332028c0b1802d006203cc78b806d01865b8c78c40c380063ba40ef8ffd1d660114af78edd0332058c08b8033236e3c4c0e9872d1e120bf406140558146000c774918502023a240508f150146033407881911d6601142ec80031dd2077c3ea833d0a5a3c7c96180011e2e5b8c78c8895117601547788e4b23be17bc18184f321ed040674480a11e2a028c06680f103223acc02280f30112000c774846f1c96019c29685230a523c5c78e87c52dc63c6404b840f0202461478987f503b60bcc0308835194249e2080c1911d123acc02286d100063ba46dd82fd255a46dc78981db018503c60018ee903be4352066c0a1018a3c52051c0a303223a2400080a11e2a3e74725803d1e1603347798e5521fe41fcbb440cd81460644744800101423c547ce8e4b007a3c2c079806108d6137c39e8749137e027478482ad2111031608f95ac8147028478a80a308d63c7a051c00101423c547ce8f0b01423c54744808909f6000c77480011c96566c01e8f7308a61f1410981c703c217c41768f1281433a24256841d09f6000c77480a1014603348c280c4819b000c77480311c96019c07980891b76461478980cd055a46f43a4886107ee0fbc07890d5038e077c3a98ecb05e6059c1638eb303661bf2078c32300063ba41f783f7055a46f43a38f13006236ec10788a101e20bcc17d82c71e421bf48e6889909e606ac7598f1d1e32440476e40f19e2603cc04480031dd2000441a823103ae074c78e8ecb1dba13c409388972c1503360018ee9230a3c4c0188e4b00ce03cc0448001019a06448ae87470fce0cac85982e7106a08c40eb81d31e3a39ac7658edd27063c62066c0031dd2000464e40c59e26024c04a80971dba3c24263838b120d028e0508e4b1e163a2405184ad0e962004406886f284e0ac47908f090c7a5ea478c40a39e16392c819904909be117c7348f1681433a2405080531de611dc78f85cf014602de2308f16814712b4024840708460ddc3f4403189b2135c79088991e39000e00080031c9600c4765816521ba3aca050c0011f0100c60018e4b006201de2398f1a806314b423685291e2e3c5478e83711cd100668778e88800707cc03b87670a5a000c03b81f308b605ac75987670062050c0f5819101c6035c78e81cf023e03d4ad68f150f8a3c5c08f8dbb0a4614bc00c8e8900ae02da018c0a100ee07cc22d816b1d661d9c08f80312aae3a22018cedd0f8a3c5c78e81cf01ea065401e811f0116019c00095ad1e2a45cc20487f3206600c478c40a180ee07cc22d87c51e3a073c0b58eb30ece047c07a81e502923a24bc28f17023e00f40508f192b5a3c54b2b84a523c9028604481e5023e019c00095ad1e2a45cc3f9903300631d2481b915d05ce230478d400380ee07cc22d8f1d039e05ac7598767023e03d403380011b761aa435180031d12022401e80a306ce0cf478995ad1e2a14b478b87c5018a028476e8093031e471c0f295c1032200c446080c3118e3c6c65093da81433c740e780f5014103161739037206645ca061c089055618f41568f21013a0bec39840a380063a2403b81f308b63c740e7816b1d661d9c08f80f504ae44a4af7852d01c63b7478b87c5014306541b780199e2600f40448067000245cc3f990330e9240dc04e82ed055a0cac785400380ee07cc0b58eb300ae1d9c08f81448003033406880030d46006477480011d12040472580a3032202840b582571d66015c09f40a180023a240808e4b020a3c2c10d8f1d00323ba40868f1b01863c2405082cb1caa1fb413587448187019c04682e90505028600180d30141028e0008e89020a3c2c10d8f1d00323ba40868f1b0b52135c05193470f19028e0008e8908220414785810104363c7400c8ee9039e043478d85a9000603ac068820b04120f44789836704ad000610d8f1d00323ba40868f1b0b52135c075808901e2) (q (ReplayFast.packedGroup 6 0x78c41884f91e420bbc17a8f0b058a3c2200cc1d100523acc00193ba8013006401e8f1b0b52005c78c800300123c5c0188f1500ae118472540318012114c78b40098062002478a4031802e3c642058019007a3c6c2d480fd09ba127427e880d2066263a004c03d00623a2400c8f1b0b5203f40e78003000211b423580090f1220340248208807b00640e780171e3200a4759800308ca3c54025803d08e611647258f1701ea01fc8248690807b02fc0148eb308ca3c5402580171e32000c01e8ecb08e6392c296809f1e2d00f62328f1500523acc00c93bd009e392c0148eb30232005c78c84dd0006117401e8f16809f3e343a080bf00523acc2328f1500960212024c191009247aa00cc0191e3900c60148eb30336011200cc5251e2e005c78c80291d6614a4b2b80a31d95005e0278e8900323ba40148eb30336011400b8f150096000c02a849b0061013e02784b91e360064774805f1e3a16a426b80fd0936028440484fc80bf12cc00c8ee901863b740e4808b016e017c02784b91e36126c04b8001018e0b9c07481ef1e260bec22b82f2818f13540369582818702dc02f804f09723c6c26a80191dd203f404b8003000207a407482e70a523b2c0e58012816f013c25c8f1b002e3c5426a80191dd203f424d8f1d0b520a7a02fc04f09723c6c26a80191dd203f424d80291d66000c27884871e3a017c0e785a9041213f40c8819310123b7443e94771d95013e02a8f1b00323ba400b8f1500523acc02785250a523c5c76584d522e6028e7c793bc809f006477480551e3603f400b8f1500063c740e785a900be08240c8804f1c965b7c050873a80bf02843c240198002017c744801909ce12e428340199e36005c78a800301421cecb6f80191c95028600b8f150fe21d8473480b71e2d006600c805f80523acc02f8473008a06440cc831d1db9017e04c80171e2a000c72580ed0142149478e805f1f1a098a050ce4b002e3c540148eb300063c5c466873b0fe21d848b980c70f8a4eec133403da7721dac3fd9172802f00f400b8e88813f5bac03f40459e3600a475980450006028c72580a11e32128404f40b78a4a017c78e40a1802e0282051c46d01433c6c78a8003232a392c05b80898996457202fc0291d66000c296805e807b114c78b805b097600048f592af081e00a4759800308da11942358e4b1e363c7c219803f01f21354a4d807f0012021c39d880d022e1fc405180a11d9614a4ad04017881e025c00180010112114c236846508d63c5c725836d1e363c7c07c8e3909aa002439d880d0fe210dc21e80170bde028c2798ecb0a523c7401e8ee9018643da01ec0291d66066c2d4803c818708bc17382311e25028e00193451f1a135489393b91dba3c748628592810b000c03f405facb63b2a02bd6df215a221a024c49b097608d427e403d81da000c71c803d0e823c743c589948053017c00181430322015c24d802909723a240428f15009200c6018809f9c7203b48c9405780be0154014c0851e2a017c0008f190052047c4278e4b08e23c7c051814100ae017404f8e888147021478a80010052213c72580431e32000c0c880a31d1238e407684a52325028e01485291e3a3c6402f8003037206b476e855f0a862712014c05f08e23b2c0148f18813f3bcc77885cf26d900a60428f1500be000c23984591c963c5c26d800d2cae104c74487f7132e3bc47c6802920710216232805e805306b4014403d81fa000c01e8e390e7a1d043a4878b013e49fc51d849b0921002678f84351c96000c81990491c7201fc0428e890012265c77884390bde0c0c832405f9e36000402f80a30286000c0618f152dbe1d043c58ee901fa06448ca8e89035a3b740e482090b520a8c78e40c39dd2030c0628eca8187114c78b846d02a6392a02fcf1b000600040618f1500be11b42298e4b1e2e032c7b9814104323c7408b8ecb05b24ee2065cf1b1c9603e478b8003032206c40d38e891dba00f471c873b0e7a1dbc3a4809f24fe126c78c95ad018a045c76581d110fa05f4b438f1c8187030c8378e4a8187050c00181910362465474440279cd201242568026814743747254077939a189c4e840558002139c2834029a24e3b72006c40b09b64dac71c4003801a3a2402a8e4b01da019c04480291e36000c774800100ee084c7b981c703c23c4c238845908ca3c7c78b87c51e2a101c21b90330ff640dc3a282ed05e638dc7858f5d1c8101de0148f1b08ca3c5422c8f17080e11c478f92c30322000c774800d1d12015472580ed0112000405184df1c6e3c2c7208861230a01dc7ae820f1e263b74179817f034e3c84759844702ce076c13f40a3801a3a2402a8e4b007a03b40148f1b00021cec39e87f10e92496404f8f21093613b42834077a5863c5c0068e8900aa392c076808900523c6c0018ee910c246141078f1302fe074c79085ef05f6246a006c0291e360034018c4731c9500360148f1b00ee12e478c84c10936000c774803103523b740d88eb3023606dc0c88dbb02ce3b2c73280cb0a52594c8d48f1d1e263c2c26e854305da03dc006407780063ba401881b11d66015472581671d9600a478d8e650a523c7422c81df012211c478f807702fe0f941fb832f1e421c6c2f794371e263bc4871407780523c6c0018ee9006206c475980551c96116478b84651e2a) (ReplayFast.packedGroup 6 0x107470e863117860b7c02a9415077224fc33b8083ad6222da02acb67070a0152036c3a71321016e5e380490b6e194c02b8baf174a2edc042922080af012435b808311da3bb45bc824b00b62f1c2db80570b064f34927865f16ce576c44840578092015c776808300b62f1c35d8fbd10ba20545d28b970aea50b40368bb72a4a092412580cf0a3101b65d28057172e016c5e380491dda020c5db86bb1f7a21944198249049615d425595f90b56160c067806d13f5020e5d28057172e15d402d8bc71e9a50b202dc0490b6e015c77686b711da2de402d86ed0afa143436485991d1a1c6403c839d1dca2f0c2b186bd08f6125c0418a8d04962574448885b1d322d9a041c9fb16f21b7c5cb80490d5e3d3457a8cb7054201fe20e89fc80b701245bc86df00b627f42db8ba500ae2e5c2ba8eed0d6e23b49fa89ff1d1a125c09688d91ead016e02485b71dda1adc28686c927ea21dc4ff40578eaa123c0598049976e01fc5d2856f177a2f0cac594ab08d221744328b97102a20cc02481332a4a0cb4635404980ae2ef45d2958b08d22e5c0b68bc329562194419885d103e20542b78b7912762bd40248bc708fa26445d78c6b008a0d7a024c00b174a016c20e95251ebe1434024851880af2ef45e194ab10ca20cc42e881f102a2e94ac58469172e15bc02b8bc70e421b6c4578af50016016c20e8f5f0a1a14dc34c935c80b72e942b7808f0806212a02bcb87174a562c2348b9702da1b445e194ab10ba207c40a856f00b61d545d78f5f0dba10744578af5011e015c4fd407f81062e1c03f86250cf637bc5b3865f0cde1b045e3407f974a2ef423486d9172e217440a85bd013e10747af850d05aa01fa04fcba5177a1b6443387e510ca20cc42e881f102a11a45cb8b870ade239c4758017011e27ec10096210b4e4c5c3c183d6811f01140589307175d020e5d28bbd00f619ec23486d9172e020c20e886510662e942b786552d6e16f45e3808508062eba042c50b1151020e5d28bbd00f619ec36c885d102a11a45cb8f5f0a1a11f42de807f8fc62f1a036c1fd1321016e02d885d00bf2b5c36c405b974a1d545d7850b0dba016c00a871f170e2edc37786eb0f56205440f8f5f008a107457a88af177a16dc70e84b70c4a08e436c8be510ce02643f28b791cfa11ec54691f70632549c1c582c080b71bfc37586ed0e3e2edc00a8755170e27ec1008ba511ce23ac5d7805b069619ec36c931710ba2194433877d102a20cc3f28f5f0b4e58841eb841d09f6135c07f858905da133c7e680990fb21a3c0d0405b970e27ec1008bfd16cd015e10093170db20e740b7886480ab0984000404f8ca63ad41f983c8800b433c00240498afe54742d789372451011628583e2807f15fc1cc80b106c6097201ec0ab05c100c632b8e4e80530e8c3d7401b89aa22d200cc97d131a08fc4bb4017849e005c5a68bbd0712006a00bc0290032186c018801715ea4d8436c885d0f6e4dc47224017803200a4018861b049e0ca401e8b870c7e005a01ec01900525afa018ca29151900a600c9385049e24bc925867b07022ac400d864f297605b431682450f7e2af46d286e70aea2b2200dc3290f5a3ea456d40198652036c1278915002f0e2477d40098ba60efc38c40058e3e0cac44e95928007005c512940500121adc1a585d900024bfc01880030cf6270c68c85f30052006c54780191d16387c74a8ff1007a402401c873b00760174041800502722b2a00dc003002e0004512867b1a3217cc97f8009280a1adc144801a8033005ca0292ff00122894001867b000234642f986b70032006e00d8e5e8033000c00b8001144a19ec68c85f3280a4bfc1a586b700323c9c00dc01b007b1b4411485351f0d000e018801700020d2c0048e61000600a474d80191e5100c600b940525fe176436886b700b222b43178fe1111e572c1bc4029802e2894a0292ff044e006a001c003280a1adc014822b0452572a014c017144a4bfc00dc2771c39000e00b8009132e501497f85d90da246e41bc83730c5e0cf406e824d234a1bdc37c805d122e000a00cd1411c6d005ea028009044a005c2f68449168a0d2c1b6801901260254048809725863a6c7308f291e8a3d0476f80ed2cfe136c3fb90331f1a427476a836b1e7a074cbc040198d6e005c2da9405044a2d14add88891c39005ea0282252b8e4adcb27400d8b4217fa004c46d1c39000e28c8ec0800300247258001002e3c64001845908a63c6c78a80f92dbe1d14409966880131184000c01908e6392c0148eb3007e00640008191002e3c6478b840b00da0024774808f000636ec006965701823a243fd875d03521d1476e80832696046c07b801b027a3c2c11d91a71de601648974019800200247748191008a3a2478d8019007a03e4018403d802e3c6478b96570ff61d1400080091dd206440228e89003200a47598003269600c67ac8e4a80030024774801903be00041094019802e3c6478b80192cae005c78c840b09b64e8a00cc0291d663b2c00b8f191e2e136c00180191e3600c478a84731c96012c8b987f70ff63e343a280bd277500c6765801908ca3c6a00cc49b002e3c640048ee90002128424e8e891e2a016c61292af173a064476e801901f2120a00cc1d100523acc08c8f1700123ba400b8f1900321d8c81087710d2205f417385431e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x82c20f8bf119725ae4a5e86df153d082e9ea8d08841301ec104820b002a00441cc85c704021abc109864d0096086436f8901285608e45f18a4f1c4e325210ccc470b8e2db42344213827e05b45fb85c700f608040b6820904163e6435f86d30426005442e86b52d722a7a109c07b02da31cc6578a750d7e05b4008839929ee1b4c11c885d10ce1f2c3f294b11879082e0b681ff165a171c03d8201042607fc5a9864d0c4e082c23486df161d084e0b681ff16522d1c66093d5083e3362104c5c700f608040b6801103fe1abc32586570c6a08245948b47167a53fc4a7420980f6195c00886350c96171c100816d0412084c36e868b0d1a2cfc64b841f1661084e0b685c700f608043258657002218d41048b53041715c44814209964e2bfc59586dd0ace52f2100c8c50cae005a0ffc5c703ea0ab400b41f580f619ecb5f813e83d70ed449241a5834a2eda0f2c01f03c9063684782e4806f00dc0c641e5805e4bfc0d341d98dce1b543df8a4f29725bc20c6c6570b8a06320dac65704a608ac0c6c2a70319069e37b825318a5068604b8220831b190c4418646830f0cfc18295a70f8d05660d38a36827b0d0c5db41018b72565a06ed5ed2cbe061a06dcb1913ce2bdc34a962b1685009697f813d096e000e00180250d6e08ac3028025044a000c1dc833d0d960e241bc4025827a000c08086b70b6e387406d865324e60efc95489c907820ee43658389004a07fc26280dd0e261c34b2786fd214616041d588d882031adc2db860481bb0ee43658cdb01b9036e365850d0b3245ac29f40259392000c1e083bf2bda036c02c8025111a39ca06dc003077204f41df8e1d0c4a272406d8015047223e4126836719b6002c2c185a32b3e02940dd81f302021b6442e88650f6e20cc2d6810b83422eda012c02504960aac50740db8d6e16dcadd927a800716dc09e810b00064b7c23e86b70a3e527c198813f04720d0c3df886701b604be33d86d881b708e44e88ce9082e33fa013c6ed0dde14e2001c24b0652017402c82390d6e0e24001862508be177c2388159025e036c0c68f2d1d6e3cbc7988e8f03ea2744256802702722e62097c6d910ba1edc0974159ab9648c2097c33103d5042e0ec80371fc2196c097810b137504be35b95bb03b204f422195971fc218bc32d800b02b2143c1c39547066200dc11c86cb036a079438c871d08e218f4a48812f05a208040528ab6840b0d0c09f4201871208040c6c215064e3a9c75c8eb707a226ca097c38905c20c0c836812f183e06345f38201064e3af452942018db221743db81eb8686012a0f2c5292b1106d6a0a863d049a24fc96f871f0d6e0e54450865b05c20ffc08181b483b31adcadd86cb111e00e435582252bee0df429992de827b04f47694141885e109c44786b7089218c42da81410b7d04f62178427111e1b4435b85e30bc217743b286ab044a000c1c4871f077204f2006c7a90d92229c00686770b450746107815a8393358c37e41c78d1246f20dcc225115506de0a190ef20de01420d9c06b2d0106c63268c16835f43bc89e82e4835b197c18541ab884a0d4a0d4d41124f5069e4dc8b99196a13bc61f41a59f2a316203bc077139d068682d8c5883372c1403d8b0883330ccc87688ce83270e64039418f8d7e06267d7885f297225b4369417d84860d241e5851b0f7905e61218177951a2b945648015140100f61cc803c82df0e645a4415993860b220a2c569234505062e08932827f012c5e2413d8d52396209bc69f0e1d048e38f8254823b2614731411b826a15cca84411387460f1a086c815103e0112085c42724e5041635b936881c334d436485bd00f203841b296c90b32394c24c86f11c9104064e88ce91a161bb40808a611492319c67f9715178904065e28101059a319a080c13703fa15942db8657083a17ac11c83490f7a1e0440c81a52716026467f9307198e12b42b286ed149229844e88d0b03fa319c6748bc507d658ba078cd1d07463262076c5e7002d03761c48c8081af0c9c00889f6819739544ef804e818f0e5403940c3835e17da060d5f121f902fe3098348817b15e43288726816f05d44a440a395d63972050c6d12bed027e35b94a680db2ba453e8a69048a2a5a02fc52115be2d4411f8bc080b724546d14019894e006202bc9151e09015615f8346809f0c9c50f404b91ce23ac3578ba500ae2ebc36e850b0ad22de40278b87176e017c42e886510ce1df440a881f109220cc3f28f5f18d601b402a805b011e012c2c2854509a616aa025c17902ee012c81b88350ebe202409e82032bf212ac27f408f840a417cafc405b8092015c027805f10ba20547af841d13fa2e1c5bc83a127960c5c54640558092015c027805f10ba20547af841d096e207c3e5885f170e16dc329805b16f22ebc35b8ba511da01545af91f706622d9c23d86671392236473e406d82ea58841008e7123ee16142c483d507ae0e8415e91d280ab20843e68ea4809f012402d805500da1c7c35b866f1d5e01e4363804e80db015402d8ba500ae2ebc2b486dd0092280c776806d11fe3d5a036cb7900ae2ebc4fd8175009216dc329805b174a39f423d91f71042217c36c405580b62de402b8baf00922e945db805511fe01b44fd4055872a012402d871f100a16dc329805711da3bb42c08249151a017c42e88151ebe) (ReplayFast.packedGroup 6 0x1d438f86570062007c0ad8207114219d42498717026e1c6a018c005070a01dc1088657072e1c7c1fd832304fe01c4629857f006203a200ec00500ee0074108928d12520032017c6b50095007603b871f003e0074017803181aa064c55b86970d3200c2017c077005e02ac058801f003a01d437b8079010500c638a84f10061020e01b8090805f01dc03a802f0afe020c0dd8071059201740da4091892600e2041c07700ea00bc2bf95ed00f35044038402f872e1cd4b46401f872e024c017801f0122069c0e0401d914201e403b400580ee0e5c002801d005e007c0d38892803b001403b92df0106083ca0a8211003a24fc44c867925fa18cc0388507059244f4b96847e8107001403b9415077224fc1cb871f25c203740414005825e2194419885d0f6e4b7c2c18077282a0ee449f86cb072e01d438f819d0afe0aac44980a902b603742bf83972166001440380a720f60c12054c01503e616b203bc077056a1954a0a86770e3e01d43658e57077224fc33d843b2d62050c3c7829f072a0a84006888d114202a492e818d0c7a10b215ac077025e217403a86ff00061b740cf82390f6e1abc20682b110920a7627a905b05390ac60cf82390f6e1abc42482a389ea04c682d8c5e81c304c401c40778e3e01dc33785bd2a0a038203bc0750dfe000c03d8a47054630a403b8a5d16da0e9c68242a380f6035c369885d0f6e2054a5182a28557259c08542a3a7162e82150d2f125ae0b4c629429f850607fc689428394b2012c2bb8ce084ff4b5c36484ae81bb0c0c7dc40d1a0b64dd45ea4079872e1c7c47240758b321c7c03c828301a201d406e807904fe0a0c0ce821101a224b41cb8657114202940c68212850709fc496871f113a229c38d86a10b3e2ada13fc4950b76167203cc71f0d921c641de8075033e08e406e92df00f628cc03c8a4701b7036c13bc4f526ea06c45f9426d9e9a416c55540b98172012a133c0152855037635b871f01ba194c7d540dd9dda1adc38f847d0b32143406e8ee70dee099a06ec26b0e3e23ec1de912d0c724b448f780dc84d714342cc847d0cb616dc133c2630d921adc2f286ab0f3228f2131c6c90d6e176c461853e84af04bc42e867b0d5e2124af48c5484ab092c7764141828249ca0d9c6b71179022e04581b284a7022c4ad42458116269211dc08b17ad08de04584b0846b022cb52415d811642e2095c08b0eb504a604590f0824f022c3a9411f811640da066c08b0e7100d60459016805b022c7f740218a5204a4095815f02ba027c093811f005a008431c94650ce21bd43798d6301ae25cca8d4021825608d4094852d02be027c0938035004208dc7a38edf1e823d147a480cd0a863a6c17890ef09365c1a11bc08b025604a408b8021006611dc30385f90002379c6f68d331bd647646d180f90e4508d6312852d02be1b34019823506d2459211ac15d005a19c2118c83f0cae0c2c72d86991ed508a62b69041103a05d419b9202843311ec0a240b3891a02ca001cd01000633fa09ec85d0f6e04f2001c219175e000c1188baf11fe33e44e28ad12df25364667400398a201c46598cf30ae224e45d7823920b624043df864b0642219c5688003118a257467e4219843231445d7823506423bb411c822925e908d66598cf30ae2240411c8eed19f25ae40bb4219846a2ebc67c8c51190608640b6867b199e535446a8a4a846b2ebc6289479085633f44fe86bd0da621743db905b045f08e4776421999f20864117423194965354667422f975e2d04b5f8cf884531afc1148631029900fe01f87c911a108ae2db8e1d129a4cd2114c6bd004a302a111d05b29ee2f42110c29320b6088c17b83b3080209b210dcfb70931086633d816c84171a4c5f2420984120ad415c8dcc8413367c1588da083bf077c4524205a24649ea101c3270cf6035a0ecc3db077a1c7c0638657064a079444e8ab70616191434f8cd4827b2edca9f813c81b71abc65481d90dbe2dda05cc79b0409026e68c8c19153a2da411b8bda809f06440f981590172036c04d804e840304cc01f41d3821a1a044179212811b162c3308fe2811702344a188eb02f2022a046c1d312a202344e386d8811b08e4045c08b011a23aca26891283a7244c42e87cb1dfe012c4a840138ca22d4a008c2010022193400a8013072257a2009cc2319d60054326841f0a2d004603d820102da00442e3801318ea31bc5ef922110b63d546138e211cfe587c2c18c6d13b231c431396af1551004e104820102da07fc00a820b00262fe466294ab10ba1edc5cd8c2b1581004e008816d165a004c6528bed0c4e52ac1d2885d27221f2c2c18587193e15f49078911186d004e0b6801100f6488442e885b10ca207c7aa883300262fd447988f50c4e080c5f7937d18ca251c91c84a30cc6074cb1f4203a442219c3f28e21179a215443d95dd20f2197c2c181f30622205c1094013aa461b0432f88172442216c7aa941b0b1a160c43288332cda0e94b0f88670fca1f04431884302da0044a24808f27d207cc101831105de084c658892312421ce413085b300260d3a109c3990afa11044f880ce841705b40ff8b2d0b7a0824100816d0022195c1058841195e329c1d29221010a21ec659858313b1082e100801502da50b44a28b9a841305b465d420182da01ec2e38201002a08247118bb719b2)) (q (ReplayFast.packedGroup 6 0x194c01b804f091e39f4470404f8012023c2db86530d9200dc7768e7d092a001435b804f1ca63e1a027d1ef10b209341a080590d56154c2ac8027019100de12a8eed049216640674009811e0054004804f00ca10a4776803704ea08e408e807501061b647de89fd14061a1420e8f5080eb311c60092f5027d0196027808f002200543578c4f00ee1894032886d10ea53f440e88190d7e291c5118c09008a0532032c08f00220014648808f0022019442e8f53182d019603b8625009e023c0088657002a001403287e110be3d4c5278a23181204340a640658022313c00a807500c901de027808f0022313c0028657002a099c36c885d10ce1f940328c9100eb01d460481b1021a2fca03ac7cb0f6e0e6403a88db021a2eb203ac277047252c462f40658f6e004466c8c7b17fe2e8406588db1945013e0028017011e16dc35b80090d92013c31289c713fa4a3cad7894d141d013e36c88670fca21743e58005011e019463d8075009d019636c88670fca21743e587b7011e0014032804b00ee088a032c85d102a1edc04793cf083a12dc007c2390171002604786c901a6039c33b800900ca031c35b85b72c9e48ac18382a904361c5c2bf94430dde0684ad185110d5604b40e1800f211212da063c0050cee002400b806581ce195c40b82a5260a396c9bc945b04b9002633b80e3000a272c2bf80090dde0194058944f0039019637f80030afe13ec36482db00ca593c9158eed044e38d442c91ef00dd019604780111a0a023c0088a47000a1b7400a86c91f7a3e9ca7e885d0b06012c7228e2901b21edc3e5871d2c82237c82d8335073a2c1415b838c80131bfc06980e70006023c4e5865509f619dc07180050022005435786c90e2e002446283070462160cb278645148e11ec7d3801519b23894032408f818e035421480dd000a16dc32a812f10ce1f94432883310c61e7442e881f0f6e19ec1a58191002a1bfc0258eed047239f4085905b068611ec247890f18622c5c349833918a2023c0a2854b0b1216140bd81770eea0c64aea95270442097c09440dd825e21743db804b166e02fc62340d5818e001406a8c7b01b204bc43387e510ba1edc0258c4720b6235c7ca40d9966e07fc67040d5827e031c32a812f10ba1f2c3db8015000a035411c80d901ba389462c8201034903760028015018e195406a82390afe590409980a9073202c43d2891c81b31954097885d0d5e1ad462c88490d16005c33d8c2e81ab04bc42e87b70cf6042ca8c812f10ba1edc82d867b1c8a0d0c1cc80b10415031e097885d0f6e005406c823901aa03740638ca920b61c1a063cb6f09ea031a06ec239025e21743db86af01ba026c1368a8681bb4bfc2db86b70472092c124813f025e21743db810481ab0354097885d0f6e036411c810b0cf6005423480dd0d6e16dc97f810304da092c124804b020b0d0c19888c8820708e4654804a81bb04bc42e87b70cf6005415180c72a322dda06cc0d5002a3bb406c80dd018f1b7c06340dd89ea53644db40d99dda316461e867b08d2317a06accd901aa1b7c62340d5825e21743db813f188e416c11c8eed194e032e3588ce0818f04bc42e80152a4102fe67b8176813704bc42e87b70cf63bb411c809a8153001400b409b84da5462049d05b1e4a0d22048d05b017d01e65c28b631f6a2dda03bcb4118a230344c58c82809f013c09f407598062cdc4c58c46809f53dc601400d800a274402786c70e3e19bc38b83dd073a4cec25796b7000a0034108813f29ea07cc03a912d02b101d60f983271842342c5308c670e56132453c400d8cde4cec0064057827e319cb5e8a60809f013c03a80772d36015c1dc827b000a317468c809b000209840bb405780f2001438f83fb1be6015c36480c703ca12ba03cc005072a015e127805680ef013c3194075809e18cc1f091810cea321c33b8675070a4b7c0f1883107da0fc40278075049e4b5c16494111f06195c0c6803900c211fa03ac6770cea0e1496f81e31062013cb4d83ed07e2001413e80d9122a2adc74381090422277c5aa8e3d256e0542027c00500ea034c0848211021e040c02794152c9e09e41c28077251e032a03bc65300ed013e03a8103021e0844329804f00ef0e54172810504d61602027c0750206043c108810901aa16dc32986b7000a013c1dc965304f60f84389871100ee032c73e82630d52153c42340778b6e194c35b89ad17621aac2a7822a809f01d41088077000a29842cc804e80ef1c7c9054075a5fe0032002c0050d6e024403a8077064a01e47ae81d8810721743db80b880f33bb40024075800a3bb4041871f00ee0e541e6800500ee0e5432d835501220ef41dd86c90e3e0f8403a8211024609947804075800a01dc082807500f227f42ee801f0b0101e63648075012207cc03b800504720ef41dd8083020a15947c8911900f220c476d8583290a160431e842b098d0246041800500ee041404883850f2901e603c813d0db1024603b832506461b2438f87170062001404196b114b619f203bc077010700940024077800a3bb403b80050b6e007c11c8fd1017101de03a80051dda31e47f08a0e803f18944a640058e3e252c002401d838228fc0e24005803a001403b83970e3e007c2bf912525b60e140b9401f833a007600e801e80f33e942d640318e3213e438b401f80ee) (q (ReplayFast.packedGroup 6 0x75c23584711b22365407c8252811f03d40b48d7b1b0235dc27182fb039a463c08f4075803a11dc2f68d271a52350c69d8d3703960bec23584711a7234f407e825280cb02546ba4031808e0dac0108361003a016c3048de70c0637dc6f1834b079e17b4bad87f70fae25d42948df08033016c312801d008e09c417f825900420c4435b806506c205840af89d1132205dc03e82430472006444f803111fa01c2032c01d00b618243018047069600842f6869d00f2019403a84771a4e350c69d81cb0ea10196023805b0c4a0964188806500fb27440bb907d025d019634e8021008e01e4032807480f30fc41f2923080eb007402d86090c06011c1a580210bda362c6c98d9b1ada0f7c6c781d70ea1019600e805b0c12180c01080f500ca35d46bd8d8107be138c6bb81cd05f6434a032c0f50082011c1a581cb27fa055a02dc04704b20d2c01083cf06221adc02d83df07e20d840328dff1b3235fc0e6807513a226440bb8157025e408443187890f3a0a4c14b82431cee53544de40758de61bd437486f102d205946a08f9b04810196010804700b619ec4e8836107e2007435b8699249633a4224953102724f1c27c8065049e43e44ed89151b0e34ac6b78daf02a636aa032c015003a011c35b84490cf633a492592c3004222844c98c67066a52041d894cd0b9633ea02dc01d008e008437986b70d321bd437486f11be64b0c33d805b064a492c67484492a62274409c81c9028652441db835902fe09440db895880b71adc127805a80c734940b48d5c808f1adc023824f219e42cc01083851b46006403180651a660bfc4518079021e362a031c01d0d3243e40314047803a1a64023942500c711dc8d6404780ea1344072801d0892011c01085ed0de61a6434b86f50dd21bc41c289d11bce34cc21e87f30ee201e46c583e51bc6018c6ba93c702ce1f6c0e491b106f5018e03181910de61bd4af781631ffa360c08b81c322fa0b146e740798de61bd437486f102d605a40e48ffd1ae901d60238021064a0c8c96d86f50dd222841c289d11a66018c10783fd1b1646640b48d7480c71bcc35b86f50dd21bc40a18074808f018c010804700e201ec1c2823d0061018e00e802100f6011c038835b00f259cc12e83850061011e010807b008e007435b869904723f9cb69865f00f221540318b6307522dda03cc6990c4a46b2031c07b0d6e2f74a7b8bd4808f008496d8047003a0c8c19280631a3a01ec35b8d1680c71a5c3748aae808f008435b824f008e24546d183df1a3a0084787801c808f1adc004807b15a6306c02f94f717810086023802100f201f40048c208043011c03186f10dea42541c0801d0d321a5c34d8301233a43f41bd96d3229646b429f802102c501f602380630de21bd41c0801d0dd2378c03c85d72c6243f41bd8001069a14a46ba4079808e0e046f186b72bbe00445864063a12a0e0435b824f1b462454222806d0012561402f83a51bc5011e34b869d008e0c0417f95f6808f41b400e86b7002e467487e93ef055a17b422483892e3a5cac6c58ded1bce13549ed8153087a37946ba87f302be1d24ad691db2e45007635b8633003900c637986b70dea1ba437889f70286072200ec6b72d3602946f983f11b320f7c6ff81cd011e346434c86e90de202e41568323003a0394b588f7700fa1e5c70d92b700c602a46e48d571b6601ac2fa804701de382c20a80310cc23472018c2fb01ca426c095849b105a12642a0859b204a386200ec0a5011e02e419182ad1be60fc46cc83df1bfe073403c86f30d321a5c37a86e90de22284268803100fa165c95b8063015237246ab801d1b6601ac17b804701de062c0938d850e92065404e40b98d6e2462052c6b72d360e246f940959a6605a46c5408f811e5b5c04a8ce5002204bc42e80091a421bcc34c86e90de204fc68d8d0914f6021466180c319f9025604786b71a21023e35b969b011e1a6400486f12be201f404a863d1c364adc6e485f51c16116431e8e1b0bea382c17c86b7014a305c13086b715b5029670a834b00c6355c07980a91b6602942308d4081531adc45c40a5843a0a048cf910a812b1adc004808f0d7a1a6437895f10f2e384432084d1106e13dc70a8e0b0816025436987f310ba1ffc40a84851cd64f3c6704095acae382a047c69900121bc4af8807d011e52ac42e8627027e1c9404a8b36811f189c35e84210c4e00247d086270de21a6400495f100fa023c04ac2c31b6605e409f408f8c4e1a6435e80090de61ba409f8725165a030c5a086d712fd020e73c817680f31a643788077812a025c323407581ae0722032c6b7049e0e146998da3000224540368019050201ec5638a1b1511013e2be865d0162122c21284cc807f161c0e9403d826600fa004c0050012050c1c482150c522dfa01bc095012e4642004c0650732023c00880090afa00dc03b803d148e14ec9fa403d811e195c00480770afa3ecc0278011000a00dc3648fbd10ba1edc03a80792d9200f433b808304720b8c05287a08107004400a80da807b195cad0871d0c8632ac352803d0b3e49da03cc6572b4215f431e82a5054e1c7448483c303ce078429e40758cae15f47d980050abe56640c086a50ba619043238ab7053601e40688075294501de2cc800880eb08e409985b080cb00dc054404f8eaa002201bc0090b6e) (ReplayFast.packedGroup 6 0x5da028d6e51bb500b60308756803b01440038d3d00321bcc35b86f50de205dc1468d2b044a1d5c0dc824f00c2133c69189551a72006eb3984ad0cf6331a003c01d2586001c00c86f50de2116400d806300ee13b4186802d05ca0b74083807901d100b622c801b1ec600b203cc69b2b4e59ca016c459003601dc18684ed0cbe001c378802d22ee01f471a807880fb007435b8b550cf6255c35b9553136a01ec0cd83a9162900b603b84ed00c6116400e92c3000e006435b86970dd2002438c87fd002e24541e7889d1b4234ac6d58d871b3e36c4075810705d2019c14881cf09c200b403cc0190412353c6a482af1a9901de22c801d0c4a01ae35b80658d321a5c032406388b2007431286b70d321a5c03180658c325a6a031c45900360c34031401b803a189435b86990d2e006a031c529000e007403184eb08ca116496186250d321a5c37486f10d361fac03596b103d23b2474281ab00ca38d4323822d1ec653ac057814301c1019600c86f50dd20ffc00e8625000e1a64378806480d7006437a86e907fe00749618625000e1a6437880e9020e019617280ec80c74b0c35b81ef061e1ee43fe888d0a52041c08a8203033e050c6ad806313a100760038019003a11642328471008e38146a08ddf1b66382c026873b0fe24fec8b985ed09c2138c70c91631c3501361459648803b01ac00e85ed00321a6434b804d08b21194238861f1c1653447028ddf061a101c14580f722161cec3a187f10f6610fcb3f84e11c22386404b87eb00ca3662026c00708e236ca00ec6e90d2e007438c8007009a272c41b96ed003235046ef8db31bfe386470d80f70516010417681db09ca0572026c6990dd21a5c00e87190a061bc43cb8e350936001c00c96ed1a82377c6d98d57051606149d3401d8d321bc403b84eb000e006400e80472dda38146a08ddf1b6603dc145804d0222141c24d80810e7a1d249d38d571c6a384422c831b1c150136b768d41000e36cc6ff801d008e3664292804c80cb00646ef8dff27f244241d78dd0809b073400c8ddf05da0a2c07b8e0b010205743a184e309b61ecc70d8e1127f218f46e84047808e34e40268d2a803b11442338007003235046ef8db31bfe382c07b828b008200743f589cb0102126c25e873d1aae1d249d3401d9a82010400c8ddf05160bb437986b70dea1ba43788d99039a007426d8e112dca103c25a8d57263a07b4120401d9a8200646ef80f7003a08ea003c065000d016e00c8289050e34c2003c0070c4a016c35b86990d2e01f403c808f014a187c8f3809d1ab50296b6b8006811f016c003807d00f2189435b86990d2e023c0528d2480f34b0c31280190d6e1a6434b86e92d36080ca68861f00f213b48078273071239ec0e880e8811f006404780511bad02968f3861f2dad023e1c2814b0cf627440b380a5011e050a052c0190d6e35946b091d70e761fc49fd85ed2d35023e33d92c30c4a1bcc35b86990d2e1a748f3927b040a187c1be812102de34646e584ed22a60c3c1e080e880fb5b64003c45900b6006437986f50dd21bc403584711bbe38147058043080e01f412080071afe02746e4808f0e7a421a04ec0190d6e1bd4378822506c259cc04ac955049d023e00c8ddf01ee382c37986b70d321a5c37a861f1b920a145d98e1b011e37448a193b30696045c0de95ef2ab2035a047c4ed0f26077c0048d9902d6274203ec0191bbe03dc35b91e7040a050c6e4927b055a064484381170e7a4ecc3a48dd1013a0b2c6ab40078032377c07b816726961cec3b0800706960552003ce0b00f2001ca078dc8800f059c00c8ddf01ee4d2c39d887d1c321d8408c8285000e470470d91631bfd01e634c869729a2215c30f406b88e23502032c06100321adc37a86f1049e0b248ec8433097a063202dcd3300b611c46f9405b8032374c028c29102ed011e02180411b5100c602e8756804343bc028401d8de61bd437486f11a8236640b58169048203146bf401b8c3e5a6a00cc021003a17b434b869d008e0d2c00c803102be006c1ba83f100ca01ac296852908d611c403c80f500b609a40208dc11b8e36fc6e291df09c23c34442816b1a96555c6af407980ce36246c98d8f1b2e36546c882f703b6138407c93fb00eb1fec095405b80d61adc01080470d3a006434b801b06ea1a6400e80310a5a520c238846b060614a4312806500ce0fc40af81610bda0c4437986f500b64194127927b00ea582415684d1238e3b8404780791abe05ac03e408f9bfa37e46fd808ba7b6354a03cc0f500ce0bdc045811f0e7640cc466843d02d6359202dcd9d1b6236ac6d38da91b5e138417b805b27f501d635b92d71142093a035c0190d2e00c400e869900d5019600c86970062007434c806500d714b430f40658042011c34e80190d2e006c1ba83f1006200742f6852d0a5211dc69f8d2d1a5234ec69b84e100d60bdc238843d1a7a016e3fd8234803700c400c8021003a1a6434b83df003634cc29684770c3d006e0188019003a1a6434b852d0c3e00841ef80310a5237c42968de707ca362c07a80190002011c1da834b003a17b4235847104d237946f68da30b52419400d8d50806300640238021003a1a5c34e837907be5b5200cc047004200742f6869d00b6180c3048019006201e423b8e3300ca0f7c03a808f1b26366c6b68d8f05f6)))) (q (q (ReplayFast.packedGroup 6 0x5dc6068cff0d7e008464185b70ca63bb45d78c5104720ccc0c78737073e12fc3e6915f0032000a016c02b19fe05dc67c816d06425ae45d7402b805a33e467f812f10ba1edc776823900562eba016c02d02ee090c5d7402d975e33fc097885d0f6e00ae82d8c508043008467f80051a022ebc0418c50804331445d78cf919fe00146808021138e08e430e402199f233fc0028d01045e2f7200ec03d0725006e2e3801680330a6c321865f171e21ac4404007803a00ac00386b70d321bd4378846d003259d4010824e8033001c23684730032006c003846100d500660038fff1b66381470a80191bbe1bcc37a86f1099e0b946ab84ad05722cb2015c01d005a006ca68800700560064239846d006204240f182172dae386c6bf8ddf1c2a382c7028df300d20bbc07f84d51cd20f8481980771bfd00c600d94d10d6e5a6c00d80191c3635fc6ef8e151c1638146cc82ef09b201a407f8e69039601d2016c5250057001c01584770036001c35b846100ca382a015c435278d006e00386f10dea006c35b824f00a64764010c227157d006e00d800700321bcc35b86f50de211cc23690ef05ca133c48a973b198d006e01580070036042400c86f30d6e1bd437881af21de3e741c4819d08e6133a00dc0090cbe00b42c1801b00623f8c01087d2806300ac33d8384803700b42c1802b0cbe001c23b93cd003600840a1401b8dd21bc400486f30d6e1bd400d8240805b00b4010c0070de61bd4010402d800e11cc0a1800700321bcc37a86e90de2118423b93c7029600b46b08d5d1ad2359c6b282410b5229ac33d8bb717f63042016c6b7040650d466c8965176d00ae003801d08c237cc00c8dd3000e1adc34c86972d3605dc30f828d0c1a368a00ec477000d006e1c18d16800f05dc016801d0036001c0158031007634f46968d331a5e0bac07f86b7049e0ab42f6971d070a0f3c1a5931f20961ec418f403b8de2006437a86b7049e255401182e1059250442f6806729f20a441428dc51b9200046db803b03520e246af816b02ce36246b8846b08be0f842948dbf1b8236f46e384d5108a076c4c3403b9b9217b401d8dbf2dbe1cec3f888450892370201dc6b708aa5b94b968dc11b8602c485f81470ff600ec6af4031805a006400d801d000e37746e68db91ba6016c6ef803108d6375a01dc745269500c62f680190892376442287f91fea113a016c01b000e006435b802d049e089c84582ad23b200ec0308177006237746dc8d4f1bae016c8de84ad1bbe19a422f8dd8806305dc016822723b2018401d86b7049e0ab4845801b000e00c414882851b8a352c6df8dc9237a12b4334845f1b8100c6003802d211605dc11391d900c200ec35b824f055a007400d8d3d1a5a348c69c805b237a12b46a0874f0cd2204c69d94270c02350a016c01b02ee00ae015802d1a560a146ce402d8516037a015c0191a6236841408db8803b006c00c86b70c665a6c6a08ddf1b920a140bb401b80321adc37a86f1003618ccb4d92b71a82377c00e802b1b660b741458a768057006435b86f50de2089404a401d8d6e0ab412780191bbe36cc1578dd080371adc016802b049e006c695813f02ee186c14c401b803600b4015801d000e00c435b824f0bda01043018e151c1636cc14595d680831a6434b846b0c3100c635b802d0056005c1e7824f003a17b400384790c0600c40318e088063011c00c800729f217b40188e0d1c0e36d442290df009900c635682ef09b205dc1458dab1a3e36a44228f0d04a61fe481987b31056203418f866b284e238c32884a90b1a07dc465402d803a006c00386b70c1218546a08e151c36019c0bb828b1be636cc01681b9201e02747028d571bfe00c46bf402b803a006c2f68007005635043018d4308d634f41778d3b09aa34e4a7488448057007400d80070d6e019c0158e091c16180c70681770516379c6d5802d0372403c04e8e011aaa37ec6bd8031895a075c11b402b803a006c2f6800700321bd4378802b0c06385423c802d05ca36ccb728041009a0144708402b855a00742f680070d6e00ac03180311c0e010c42287f30ff61d243a291bd009a35640dc8db48063135400c800729f200742f686f30d6e1bd437486f1027e05dc14580791b4637940dc80311e1a354403e81c880f30ab41c284d50d6e0d741b080791ade35e40dc80311e1a351c6ad807d826a022203cc6b700f2369c6fc81b9011501e617784d525f60912031c01929f2385c70182ef04a637b41c2835d06c237f40eb8d7c8057006437a86f1005a0b9416e96e5005636bc707804114be0132015c02b1b6a384c020804d00a3437c85f402bace60bbc0bb828b1b5a368c826802b06c2369c0eb8d6e803b006c2f6800700321bd43788ddf1bba34c4304860301f237646f0801d00c6353c03c82dd2ce6374c01583611baa35cc17d81d704a641340288dd680f3006400385ed003634c46ef86091bb2180c6ee80631a9e00746d086b70d321bc400b891500e2126c03c8dd72dca190203cc0f9108a40cc406872e80ef075c08f40638032377c6ee801d1b421bcc35b86f50de202641728017122a01c423584ce803b006435b802d0eae06e41278dd70076353c15681c68037001c00c86f30d6e1bd4378801d1bba018c112802d0372093c6eb84cf1a9e006c4aa4063803200746988da1051e) (q (ReplayFast.packedGroup 6 0x6600982ad000a05dc0088d03127a31646428bb70c565abca3f8bdd181e087c00c40218022002468b401f802e15f4008801700260e6400480052d36345c62f813f192227ac1d1883d048e2172009c013004600240028011003e2f044cf8020803f004c00280111a22009c00f801302ee00444ae96af10ba285c5bb40278026008c002817700222d8c5ea806d182a18ac5ee401f8056004e00480050b6e004c00f89eb10ba1edc7768239004605dc09f905b0f36544458b4013802a00a400480050046548c0bb8013006e009c48f4037801257a46f486d4802700240028cc31a36004caf44029800a05dc31589f91666318c6728d090ca215c436f8028804700240088023073604bc42e87b702ee1abc00a88490096013c72240238012005c00292ff0ca616dc776826f03f200dc2bf841907ce12248f78023072e016c93d806f015a029c845888f03d6334407187c7037e42aa011c0051dda47bc004803707ce005c2bf85b70ca6011c011806100ba016468683f900de038c3e3935b0375011e0028eed001200dc20c86530b6e09bc97f888f2112593c668830f0141010e0048e4300962f746214037801200540354017802e067c11c804b000a002401b804313d621743db905b00ed010e0028009002e067c11c804b007b27cc30e8f96806f001400b819f0472012c505800913d621749768c46802f00dc776801725fe002405988d90b6e25343128239009600144f5885d0f6e272401e403780222a0a00bc04b000a05dc0088017006e18ac52b94d519bd00de00b805e805700445a64017800a3bb40bb802b047e00243bc80930f7e219c0979523002e00dc05d8a6319d6287466440178012001400b403da972024201bc6db02ee00ac11f80050d5e00dca7b8189156602f45994037800a29945048bf71d4250fa015c00502ee3bb45a989e50472257442e87b700ce0d22013cea12d5e2aaa00bc03d13d5001e315826120fa2572002c007000a01fa003c655000a1b3403d8011000e11241e4865f001200ac42d8f551a2e004400493cd2aa6160cb32873f26fa000a002c07b0022001c22486cd000a16f468b80171eb659cc0d69552802f317c1d48c16800b001c2de80050bf5001e021833d066204bc42e87b700f616f40bb80470caa001c1558309002e123c00280030092021406c4007808e010c03d80090b7a00dc354867b0356001c05788510892061c02f804d004e1c8467a891c80bf0044141404980222d44a888bc0808f01ec03e812f10ba1edc03d8011008e01c411c81310091011e021807b002204bc42e801500120e6c15883990cae0cc43e587b70b7a1abc62f87211092017c27a800320b608e400d829b071a1da42858082808701a4040800b0caa16f402180030012011c36780310a1204bc42e88150f6e01ec00880890afe02c40378133034a4e2c4548ce28113002442d8f5510ba207c3db8011130220ec66c8bb7149a04ec0d2408180d216f403d80430d9e00c42848081025e21743db82aa810319542de8003001204bc03d8011010101a603f85bd00861b3c01885bd0cae01ec001850900d2020e004812f0022388c040c8a91a2d01fe03d807d833a005a03dd2ff0ca6050403d406b825e21743db8eed047209b433d809b00d501ee7768b45044a289203cc9a720b6264203bcf232c823162039d05d10ba1f2c3db8bdd00ca23da027ccf7169900f621589fc805f1cfc0014029a85601fc298401b8cae0b7406082e28023004433d804f029e006c01e8c3c8037006c00a812f10ba1edc01e85c7005223dc14e4029825e00bc42e401b8dbe013c097885d0f6e002401e86af0036210442485751736416c1218ac08037013c33d814f009e00f403986e50ad2000c639801b0cae04bc43387e510b63d5442e87cb107219ec01e8fd32bba41e401481130b0607cc188865f0baa205c11c8213033d01ce36f812f10ce1f9442d8f5510ba1edc01e801b055a171c3578c731fa6577483c80291092139407d81cf05de249c066937109e9013e01e8ca7025e2174004856b0d62336201ec01b00ee012c0b6812f10ba1f2c3db8065073215fc44980b110ce1f9440f865d134e01cc0278621026604e492681c302e2077401e92fd031a0a9447e835112e211ec001922518b100f60f98311007a0f5c63d404f82da04bc42e801b00ee012c3e587b700ca01cc35d89a7073215fc44982390486097455086d70006106c02782a712e200e2039c04b02da04bc42e87cb0f6e006c03b8065134e00241cc857f1126205462581392716000c20d804f091e01cc1bf40778a32012c0b6812f10ba05e43104073854e120202dc3970afe016a00dc073003601ec097885d0f6e186c58b905b009501d62ad800280e707d400d406b8d5e2124af4960080d30024001812f10be1abc4a7825714722e342b496f915690116285856f0b29007600e823920b61ed43de881d10320112033c13b166d00d61d680f70069019682d8f9504720802003c0070d05018e003807280bf001c9a7405b800e4492029c0070b91014600388c8809b001c7b54047800e56ea021c0072615010600395a2807b001c8d4403b800e3e4a018c0070d5500b62bd800280574884b9e40219836017ca7b4019a0ba219c3f2885b1eaa21743e5960528fe20f47e990790052075417a80fb09ca1e42001c02d0056) (ReplayFast.packedGroup 5 0x480c46c94d680f3005c026813f004618a4009866502e2000a027c399009d01b609f80130272012a027c3d9185a071402780711d6202ac915881700de00e2035c7c922bd013609f8019066a004c972804a801b064419a86df2d8a1b24325803d0b6e06cc36f83352d8a04ec010800d007a012c0fe8025070a3a9a018c05f013d006e0b8807300ed005e022801705360064364813f0dda01e400d839d00b21c6200dc51911d1005e021803d0df6005c2db801a802f006401e8043049608e4364916708f616dc09f802b008a159437d86ed0dee005c036806b00de00c438c888f116621a405a4017a0b61ed440e86c9002e160c38c839d0099005e0a2854902ea005a022c029008a04fc36486ed0102004a022c0450106193400085b700fe1bdc2bf8061027e010c00f80130052006438183a3066a0a6c8af87090f9e197c41182190c81011600980610106511403f80210dba0112041c57f004d01fe030808300fe007a041c6ed0d9204fc0098029010300842f4804a80d301a4037807680ff161c010407d8dfe0064024802903e204fa03dc0150026492c000804b00320cd400881390b965332019c073005a0c2403b807500663a7a001c05f00b2000a03cc5410b01000e2ae800280ef15840014073891e000a038c181000501be24b800280db153c001406b8a9a000a034c5130005019e28a800280c315f4001405f8a1a000a02ec6c51f75016e3aa800280b3166400140578f961edc82d890d22bd013e0c180028003000468a404d8002015a025c00113a1012600080f0808f000468c40438002394201ec00118b900de0008cdc806b0004307402b8002254a014c0011931009e0008cc68047000453040218002342a00fc0011a3900660008c66802f00045224013800233a2008c1392901003e00088f113a100260008c20800f00045aa4005ab42000a000c04b000e001400080191dda08e45ee8c46800b00040028a0a800f00647768239001231a482d87bf10ce0004004800502ee25746734001800204bc42e87b70cf6006400b801308523bb411c80430096536403c400180323bb411c8009000a00041e7804b007a004c00c804b000a0024a918eed04720ab40bb89eb25a6217443187b70f3a416c6318c69121e31645ec808d04c254ac003829505da00d2000c177000218ac004800500323bb44f5885d0f6e003a000c0130cae00642db8005002e3bb43b683810002002438182cb05860f140bb80110a56028c7958e93050e3cf42f0847508c63cdc79d88dd1e71006600c80130012005c00280112d36345c62f8073027d006600f80030042006400280112d36317c64883a328b9))) (q (ReplayFast.packedGroup 4 0x3c08d802d00be006a003c00d000e00dc2bf8053003e04fc000802100261b94025807b027200fc0bb817d00e60832006c029000e004c00086e1027e003401186b90fbe00741ea81fb0095007601180190092016c314867e801b04fc00380370052004c372807d0032007c00e805a800f003401180130dca04fc28c8025000e00642db83350066142c0ba82290ef61ed402a81a2804b04fc0068023002600ac32580250031003609f800d11fe0064214864b0026001c00f8021005e00c4a33847b03f212dc20e93cf10361efc05f403190423ebc05f402f8b6e01cc0179167061200c40cb400d803200a409f803b001a007a01dc4290746001c01d82bb056e01ac83c403bab2a0acc49a40358b6e01bc080922b0c8e11342258792806308cc018403380be00ca012c025016e00b2012c5b7086258bc05b87b500e64104323829b054e480c0b8806900ee019c01c400d8096004c09c800d00323e543de88192a6e016a00bc7271f5e02fc003400d8042006436f8003027e004c305804a800700640268043027e192c001803b00c2008c0068012800704fc19a803d005201b41a287b70fbe000c0f983d5004a00d2001c079027e0cd403683450f6a410400b804d007a010c015864b009e0e642db86c90082017c02c800300ea05c4038814900de) (q (ReplayFast.packedGroup 3 0x440254003800e010c0038005002604fc00180190052007c0108e9100150016003803d00560134001864b000a0024124824b139200e421380348013001c01e80050c9616dc001802b096e222c213842f04de223c0928050800b001c001801f00121b0c026864b00420e5401e8177001a006419d83a9001e222c023813f04c221c4429888103321f0c2c1865f0a32015c40b922b000a021a007c3a906761b0c1568239027e0d0c3da8f550f82410473f870500ba096a006c03d0c9612dc9398239008e04fc00c83350686439c438400b8016000c3908023008a018a003c0130032008409f8007004658bc3de87810096) (ReplayFast.packedGroup 2 0x27e0064009800100461b7c00186228003006436f8015000a004c35980030dce1efc3e8800100ca04fa000c0070002006400a8003027e186c48040078006004c35980050032005421486df002e04fa002c013004e15d4001813f0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36480 : (runProg 6 (evenMask 217) (s36480,get4 s36480 0) p36480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h84 h90 h93 h100 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,(R Z4952 u93 93),Z774,Z774⟩,⟨Z1657,(R Z5468 u106 106),Z1657,Z1657⟩,⟨Z2645,Z6602,Z2645,Z2645⟩⟩,⟨⟨(R Z164 u36 36),Z3883,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z973,(R (R Z5075 u84 84) u90 90),Z973,Z973⟩,⟨Z1893,(R Z5625 u112 112),Z1893,Z1893⟩,⟨(R u57 Z2938 57),Z6900,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4360 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5212 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z5836 u56 56) u120 120),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨Z3231,Z7520,Z3231,Z3231⟩⟩,⟨⟨Z629,(R (R Z4784 u76 76) u90 90),Z629,Z629⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5344 u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6230,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4981 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),(R (R (R Z5506 u56 56) u120 120) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2664,Z6733,Z2664,Z2664⟩⟩,⟨⟨Z270,(R Z4030 u76 76),Z270,Z270⟩,⟨(R Z1047 u53 53),(R (R (R Z5105 u84 84) u93 93) u106 106),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1928,(R (R Z5710 u106 106) u112 112),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z7043 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4521,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u56 56),Z5241,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5947,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z7596 u28 28),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4816 u76 76) u93 93) u106 106),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1555,(R (R Z5376 u90 90) u106 106),Z1555,Z1555⟩,⟨(R u107 Z2444 107),Z6358,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,(R Z5016 u106 106),Z877,Z877⟩,⟨(R u100 Z1792 100),(R (R Z5543 u93 93) u106 106),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6796 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1097 u30 30),(R Z5147 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1966,Z5742,Z1966,Z1966⟩,⟨(R u57 Z3029 57),(R Z7135 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4664 u56 56) u112 112) u120 120),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5289 u56 56) u120 120),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2295,Z6022,Z2295,Z2295⟩,⟨Z3355,(R Z7752 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z702,(R (R (R (R Z4865 u56 56) u76 76) u106 106) u120 120),Z702,Z702⟩,⟨Z1598,(R Z5407 u90 90),Z1598,Z1598⟩,⟨(R u121 Z2548 121),Z6422,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,(R (R (R Z5054 u56 56) u120 120) u124 124),Z926,Z926⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5576 u93 93),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2842,(R Z6846 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4287 u90 90) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1126,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1126,Z1126⟩,⟨(R u7 Z1995 7),(R (R (R Z5776 u56 56) u106 106) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),Z7367,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4738 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1375,(R (R Z5320 u90 90) u112 112),Z1375,Z1375⟩,⟨(R Z2346 u125 125),Z6126,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3422⟩,⟨⟨(R u71 Z739 71),(R Z4920 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,(R Z5433 u106 106),Z1638,Z1638⟩,⟨Z2602,Z6530,Z2602,Z2602⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,(R (R Z4963 u56 56) u120 120),Z780,Z780⟩,⟨(R u1 Z1666 1),Z5482,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,Z6634,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z980,(R (R Z5082 u84 84) u90 90),Z980,Z980⟩,⟨(R u117 Z1900 117),(R (R (R Z5635 u56 56) u112 112) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2942 57),(R Z6961 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4382 u93 93) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5220 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R (R (R Z5844 u56 56) u112 112) u120 120),Z2083,Z2083⟩,⟨(R Z3235 u64 64),(R Z7568 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z647,(R (R Z4791 u76 76) u90 90),Z647,Z647⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5350 u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2405,Z6298,Z2405,Z2405⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z4989 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R Z5511 u93 93) u106 106),Z1744,Z1744⟩,⟨Z2670,(R Z6738 u28 28),Z2670,Z2670⟩⟩,⟨⟨Z289,(R Z4058 u90 90),Z289,Z289⟩,⟨(R u117 Z1062 117),(R Z5116 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1935,(R (R Z5715 u106 106) u124 124),Z1935,Z1935⟩,⟨(R u121 Z2963 121),Z7073,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4546 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5261 u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5970,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3320,(R Z7650 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z680,(R (R (R Z4824 u76 76) u93 93) u124 124),Z680,Z680⟩,⟨Z1566,(R (R Z5381 u90 90) u106 106),Z1566,Z1566⟩,⟨Z2463,Z6370,Z2463,Z2463⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R Z5029 u112 112),Z897,Z897⟩,⟨(R u107 (R u100 Z1799 100) 107),(R (R (R Z5549 u93 93) u106 106) u124 124),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6807,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4230,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1107,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),Z1107,Z1107⟩,⟨Z1973,(R (R Z5751 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7205 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4699 u56 56) u120 120),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5295 u56 56) u112 112) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2319,Z6046,Z2319,Z2319⟩,⟨Z3373,(R Z7766 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1603 u93 93),(R (R Z5417 u90 90) u124 124),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2566,Z6442,Z2566,Z2566⟩,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z941,(R Z5058 u84 84),Z941,Z941⟩,⟨(R u100 Z1857 100),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6887,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5193 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3200 126),(R Z7413 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z551,(R Z4746 u76 76),Z551,Z551⟩,⟨Z1381,(R (R Z5325 u90 90) u124 124),Z1381,Z1381⟩,⟨(R u62 Z2354 62),Z6158,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3428⟩,⟨⟨(R u71 Z746 71),(R Z4937 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1642,(R (R Z5440 u56 56) u120 120),Z1642,Z1642⟩,⟨Z2610,(R Z6543 u28 28),Z2610,Z2610⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z798,(R Z4968 u93 93),Z798,Z798⟩,⟨(R u65 Z1694 65),(R (R (R Z5491 u56 56) u112 112) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6666,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3990 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z989,(R (R Z5087 u84 84) u90 90),Z989,Z989⟩,⟨Z1908,(R (R Z5640 u56 56) u120 120),Z1908,Z1908⟩,⟨(R u57 Z2946 57),Z6990,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R Z5227 u93 93),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5854 u56 56) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3255,Z7586,Z3255,Z3255⟩⟩,⟨⟨Z652,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z652,Z652⟩,⟨(R Z1471 u30 30),(R (R Z5366 u90 90) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2425,Z6318,Z2425,Z2425⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R Z5005 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1757,Z1757⟩,⟨(R u100 Z2695 100),(R Z6754 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z293,(R (R Z4110 u56 56) u120 120),Z293,Z293⟩,⟨Z1079,(R Z5122 u84 84),Z1079,Z1079⟩,⟨Z1943,Z5727,Z1943,Z1943⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7096,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4582 u106 106) u124 124),Z436,Z436⟩,⟨Z1235,(R Z5269 u106 106),Z1235,Z1235⟩,⟨(R u107 Z2226 107),Z5986,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3328,(R Z7692 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z689,(R (R (R Z4835 u56 56) u76 76) u120 120),Z689,Z689⟩,⟨Z1578,(R Z5396 u90 90),Z1578,Z1578⟩,⟨Z2507,Z6390,Z2507,Z2507⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5039 u56 56) u112 112) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1845 100),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 Z2792 62),Z6812,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4258 u90 90) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1114,Z1114⟩,⟨Z1977,(R (R Z5766 u106 106) u124 124),Z1977,Z1977⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7238 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z514,(R (R (R Z4723 u56 56) u120 120) u124 124),Z514,Z514⟩,⟨(R Z1363 u28 28),Z5302,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2330,(R Z6062 u28 28),Z2330,Z2330⟩,Z3382⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4901 u56 56) u76 76) u120 120) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z5423 u93 93),Z1614,Z1614⟩,⟨Z2579,Z6486,Z2579,Z2579⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R (R Z5063 u84 84) u106 106),Z958,Z958⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5603,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u117 Z2863 117),(R Z6891 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4310 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5200 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5818 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3204 126),Z7490,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,(R (R Z4751 u76 76) u84 84),Z599,Z599⟩,⟨Z1387,(R (R (R Z5330 u90 90) u93 93) u106 106),Z1387,Z1387⟩,⟨(R u62 Z2362 62),Z6182,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3443⟩,⟨⟨Z754,(R (R Z4942 u90 90) u106 106),Z754,Z754⟩,⟨Z1649,(R Z5457 u112 112),Z1649,Z1649⟩,⟨Z2620,(R Z6558 u28 28),Z2620,Z2620⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4976 u56 56) u93 93) u120 120),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u65 Z1704 65),(R Z5497 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z6702,Z2660,Z2660⟩⟩,⟨⟨Z247,(R (R Z4010 u76 76) u106 106),Z247,Z247⟩,⟨(R Z996 u28 28),(R Z5097 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1919,(R (R (R Z5650 u56 56) u120 120) u124 124),Z1919,Z1919⟩,⟨(R u121 Z2951 121),(R Z6996 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4441 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1193,(R (R Z5233 u93 93) u124 124),Z1193,Z1193⟩,⟨(R Z2159 u44 44),(R (R (R Z5866 u56 56) u120 120) u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3260 u125 125),(R Z7591 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z657,(R (R Z4806 u76 76) u112 112),Z657,Z657⟩,⟨(R u126 Z1546 126),(R (R Z5371 u90 90) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2439 107),Z6342,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,Z5011,Z864,Z864⟩,⟨(R Z1788 u36 36),(R (R Z5535 u93 93) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2757 117),Z6782,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z297,(R Z4131 u84 84),Z297,Z297⟩,⟨Z1088,(R (R Z5141 u84 84) u112 112),Z1088,Z1088⟩,⟨Z1954,(R Z5733 u112 112),Z1954,Z1954⟩,⟨Z3018,(R Z7128 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z456,(R (R Z4640 u56 56) u120 120),Z456,Z456⟩,⟨(R u57 Z1245 57),(R (R Z5275 u106 106) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2233 107),Z5998,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3341,(R Z7734 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z696,(R (R Z4857 u76 76) u124 124),Z696,Z696⟩,⟨Z1586,(R (R (R Z5401 u90 90) u112 112) u124 124),Z1586,Z1586⟩,⟨(R u121 Z2541 121),Z6406,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R (R Z5044 u56 56) u120 120),Z917,Z917⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u126 Z2815 126),Z6833,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4276 u90 90) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1121,(R (R Z5177 u84 84) u112 112),Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7264,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4733 u76 76) u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1369,(R (R Z5313 u90 90) u93 93),Z1369,Z1369⟩,⟨Z2339,Z6098,Z2339,Z2339⟩,Z3388⟩,⟨⟨(R u7 Z723 7),(R (R Z4911 u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1633,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1633,Z1633⟩,⟨Z2586,Z6506,Z2586,Z2586⟩,Z3611⟩⟩,⟨⟨⟨Z155,Z3879,Z155,Z155⟩,⟨(R Z967 u84 84),(R (R Z5071 u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1867 100),(R Z5611 u106 106),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2868,Z6895,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z341 7),(R Z4332 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z5207 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R (R Z5825 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),Z7510,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z618,(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),Z618,Z618⟩,⟨Z1391,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z1391,Z1391⟩,⟨(R u62 Z2368 62),Z6202,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3449⟩,⟨⟨Z768,(R Z4947 u90 90),Z768,Z768⟩,⟨Z1653,Z5463,Z1653,Z1653⟩,⟨Z2640,Z6570,Z2640,Z2640⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z777,Z4953,Z777,Z777⟩,⟨Z1658,(R (R (R Z5470 u56 56) u106 106) u120 120),Z1658,Z1658⟩,⟨Z2646,Z6610,Z2646,Z2646⟩⟩,⟨⟨(R Z165 u36 36),Z3885,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z974,(R (R Z5077 u84 84) u90 90),Z974,Z974⟩,⟨(R Z1894 u53 53),(R (R Z5629 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2939 57),(R Z6922 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4362 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5215 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2057 100),(R Z5838 u112 112),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z3232 u64 64),(R Z7522 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z632,(R (R (R Z4785 u76 76) u90 90) u93 93),Z632,Z632⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5345 u90 90) u112 112),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2401,(R Z6254 u28 28),Z2401,Z2401⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),Z4983,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1735 u36 36),(R (R Z5507 u56 56) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2665,Z6734,Z2665,Z2665⟩⟩,⟨⟨Z271,(R (R (R Z4038 u56 56) u76 76) u120 120),Z271,Z271⟩,⟨(R Z1049 u53 53),(R (R (R Z5108 u84 84) u93 93) u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1930,(R Z5711 u106 106),Z1930,Z1930⟩,⟨(R u121 Z2957 121),(R Z7058 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4523,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R (R Z5244 u56 56) u120 120),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5954,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3317,Z7618,Z3317,Z3317⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4819 u76 76) u93 93) u112 112),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1557,(R (R Z5377 u90 90) u106 106),Z1557,Z1557⟩,⟨(R u107 Z2446 107),(R Z6362 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z879,(R (R (R Z5018 u56 56) u106 106) u120 120),Z879,Z879⟩,⟨(R u107 (R u100 Z1793 100) 107),(R (R (R Z5544 u93 93) u106 106) u112 112),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6799,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,(R (R Z5149 u84 84) u106 106),Z1103,Z1103⟩,⟨Z1969,(R (R Z5744 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u57 Z3031 57),Z7138,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4683 u56 56) u120 120),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5290 u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,Z6026,Z2310,Z2310⟩,⟨Z3357,(R Z7753 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z703,(R (R Z4867 u76 76) u106 106),Z703,Z703⟩,⟨(R Z1600 u93 93),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6426,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3574⟩⟩,⟨⟨⟨Z87,Z3862,Z87,Z87⟩,⟨Z935,(R (R Z5055 u56 56) u120 120),Z935,Z935⟩,⟨(R u100 Z1854 100),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2843,Z6884,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4288 u90 90) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1127,(R Z5186 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1996 7),(R Z5778 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3182 62),Z7398,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4743 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1376,(R Z5321 u90 90),Z1376,Z1376⟩,⟨(R Z2347 u125 125),(R Z6130 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3424⟩,⟨⟨(R u71 Z740 71),Z4922,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1639,(R Z5436 u112 112),Z1639,Z1639⟩,⟨Z2605,(R Z6534 u28 28),Z2605,Z2605⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3690,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z782,(R Z4964 u124 124),Z782,Z782⟩,⟨(R u1 Z1672 1),Z5483,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z6646,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3976 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R (R Z5083 u84 84) u90 90),Z982,Z982⟩,⟨Z1902,(R (R Z5636 u112 112) u124 124),Z1902,Z1902⟩,⟨(R u57 Z2943 57),(R Z6972 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4390 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),Z5221,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3246,(R Z7578 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4792 u76 76) u90 90) u112 112),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1461,(R Z5351 u90 90),Z1461,Z1461⟩,⟨Z2409,(R Z6310 u28 28),Z2409,Z2409⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z847 65),Z4990,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1750 100),(R (R Z5514 u93 93) u112 112),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2675,Z6750,Z2675,Z2675⟩⟩,⟨⟨Z290,(R Z4060 u90 90),Z290,Z290⟩,⟨(R Z1070 u93 93),(R (R Z5117 u84 84) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1936,(R Z5716 u106 106),Z1936,Z1936⟩,⟨(R (R u121 Z2964 121) u125 125),Z7080,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4558 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5263,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5974,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3322,(R Z7688 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z682,(R (R Z4825 u76 76) u93 93),Z682,Z682⟩,⟨Z1569,(R (R Z5390 u90 90) u112 112),Z1569,Z1569⟩,⟨(R (R Z2475 u44 44) u64 64),Z6374,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,(R (R Z5033 u56 56) u120 120),Z909,Z909⟩,⟨(R u107 Z1802 107),(R (R Z5550 u93 93) u106 106),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2772,(R Z6808 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4244 u56 56) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R (R (R Z5155 u84 84) u106 106) u124 124),Z1108,Z1108⟩,⟨Z1974,(R (R Z5761 u106 106) u112 112),Z1974,Z1974⟩,⟨(R u121 Z3057 121),(R Z7217 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z493,(R (R Z4700 u56 56) u120 120),Z493,Z493⟩,⟨Z1341,(R Z5297 u112 112),Z1341,Z1341⟩,⟨Z2320,Z6050,Z2320,Z2320⟩,⟨Z3375,(R Z7768 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4888 u76 76) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R Z5418 u93 93),Z1604,Z1604⟩,⟨Z2572,Z6446,Z2572,Z2572⟩,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R (R Z5059 u84 84) u93 93),Z942,Z942⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5586 u93 93) u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2850 u56 56),Z6888,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z334,(R (R (R Z4303 u56 56) u90 90) u120 120),Z334,Z334⟩,⟨(R u7 Z1135 7),(R Z5195 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5787 u56 56) u106 106) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3201 126),Z7418,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z557,(R (R (R Z4748 u56 56) u76 76) u120 120),Z557,Z557⟩,⟨Z1384,(R Z5326 u90 90),Z1384,Z1384⟩,⟨(R u62 Z2356 62),Z6162,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3430⟩,⟨⟨(R u71 Z748 71),(R (R Z4938 u90 90) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1643,(R Z5441 u124 124),Z1643,Z1643⟩,⟨Z2611,(R Z6546 u28 28),Z2611,Z2611⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R Z4969 u93 93) u106 106),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u65 Z1695 65),(R Z5493 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z6670,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3992 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z5088 u84 84) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1909 117),Z5642,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2947 57),(R Z6992 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1183,(R (R Z5228 u93 93) u112 112),Z1183,Z1183⟩,⟨(R u121 Z2126 121),Z5856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,(R Z7588 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z653,(R (R Z4798 u76 76) u90 90),Z653,Z653⟩,⟨(R Z1472 u30 30),(R Z5367 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2426 u43 43),Z6322,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z5006,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u106 106),(R (R Z5519 u93 93) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6757,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z294,(R Z4114 u124 124),Z294,Z294⟩,⟨Z1080,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1080,Z1080⟩,⟨Z1949,(R (R Z5729 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z440,(R Z4586 u106 106),Z440,Z440⟩,⟨(R u57 Z1239 57),(R (R Z5270 u106 106) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2228 107),(R Z5990 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3333,(R Z7695 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z691,(R (R Z4836 u76 76) u124 124),Z691,Z691⟩,⟨Z1579,(R (R Z5397 u90 90) u112 112),Z1579,Z1579⟩,⟨(R u57 Z2509 57),Z6394,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5040 u112 112) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5564 u93 93) u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6816,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4264 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1115,(R (R Z5172 u84 84) u112 112),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R Z5767 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7248 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4724 u56 56) u120 120) u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1364 u28 28),(R (R Z5304 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,Z6066,Z2332,Z2332⟩,Z3384⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5424 u93 93) u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2581,(R Z6494 u28 28),Z2581,Z2581⟩,Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R (R Z5066 u84 84) u112 112),Z961,Z961⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5605 u56 56) u120 120),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u117 Z2864 117),Z6892,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4325,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R (R Z5201 u90 90) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3205 126),(R Z7491 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z602,(R (R (R Z4752 u76 76) u84 84) u90 90),Z602,Z602⟩,⟨Z1388,(R (R Z5332 u90 90) u93 93),Z1388,Z1388⟩,⟨(R u62 Z2364 62),Z6190,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3445⟩,⟨⟨Z758,(R Z4944 u90 90),Z758,Z758⟩,⟨Z1650,Z5458,Z1650,Z1650⟩,⟨Z2623,(R Z6562 u28 28),Z2623,Z2623⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z4977 u93 93) u124 124),Z811,Z811⟩,⟨Z1706,Z5498,Z1706,Z1706⟩,⟨Z2661,Z6710,Z2661,Z2661⟩⟩,⟨⟨Z267,(R Z4018 u76 76),Z267,Z267⟩,⟨Z1023,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1023,Z1023⟩,⟨Z1924,(R (R Z5651 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u121 Z2952 121),(R Z6999 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4444 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1203,(R Z5234 u93 93),Z1203,Z1203⟩,⟨Z2161,(R (R Z5867 u56 56) u120 120),Z2161,Z2161⟩,⟨(R Z3261 u125 125),(R Z7592 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z663,(R (R (R Z4810 u56 56) u76 76) u120 120),Z663,Z663⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5372 u90 90),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u107 Z2440 107),Z6346,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨Z866,(R Z5013 u106 106),Z866,Z866⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5536 u93 93),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u117 Z2758 117),(R Z6783 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z298,(R Z4170 u84 84),Z298,Z298⟩,⟨Z1089,(R Z5142 u84 84),Z1089,Z1089⟩,⟨Z1957,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R Z7131 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z459,(R Z4642 u124 124),Z459,Z459⟩,⟨(R u57 Z1248 57),(R Z5276 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2234 107),Z6002,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3351,(R Z7736 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z699,(R (R Z4860 u76 76) u106 106),Z699,Z699⟩,⟨Z1588,(R (R Z5402 u90 90) u112 112),Z1588,Z1588⟩,⟨(R u121 Z2542 121),(R Z6410 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z919,Z5046,Z919,Z919⟩,⟨(R u100 Z1850 100),(R (R (R Z5570 u93 93) u112 112) u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u126 Z2816 126),Z6837,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4282 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1123,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1123,Z1123⟩,⟨(R u7 Z1990 7),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7297 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z531,(R (R Z4735 u76 76) u90 90),Z531,Z531⟩,⟨Z1370,(R Z5314 u90 90),Z1370,Z1370⟩,⟨(R Z2342 u125 125),Z6102,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3390⟩,⟨⟨(R u7 Z725 7),(R (R Z4914 u84 84) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,(R (R Z5429 u93 93) u124 124),Z1634,Z1634⟩,⟨Z2590,Z6510,Z2590,Z2590⟩,Z3613⟩⟩,⟨⟨⟨Z158,Z3880,Z158,Z158⟩,⟨(R Z968 u84 84),(R Z5072 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,(R (R (R Z5614 u56 56) u106 106) u120 120),Z1871,Z1871⟩,⟨Z2869,Z6896,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z342 7),Z4338,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5208 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R Z5826 u124 124),Z2030,Z2030⟩,⟨(R u126 Z3209 126),(R Z7512 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z620,(R (R Z4768 u76 76) u90 90),Z620,Z620⟩,⟨Z1392,(R (R (R Z5338 u90 90) u93 93) u124 124),Z1392,Z1392⟩,⟨(R u126 Z2382 126),Z6206,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3451⟩,⟨⟨Z770,(R (R (R Z4949 u56 56) u90 90) u120 120),Z770,Z770⟩,⟨Z1654,(R Z5465 u106 106),Z1654,Z1654⟩,⟨Z2642,Z6574,Z2642,Z2642⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z778,(R Z4956 u106 106),Z778,Z778⟩,⟨Z1659,(R Z5472 u106 106),Z1659,Z1659⟩,⟨Z2647,Z6622,Z2647,Z2647⟩⟩,⟨⟨(R Z166 u36 36),Z3886,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z976,(R (R (R Z5078 u84 84) u90 90) u106 106),Z976,Z976⟩,⟨(R Z1897 u53 53),(R Z5632 u112 112),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2940 57),(R Z6936 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4366,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5216,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2069 100),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3233 u64 64),(R Z7529 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z638,(R (R Z4786 u76 76) u90 90),Z638,Z638⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5346 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2403,Z6286,Z2403,Z2403⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4984 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1739 100),(R Z5508 u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2666,Z6735,Z2666,Z2666⟩⟩,⟨⟨Z287,(R (R Z4042 u76 76) u124 124),Z287,Z287⟩,⟨(R u117 Z1053 117),(R (R Z5109 u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,(R Z5712 u106 106),Z1931,Z1931⟩,⟨(R u121 Z2961 121),Z7069,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4532,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,Z5246,Z1222,Z1222⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5958,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3318,Z7641,Z3318,Z3318⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4821 u76 76) u93 93),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1560,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),Z1560,Z1560⟩,⟨(R Z2451 u112 112),(R Z6363 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,(R (R Z5019 u106 106) u124 124),Z882,Z882⟩,⟨(R u100 Z1794 100),(R (R Z5545 u93 93) u106 106),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6800,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R (R (R Z5150 u84 84) u106 106) u112 112),Z1105,Z1105⟩,⟨Z1971,Z5746,Z1971,Z1971⟩,⟨(R u57 Z3033 57),Z7158,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4684 u56 56) u120 120),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5292 u112 112),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2316,Z6030,Z2316,Z2316⟩,⟨Z3359,(R Z7757 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z704,(R (R (R Z4880 u56 56) u76 76) u120 120),Z704,Z704⟩,⟨(R Z1601 u93 93),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6430,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨Z938,(R Z5056 u124 124),Z938,Z938⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5580 u93 93),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6885,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4294 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1128,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),Z1128,Z1128⟩,⟨(R u7 Z1997 7),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3191 62),Z7400,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z547,(R (R Z4744 u76 76) u112 112),Z547,Z547⟩,⟨Z1378,(R Z5322 u90 90),Z1378,Z1378⟩,⟨Z2348,Z6142,Z2348,Z2348⟩,Z3425⟩,⟨⟨(R u71 Z742 71),(R (R Z4934 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,Z5437,Z1640,Z1640⟩,⟨Z2607,(R Z6538 u28 28),Z2607,Z2607⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z783,Z4965,Z783,Z783⟩,⟨(R u65 Z1689 65),(R (R Z5485 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z6650,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3978 u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z983,Z983⟩,⟨(R u117 Z1903 117),(R Z5637 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2944 57),Z6980,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4402 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5222 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R (R Z5851 u56 56) u112 112) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3247,Z7581,Z3247,Z3247⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4793 u76 76) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1469 u30 30),(R (R Z5363 u90 90) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2411,(R Z6311 u28 28),Z2411,Z2411⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z5002 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1751 100),(R Z5515 u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2681,Z6751,Z2681,Z2681⟩⟩,⟨⟨Z291,(R Z4082 u106 106),Z291,Z291⟩,⟨Z1076,(R (R Z5120 u84 84) u112 112),Z1076,Z1076⟩,⟨Z1937,(R Z5725 u112 112),Z1937,Z1937⟩,⟨Z2965,Z7082,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z430 65),(R Z4560 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5265 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5978,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3324,(R Z7689 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z683,(R (R Z4828 u76 76) u106 106),Z683,Z683⟩,⟨Z1572,(R Z5391 u90 90),Z1572,Z1572⟩,⟨(R (R Z2477 u44 44) u64 64),Z6378,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5036 u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R (R Z5559 u93 93) u112 112),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 Z2789 62),Z6809,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4254 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1109,(R (R Z5156 u84 84) u106 106),Z1109,Z1109⟩,⟨Z1975,(R Z5762 u106 106),Z1975,Z1975⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7218,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z496,(R Z4702 u124 124),Z496,Z496⟩,⟨Z1358,(R (R Z5300 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2323,Z6054,Z2323,Z2323⟩,Z3376⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u93 93),(R Z5420 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2573,Z6450,Z2573,Z2573⟩,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z5060 u84 84),Z943,Z943⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5600,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2851 u53 53),Z6889,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5197 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R (R Z5788 u106 106) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3202 126),(R Z7444 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4749 u76 76) u124 124),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1385,(R (R Z5327 u90 90) u93 93),Z1385,Z1385⟩,⟨(R u62 Z2358 62),Z6174,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3434⟩,⟨⟨(R u71 Z749 71),(R Z4939 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1644,(R Z5454 u106 106),Z1644,Z1644⟩,⟨Z2613,(R Z6550 u28 28),Z2613,Z2613⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R Z4971 u93 93),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6682,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3994 u76 76) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z994 u28 28),(R (R Z5092 u84 84) u106 106),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u117 Z1911 117),(R (R Z5644 u56 56) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2948 57),(R Z6994 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z386,(R (R (R Z4412 u56 56) u93 93) u120 120),Z386,Z386⟩,⟨Z1184,(R Z5229 u93 93),Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R (R (R Z5860 u56 56) u120 120) u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3258 u125 125),(R Z7589 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z654,(R (R Z4799 u76 76) u93 93),Z654,Z654⟩,⟨(R u126 Z1541 126),(R Z5368 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2427 u43 43),Z6330,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z5009 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,(R Z5520 u93 93),Z1765,Z1765⟩,⟨(R u117 Z2748 117),Z6779,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z295,(R Z4124 u84 84),Z295,Z295⟩,⟨Z1082,(R (R Z5138 u84 84) u106 106),Z1082,Z1082⟩,⟨Z1951,(R Z5730 u124 124),Z1951,Z1951⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7098,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z452,Z4630,Z452,Z452⟩,⟨(R u57 Z1242 57),(R Z5271 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2230 107),(R Z5991 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3337,Z7718,Z3337,Z3337⟩⟩,⟨⟨Z692,(R Z4837 u76 76),Z692,Z692⟩,⟨Z1584,(R (R Z5398 u90 90) u112 112),Z1584,Z1584⟩,⟨(R u121 Z2535 121),Z6398,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u90 90),(R Z5041 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u100 Z1847 100),(R Z5565 u93 93),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6829 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4270 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,(R (R Z5173 u84 84) u112 112),Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R (R Z5768 u106 106) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7255 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4726 u56 56) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1365 u28 28),(R (R (R Z5310 u56 56) u120 120) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,Z6074,Z2334,Z2334⟩,Z3385⟩,⟨⟨(R u7 Z720 7),(R (R Z4905 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5425 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2582,Z6498,Z2582,Z2582⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u84 84),(R Z5067 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u100 Z1863 100),Z5607,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u117 Z2865 117),Z6893,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4327,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R (R Z5821 u112 112) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3206 126),Z7494,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z609,(R (R (R Z4754 u76 76) u84 84) u93 93),Z609,Z609⟩,⟨Z1389,(R (R (R Z5333 u90 90) u93 93) u112 112),Z1389,Z1389⟩,⟨(R u62 Z2365 62),(R Z6194 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3446⟩,⟨⟨Z761,(R (R Z4945 u90 90) u112 112),Z761,Z761⟩,⟨Z1651,Z5459,Z1651,Z1651⟩,⟨Z2632,(R Z6563 u28 28),Z2632,Z2632⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z4978 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5500 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2662,Z6713,Z2662,Z2662⟩⟩,⟨⟨Z268,(R Z4026 u76 76),Z268,Z268⟩,⟨Z1044,(R (R Z5100 u84 84) u124 124),Z1044,Z1044⟩,⟨Z1925,(R Z5652 u124 124),Z1925,Z1925⟩,⟨(R u121 Z2953 121),Z7017,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4458 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u56 56),(R Z5237 u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2162 u44 44),(R (R (R Z5872 u56 56) u120 120) u124 124),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3263 u125 125),(R Z7594 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z665,(R Z4812 u76 76),Z665,Z665⟩,⟨Z1553,(R (R Z5374 u90 90) u106 106),Z1553,Z1553⟩,⟨Z2441,Z6350,Z2441,Z2441⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,(R (R Z5014 u106 106) u112 112),Z873,Z873⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R (R Z5539 u56 56) u93 93) u120 120),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u117 Z2761 117),Z6793,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4172 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1092,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1092,Z1092⟩,⟨Z1963,(R (R Z5736 u112 112) u124 124),Z1963,Z1963⟩,⟨(R u57 Z3020 57),(R Z7132 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z461,(R Z4649 u112 112),Z461,Z461⟩,⟨(R u121 Z1276 121),(R Z5285 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2235 107),Z6010,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3352,(R Z7739 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z700,(R (R Z4862 u76 76) u106 106),Z700,Z700⟩,⟨Z1589,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1589,Z1589⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6414,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z922,(R (R Z5048 u56 56) u120 120),Z922,Z922⟩,⟨(R u100 Z1851 100),(R (R Z5571 u93 93) u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u126 Z2818 126),(R Z6839 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4284 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1124,(R (R Z5181 u84 84) u124 124),Z1124,Z1124⟩,⟨(R u7 Z1992 7),(R (R Z5773 u106 106) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4736 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1372,(R Z5316 u90 90),Z1372,Z1372⟩,⟨(R Z2344 u125 125),Z6110,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3413⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1635,(R Z5430 u93 93),Z1635,Z1635⟩,⟨Z2596,Z6514,Z2596,Z2596⟩,Z3614⟩⟩,⟨⟨⟨Z162,Z3881,Z162,Z162⟩,⟨Z969,(R (R Z5073 u84 84) u90 90),Z969,Z969⟩,⟨Z1873,(R (R Z5615 u106 106) u124 124),Z1873,Z1873⟩,⟨(R Z2876 u120 120),Z6898,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4344 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5209,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u36 36),(R (R Z5829 u56 56) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7515,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z621,(R Z4778 u76 76),Z621,Z621⟩,⟨Z1393,(R (R Z5339 u90 90) u93 93),Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6214,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3452⟩,⟨⟨Z771,(R (R Z4950 u90 90) u124 124),Z771,Z771⟩,⟨Z1655,(R (R Z5466 u106 106) u112 112),Z1655,Z1655⟩,⟨Z2643,Z6582,Z2643,Z2643⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z779,(R Z4959 u112 112),Z779,Z779⟩,⟨(R u1 Z1663 1),(R Z5481 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,Z6626,Z2648,Z2648⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3903 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z977,(R (R (R Z5081 u84 84) u90 90) u112 112),Z977,Z977⟩,⟨Z1899,(R Z5633 u112 112),Z1899,Z1899⟩,⟨(R u57 Z2941 57),Z6957,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4380 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R Z5219 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5842 u112 112),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3234 u64 64),Z7552,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4789 u76 76) u90 90) u106 106),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2404,Z6294,Z2404,Z2404⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z4988 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1741 100),(R Z5510 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2668,Z6737,Z2668,Z2668⟩⟩,⟨⟨Z288,(R Z4046 u76 76),Z288,Z288⟩,⟨(R u117 Z1056 117),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1934,(R (R (R Z5714 u56 56) u106 106) u120 120),Z1934,Z1934⟩,⟨(R u121 Z2962 121),(R Z7072 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4541 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),Z5260,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5962,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3319,(R Z7645 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z679,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z679,Z679⟩,⟨Z1564,(R (R (R Z5380 u90 90) u106 106) u124 124),Z1564,Z1564⟩,⟨Z2458,Z6366,Z2458,Z2458⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,(R Z5020 u106 106),Z887,Z887⟩,⟨(R u100 Z1797 100),(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6804,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4214 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1106,(R (R Z5151 u84 84) u106 106),Z1106,Z1106⟩,⟨Z1972,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1972,Z1972⟩,⟨(R u121 Z3055 121),(R Z7192 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4686 u124 124),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1312 u28 28),(R Z5293 u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2318,Z6034,Z2318,Z2318⟩,⟨Z3372,(R Z7761 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z705,(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120),Z705,Z705⟩,⟨(R Z1602 u93 93),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2560,Z6438,Z2560,Z2560⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,(R (R Z5057 u84 84) u90 90),Z940,Z940⟩,⟨(R u100 Z1856 100),(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6886,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z5782 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7412,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z548,(R Z4745 u76 76),Z548,Z548⟩,⟨Z1379,(R (R (R Z5324 u56 56) u90 90) u120 120),Z1379,Z1379⟩,⟨(R u62 Z2351 62),Z6150,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3427⟩,⟨⟨(R u71 Z745 71),(R Z4935 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,Z5438,Z1641,Z1641⟩,⟨Z2608,(R Z6542 u28 28),Z2608,Z2608⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z787,(R Z4966 u93 93),Z787,Z787⟩,⟨(R u65 Z1692 65),(R Z5488 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,Z6654,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3986 u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z986,(R (R (R Z5086 u84 84) u90 90) u124 124),Z986,Z986⟩,⟨(R u117 Z1905 117),Z5638,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2945 57),(R Z6982 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4409 u56 56) u93 93) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R (R Z5225 u93 93) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5852 u112 112) u124 124),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3254,Z7582,Z3254,Z3254⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4794 u76 76) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1470 u30 30),(R Z5365 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u43 43),Z6314,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),Z5004,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),(R Z5516 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2689 u36 36) u56 56),Z6753,(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩⟩,⟨⟨Z292,(R Z4084 u106 106),Z292,Z292⟩,⟨Z1077,(R Z5121 u84 84),Z1077,Z1077⟩,⟨Z1940,Z5726,Z1940,Z1940⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7084,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4578 u56 56) u106 106) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5267,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5982,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3326,(R Z7690 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z686,(R (R Z4831 u76 76) u112 112),Z686,Z686⟩,⟨Z1574,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1574,Z1574⟩,⟨(R (R Z2480 u44 44) u64 64),Z6382,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5037 u112 112),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),(R Z5560 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2790 62),Z6811,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4256 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,(R (R Z5165 u84 84) u112 112),Z1112,Z1112⟩,⟨Z1976,(R (R (R Z5765 u56 56) u106 106) u120 120),Z1976,Z1976⟩,⟨(R u121 Z3059 121),Z7221,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z499,(R (R (R Z4722 u56 56) u120 120) u124 124),Z499,Z499⟩,⟨(R Z1362 u28 28),(R Z5301 u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2326,Z6058,Z2326,Z2326⟩,Z3380⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R (R Z5421 u93 93) u106 106),Z1606,Z1606⟩,⟨Z2576,(R Z6454 u28 28),Z2576,Z2576⟩,Z3595⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,(R Z5062 u84 84),Z954,Z954⟩,⟨(R u100 Z1860 100),(R Z5601 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u117 Z2862 117),Z6890,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4306 u90 90) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R Z5198 u90 90) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z5817 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3203 126),(R Z7451 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4750 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1386,(R (R Z5329 u90 90) u93 93),Z1386,Z1386⟩,⟨(R u62 Z2360 62),Z6178,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3441⟩,⟨⟨(R u71 Z751 71),(R Z4941 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1646,Z5456,Z1646,Z1646⟩,⟨Z2619,(R Z6551 u28 28),Z2619,Z2619⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R (R Z4972 u93 93) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R u65 Z1703 65),(R (R Z5496 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6686,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4006 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z995 u28 28),(R Z5096 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u117 Z1914 117),Z5646,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2949 121),(R Z6995 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R (R Z4414 u93 93) u124 124),Z387,Z387⟩,⟨Z1187,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1187,Z1187⟩,⟨(R Z2157 u44 44),(R (R Z5861 u56 56) u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3259 u125 125),(R Z7590 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z656,(R Z4800 u76 76),Z656,Z656⟩,⟨(R u126 Z1542 126),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2438 107),Z6338,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3764,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,(R Z5010 u124 124),Z859,Z859⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5532 u93 93) u106 106),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u117 Z2755 117),Z6780,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z296,(R (R Z4126 u84 84) u90 90),Z296,Z296⟩,⟨Z1083,(R Z5140 u84 84),Z1083,Z1083⟩,⟨Z1952,(R Z5732 u112 112),Z1952,Z1952⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z453,(R (R Z4638 u56 56) u120 120),Z453,Z453⟩,⟨(R u57 Z1244 57),(R (R (R Z5274 u56 56) u106 106) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2232 107),Z5994,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3339,(R Z7733 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z693,(R (R (R Z4856 u56 56) u76 76) u120 120),Z693,Z693⟩,⟨Z1585,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),Z1585,Z1585⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6402,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5042,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1848 100),(R (R Z5566 u93 93) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6832,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4274 u90 90) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1119,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),Z1119,Z1119⟩,⟨(R u7 Z1986 7),(R (R Z5769 u106 106) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7258,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4730 u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1366 u28 28),(R (R Z5311 u56 56) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2336,Z6094,Z2336,Z2336⟩,Z3386⟩,⟨⟨(R u7 Z722 7),(R Z4910 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5426 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2584,Z6502,Z2584,Z2584⟩,Z3610⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R Z966 u84 84),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5610 u106 106) u112 112),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u117 Z2866 117),Z6894,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4330 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R (R Z5206 u90 90) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z5822 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),Z7499,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z615,(R (R Z4762 u76 76) u84 84),Z615,Z615⟩,⟨Z1390,(R (R Z5334 u90 90) u93 93),Z1390,Z1390⟩,⟨(R u62 Z2367 62),Z6198,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3447⟩,⟨⟨Z765,(R Z4946 u90 90),Z765,Z765⟩,⟨Z1652,(R (R Z5461 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2637,(R Z6566 u28 28),Z2637,Z2637⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4980,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z5502,Z1729,Z1729⟩,⟨Z2663,(R Z6721 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z269,(R Z4028 u76 76),Z269,Z269⟩,⟨(R Z1046 u53 53),(R (R Z5104 u84 84) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1927,(R Z5709 u106 106),Z1927,Z1927⟩,⟨(R u121 Z2955 121),Z7042,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4514 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1206 u56 56),(R Z5240 u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5899,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3294 126),(R Z7595 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4813 u76 76) u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1554,(R (R (R Z5375 u90 90) u106 106) u112 112),Z1554,Z1554⟩,⟨Z2443,Z6354,Z2443,Z2443⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z875,(R Z5015 u106 106),Z875,Z875⟩,⟨(R Z1791 u43 43),(R (R Z5540 u93 93) u124 124),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2764 117),Z6795,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1095,(R (R Z5146 u84 84) u124 124),Z1095,Z1095⟩,⟨Z1965,(R (R Z5740 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u57 Z3022 57),(R Z7134 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4662 u56 56) u112 112) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1277 121),Z5287,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2241 107),Z6018,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,(R Z7747 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z701,(R (R Z4863 u76 76) u106 106),Z701,Z701⟩,⟨Z1597,(R (R Z5406 u90 90) u124 124),Z1597,Z1597⟩,⟨(R u121 Z2547 121),Z6418,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z924,Z5050,Z924,Z924⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2825,(R Z6841 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4285 u90 90) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1125,(R Z5182 u84 84),Z1125,Z1125⟩,⟨(R u7 Z1993 7),(R Z5774 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7360 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4737 u76 76) u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1373,(R (R Z5317 u90 90) u106 106),Z1373,Z1373⟩,⟨(R Z2345 u125 125),Z6118,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3415⟩,⟨⟨(R u71 Z736 71),(R (R Z4919 u84 84) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,Z5432,Z1637,Z1637⟩,⟨Z2599,Z6526,Z2599,Z2599⟩,Z3615⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3882,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z971,(R (R (R Z5074 u84 84) u90 90) u93 93),Z971,Z971⟩,⟨Z1876,(R Z5616 u106 106),Z1876,Z1876⟩,⟨(R u57 Z2933 57),Z6899,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4348,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z5211,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R (R Z5835 u56 56) u120 120) u124 124),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨Z3211,Z7516,Z3211,Z3211⟩⟩,⟨⟨Z625,(R (R (R Z4781 u56 56) u76 76) u120 120),Z625,Z625⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5342 u90 90) u106 106),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z6226,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3454⟩,⟨⟨Z772,(R Z4951 u90 90),Z772,Z772⟩,⟨Z1656,(R Z5467 u106 106),Z1656,Z1656⟩,⟨Z2644,Z6594,Z2644,Z2644⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36480 ok36480)
