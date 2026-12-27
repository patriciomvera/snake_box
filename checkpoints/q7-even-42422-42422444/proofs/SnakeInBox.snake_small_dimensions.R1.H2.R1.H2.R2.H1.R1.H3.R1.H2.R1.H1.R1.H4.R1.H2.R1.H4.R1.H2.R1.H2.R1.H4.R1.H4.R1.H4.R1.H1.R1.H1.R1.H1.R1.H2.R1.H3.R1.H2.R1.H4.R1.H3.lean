import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s31668 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 136348502523956) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 103915460059301) (lf 9371765739143089799212) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989769868) (lf 1103496269726875696) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023603) (lf 855785095276511268) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 9371900836136794882072) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 1008916274136809524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161600663) (lf 6494001586253917896712) (lf 14161600663) (lf 14161600663)) (lf 2105599)) (node (node (lf 10805780631) (lf 112163071557696) (lf 10805780631) (lf 10805780631)) (node (lf 9371806279240076607646) (lf 9150449853951027707962) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202699612367) (lf 7453250294686092181516) (lf 140202699612367) (lf 140202699612367)) (lf 3522875)) (node (node (lf 12013887651) (lf 125351036878888) (lf 12013887651) (lf 12013887651)) (node (lf 179227241021511) (lf 8412724220483030745172) (lf 179227241021511) (lf 179227241021511)) (node (lf 1892581) (lf 7674566193072293806102) (lf 1892581) (lf 1892581)) (lf 3539321))) (node (node (node (lf 1089541) (lf 1117015861950873696) (lf 1089541) (lf 1089541)) (node (lf 11745452199) (lf 7822338316140471222316) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 6124949611188743929864) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800679) (lf 891813892429758502) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 17046683688) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957909034) (lf 1144030862041055284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101141145) (lf 855785093397463048) (lf 15101141145) (lf 15101141145)) (lf 3514795)) (node (node (lf 155035032051730) (lf 116561923440716) (lf 155035032051730) (lf 155035032051730)) (node (lf 106115288670369) (lf 8412724206189379584058) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490641) (lf 6051225691885624573972) (lf 141302345490641) (lf 141302345490641)) (lf 3457353)) (node (node (lf 1026915284114751620) (lf 1026922976333217832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614601) (lf 1103463281693196296) (lf 114912455614601) (lf 114912455614601)) (node (lf 15973564586) (lf 7453367393773962166294) (lf 15973564586) (lf 15973564586)) (lf 10201653272))) (node (node (node (lf 13221798021) (lf 126454038577176) (lf 13221798021) (lf 13221798021)) (node (lf 3959857203) (lf 864791188308672564) (lf 3959857203) (lf 3959857203)) (node (lf 1745107) (lf 7305577260705321746440) (lf 1745107) (lf 1745107)) (node (lf 25233924212) (lf 7453340386469849055280) (lf 25233924212) (lf 25233924212))) (node (node (lf 10182981044251920580612) (lf 12885426228) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953559227) (lf 7527109351664846848054) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253801626) (lf 7453376393276635529224) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211559)) (node (node (lf 14966579355) (lf 136354072559706) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 9371900858127027437632) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 7674584206371291693076) (lf 1892579) (lf 1892579)) (lf 3490139)) (node (node (lf 26940786647049) (lf 1008922871206674472) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893214411) (lf 720657312494387220) (lf 13893214411) (lf 13893214411)) (node (lf 17114718383) (lf 7453340374375221149722) (lf 17114718383) (lf 17114718383)) (lf 13422911560))) (node (node (node (lf 1155211) (lf 9371765728147973521432) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 1026922976333217844) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 7453178234893030866952) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089087) (lf 1071965575314260038) (lf 2089087) (lf 2089087))) (node (node (lf 12282175639) (lf 123157516910646) (lf 12282175639) (lf 12282175639)) (node (lf 106115691372703) (lf 9371864823832450269238) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008927827197329612) (lf 6051225687487578062860) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3522861)) (node (node (lf 123158188531864) (lf 900814488306286632) (lf 123158188531864) (lf 123158188531864)) (node (lf 125908377182403) (lf 9371927884122838220872) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369543845) (lf 909828289731313684) (lf 15369543845) (lf 15369543845)) (lf 3244397)) (node (node (lf 12550758563) (lf 864785690750517292) (lf 12550758563) (lf 12550758563)) (node (lf 59928551661581) (lf 134702523777060) (lf 59928551661581) (lf 59928551661581)) (node (lf 974947) (lf 909828290536620064) (lf 974947) (lf 974947)) (lf 9060122664)))) (node (node (node (node (lf 1335429) (lf 918844284206678088) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 8043618180232095678508) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 134704134553680) (lf 14027448519) (lf 14027448519)) (node (lf 1108019663920054450) (lf 936849888569327652) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 106505) (lf 426024) (lf 106505) (lf 106505)) (node (lf 106115288719513) (lf 954875276826345524) (lf 106115288719513) (lf 106115288719513)) (node (lf 2040021) (lf 7453232278088559411208) (lf 2040021) (lf 2040021)) (lf 17249018081)) (node (node (lf 88520954912905) (lf 125357211287616) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028256) (lf 9371846811632964010042) (lf 175926223028256) (lf 175926223028256)) (node (lf 9371954918371161129118) (lf 855785093665898508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326271)) (node (node (lf 24741763391523) (lf 837769590141796392) (lf 24741763391523) (lf 24741763391523)) (node (lf 15503843527) (lf 8412724223781565628506) (lf 15503843527) (lf 15503843527)) (node (lf 1892553) (lf 7453223278585886048278) (lf 1892553) (lf 1892553)) (lf 3391869))) (node (node (node (lf 2483200005) (lf 10200875032) (lf 2483200005) (lf 2483200005)) (node (lf 16040452263) (lf 8412670155297269645356) (lf 16040452263) (lf 16040452263)) (node (lf 15101206735) (lf 7231754255613330292744) (lf 15101206735) (lf 15101206735)) (node (lf 2040055) (lf 7305793449980110340134) (lf 2040055) (lf 2040055))) (node (node (lf 12013707411) (lf 105564659515436) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 1144034160575987764) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909840411) (lf 936849886690279432) (lf 52232909840411) (lf 52232909840411)) (lf 3162391)) (node (node (lf 120409073868947) (lf 126457528238156) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445602264933595545776) (lf 7822320312737077985344) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709890896033) (lf 6493974571253223391252) (lf 123709890896033) (lf 123709890896033)) (lf 3293515)) (node (node (lf 56628540153895) (lf 1008911876090232872) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455598217) (lf 1103478674856214536) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 6051252716781923729434) (lf 7315693613) (lf 7315693613)) (lf 981868290710913048))) (node (node (node (lf 1368199) (lf 83566373699608) (lf 1368199) (lf 1368199)) (node (lf 12550856883) (lf 981884780365135924) (lf 12550856883) (lf 12550856883)) (node (lf 1794259) (lf 5682272789415183171592) (lf 1794259) (lf 1794259)) (node (lf 1007675) (lf 7674737344151785357360) (lf 1007675) (lf 1007675))) (node (node (lf 954846693886673028) (lf 14630469684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564735) (lf 9150422830154240180278) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 6493920523659648335884) (lf 6510321755) (lf 6510321755)) (lf 3375401)) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 9371954901322555981888) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 828753600833699860) (lf 1859747) (lf 1859747)) (lf 3408225)) (node (node (lf 1333091880732491784) (lf 1026940568519524392) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13893198019) (lf 1103469879702585366) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 8781388857392947822624) (lf 17114718415) (lf 17114718415)) (lf 14228217940))) (node (node (node (lf 1155085) (lf 8043618169236979400728) (lf 1155085) (lf 1155085)) (node (lf 11437512780695877238806) (lf 900825483422728244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832803989) (lf 6493974564656153624584) (lf 14832803989) (lf 14832803989)) (node (lf 14093884496544902398014) (lf 7305793463174249873470) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253401) (lf 139650191573046) (lf 1253401) (lf 1253401)) (node (lf 105015911309487) (lf 8265123229802647207990) (lf 105015911309487) (lf 105015911309487)) (node (lf 192422991355994) (lf 828750301761896460) (lf 192422991355994) (lf 192422991355994)) (lf 3473717)) (node (node (lf 6644080675) (lf 1026915279751708712) (lf 6644080675) (lf 6644080675)) (node (lf 117111747289221) (lf 9372062992111659581512) (lf 117111747289221) (lf 117111747289221)) (node (lf 65427854647335) (lf 7305793440084505690132) (lf 65427854647335) (lf 65427854647335)) (lf 3482023)) (node (node (lf 26941055131661) (lf 981879282806980652) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 936838890701586468) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007699) (lf 7674728328156437577760) (lf 1007699) (lf 1007699)) (lf 116557292929064)))) (node (node (node (node (lf 1597575) (lf 1026932874287022156) (lf 1597575) (lf 1597575)) (node (lf 792728653582860428) (lf 7822284272944942678060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1103492972131467326) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 8191210142822503530532) (lf 958517) (lf 958517))) (node (node (lf 270345) (lf 13422362664) (lf 270345) (lf 270345)) (node (lf 105565532897432) (lf 1035940071326974004) (lf 105565532897432) (lf 105565532897432)) (node (lf 1843353) (lf 7305676339897124077576) (lf 1843353) (lf 1843353)) (lf 17248821441)) (node (node (lf 10268876937) (lf 112163608428616) (lf 10268876937) (lf 10268876937)) (node (lf 106115691421873) (lf 9150503897146556252218) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457348688) (lf 936849886958714892) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440961)) (node (node (lf 55528894308389) (lf 1026920777309929512) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 9371972930014716657754) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040009) (lf 7453277321781414592534) (lf 2040009) (lf 2040009)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 102264782405656) (lf 10000343173) (lf 10000343173)) (node (lf 3288703017) (lf 9371927868729675431980) (lf 3288703017) (lf 3288703017)) (node (lf 15101206729) (lf 5534689829625983565832) (lf 15101206729) (lf 15101206729)) (node (lf 17114783927) (lf 828759099868315690) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 119858310889516) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 1144037459110920244) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 7305766411889671651336) (lf 122610379350219) (lf 122610379350219)) (lf 3326231)) (node (node (lf 981886983751221386) (lf 123159530176596) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9445602263833815416992) (lf 7822338327135587500096) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 7305631310497920057364) (lf 141302345375905) (lf 141302345375905)) (lf 3391829)) (node (node (lf 819750800901554310) (lf 954873077803057192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712329) (lf 1103490769484300296) (lf 1712329) (lf 1712329)) (node (lf 24562753638) (lf 6493992588950267789338) (lf 24562753638) (lf 24562753638)) (lf 1138728))) (node (node (node (lf 4899151881) (lf 774702702281457688) (lf 4899151881) (lf 4899151881)) (node (lf 12550824083) (lf 1116992771199516724) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 6493929528659879837704) (lf 14698569875) (lf 14698569875)) (node (lf 1711434936395595868) (lf 936853188446388286) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1252030384833749010) (lf 16643981364) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 69823216705591) (lf 8412580088802280210486) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 7674512144379207122956) (lf 6510321741) (lf 6510321741)) (lf 3162411)) (node (node (lf 6510092321) (lf 139653278580836) (lf 6510092321) (lf 6510092321)) (node (lf 46734143692867) (lf 7822338331533634011208) (lf 46734143692867) (lf 46734143692867)) (node (lf 59930162274341) (lf 7231916391796985692180) (lf 59930162274341) (lf 59930162274341)) (lf 3539297)) (node (node (lf 163831125205026) (lf 1144037459110920232) (lf 163831125205026) (lf 163831125205026)) (node (lf 1679437) (lf 1103473178908606496) (lf 1679437) (lf 1679437)) (node (lf 17248936145) (lf 828759099197227040) (lf 17248936145) (lf 17248936145)) (lf 15033524320))) (node (node (node (lf 918828891447050372) (lf 9371810764144247308312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107859607) (lf 1008911876090232884) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728711) (lf 7305631303900850290696) (lf 1728711) (lf 1728711)) (lf 140204310388927)) (node (node (lf 18143619751945) (lf 116560715481146) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551866527) (lf 8486529194683838267446) (lf 140200551866527) (lf 140200551866527)) (node (lf 123710025195679) (lf 828752500785184780) (lf 123710025195679) (lf 123710025195679)) (lf 3408183)) (node (node (lf 87650737709102135901454371) (lf 100059182432296) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7822338331541218279556) (lf 8412697194487219961932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911047) (lf 8191246162823429537812) (lf 16040911047) (lf 16040911047)) (lf 3506547)) (node (node (lf 26941055082509) (lf 1116987273641361452) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 101166210834470) (lf 121509793849485) (lf 121509793849485)) (node (lf 679987) (lf 828753601907441700) (lf 679987) (lf 679987)) (lf 100064886702132)))) (node (node (node (node (lf 1335443) (lf 1117009264881107028) (lf 1335443) (lf 1335443)) (node (lf 11879702699) (lf 8265042159511796252716) (lf 11879702699) (lf 11879702699)) (node (lf 8781650092566125297862) (lf 5460866824533992112136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 7453277330577507614758) (lf 2023543) (lf 2023543))) (node (node (lf 663585) (lf 15033172008) (lf 663585) (lf 663585)) (node (lf 1116998273120780440) (lf 1008922871206674484) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101239497) (lf 7231916385199915925512) (lf 15101239497) (lf 15101239497)) (lf 3252619)) (node (node (lf 12416458905) (lf 125357748158536) (lf 12416458905) (lf 12416458905)) (node (lf 141300197744817) (lf 8265123232001670463546) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321437) (lf 6272568606372032331796) (lf 15101321437) (lf 15101321437)) (lf 3178821)) (node (node (lf 94569074278532) (lf 918836583665713192) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477224663142137864) (lf 9150621011627589025888) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16040681643) (lf 909828289865531414) (lf 16040681643) (lf 16040681643)) (lf 3408255))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (node (lf 12953460909) (lf 8486529189186280128556) (lf 12953460909) (lf 12953460909)) (node (lf 5704933443) (lf 6493920521460625080328) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 882806693846089776) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 136350985551916) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 1117019159478976564) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 7453367386077380771848) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 12819112095) (lf 139652204838996) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 9150503900445091135552) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 6125057704176870785044) (lf 15504023779) (lf 15504023779)) (lf 3539285)) (node (node (lf 8486322024707295297670) (lf 981896874993221672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 134702523580428) (lf 1663051) (lf 1663051)) (node (lf 1958095) (lf 7453277323980437848090) (lf 1958095) (lf 1958095)) (lf 12214951990))) (node (node (node (lf 900803497552822404) (lf 6863008534118911098904) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1387172460461703188) (lf 918836583665713204) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51132995510293) (lf 7453160220494521352200) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007261) (lf 936856486981271620) (lf 2007261) (lf 2007261))) (node (node (lf 87421443301523) (lf 109963377180726) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115691405487) (lf 9371846809433940754486) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832853197) (lf 6493929530858903093260) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 105563922088088) (lf 94561490010152) (lf 105563922088088) (lf 105563922088088)) (node (lf 55531042086981) (lf 9150503904843137646664) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 8781442893991406600212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457381)) (node (node (lf 11611234467) (lf 1117019159478976552) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 1103490771094913056) (lf 42336231399437) (lf 42336231399437)) (node (lf 1712305) (lf 7674638256163890004000) (lf 1712305) (lf 1712305)) (lf 15436177510))) (node (node (node (lf 1695883) (lf 9371846792941266337816) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 1144019866924613684) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826967) (lf 6493992579054663139336) (lf 1826967) (lf 1826967)) (lf 1153061708849987774)) (node (node (lf 84122774184073) (lf 126456320278586) (lf 84122774184073) (lf 84122774184073)) (node (lf 9371810785588751548590) (lf 7379562422871689527354) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202833862815) (lf 828753600296828940) (lf 140202833862815) (lf 140202833862815)) (lf 3359035)) (node (node (lf 15235063971) (lf 112155286732840) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172896167501956) (lf 9371981929517390020684) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526599) (lf 7453178242589612261398) (lf 131407143526599) (lf 131407143526599)) (lf 3424633)) (node (node (lf 11068532859376786243596) (lf 7379517379178834346028) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793800333) (lf 134702523875376) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 7010528450110397169700) (lf 2007251) (lf 2007251)) (lf 123154362794036))))) (node (node (node (node (node (lf 1106053) (lf 1026920779927552054) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 7084387488397454164012) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 134702926594110) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 882806693040783396) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 9150593950447406153752) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 1026930672914726964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568218308758) (lf 828753600028393480) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 17249067233)) (node (node (lf 101715094462601) (lf 116561118134336) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 7527172404258653405242) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 828759097855049740) (lf 140202699612319) (lf 140202699612319)) (lf 3211583)) (node (node (lf 15235113123) (lf 126450682724392) (lf 15235113123) (lf 15235113123)) (node (lf 179227241013314) (lf 9150611997831264501844) (lf 179227241013314) (lf 179227241013314)) (node (lf 16711999717) (lf 6272631657866327261206) (lf 16711999717) (lf 16711999717)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 1144037459715145824) (lf 1409359877) (lf 1409359877)) (node (lf 12819226795) (lf 8265060173910305767468) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 6272523563778688778248) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 909828290939273254) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 11543150636) (lf 1812127763) (lf 1812127763)) (node (lf 11585104751532957909018) (lf 1008926169741606964) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1117015867118911640) (lf 882806691161735176) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3547567)) (node (node (lf 155037179535378) (lf 119860458373196) (lf 155037179535378) (lf 155037179535378)) (node (lf 141300197695665) (lf 9371954898024021098554) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025113761) (lf 7453178241490100633620) (lf 123710025113761) (lf 123710025113761)) (lf 3490121)) (node (node (lf 125355869642884) (lf 1116994970222805032) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646791) (lf 1103464381204840456) (lf 1646791) (lf 1646791)) (node (lf 15168258218) (lf 7674728322658879438870) (lf 15168258218) (lf 15168258218)) (lf 10201686040))) (node (node (node (lf 7231862348606289805445) (lf 136349643374616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3557187619) (lf 900819985864507444) (lf 3557187619) (lf 3557187619)) (node (lf 14698586323) (lf 7453151213295266594824) (lf 14698586323) (lf 14698586323)) (node (lf 2039993) (lf 7305793455477668479024) (lf 2039993) (lf 2039993))) (node (node (lf 83572884127876) (lf 13422362676) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685107373) (lf 7822257256844736544822) (lf 12685107373) (lf 12685107373)) (node (lf 990912328639266970) (lf 7674737322161552801800) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227943)) (node (node (lf 12819095703) (lf 139652607492186) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 8265123235300205346880) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 8191093040436098662420) (lf 15504007363) (lf 15504007363)) (lf 3293535)) (node (node (lf 1333091880732508196) (lf 1026937269984591912) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410282221763) (lf 1103472078591655956) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718439) (lf 828752502127362080) (lf 17114718439) (lf 17114718439)) (lf 13691314252))) (node (node (node (lf 1269899) (lf 7084387477402337886232) (lf 1269899) (lf 1269899)) (node (lf 65425170161687) (lf 1035930175722176564) (lf 65425170161687) (lf 65425170161687)) (node (lf 12544308438262509764628) (lf 6051252706886319079432) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 69826438225983) (lf 936859785516154954) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12282159251) (lf 125356540198966) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 8486457137089800208438) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826911) (lf 6493947545257412608012) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 1335331) (lf 918828887084204072) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 9150611991234194735176) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099004218327990436) (lf 936849887495585812) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3285391)) (node (node (lf 6862972516324592599178) (lf 900814488306352172) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114947140) (lf 1103486373316771876) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 936849888300892192) (lf 974931) (lf 974931)) (lf 9328558120)))) (node (node (node (node (lf 1597573) (lf 954873081225707592) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 8412553061706957799468) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 114361558327376) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 1071957877390688292) (lf 991349) (lf 991349))) (node (node (lf 270349) (lf 12214255656) (lf 270349) (lf 270349)) (node (lf 136902151184567) (lf 981896874993221684) (lf 136902151184567) (lf 136902151184567)) (node (lf 1745049) (lf 7674593206973476683784) (lf 1745049) (lf 1745049)) (lf 17249018049)) (node (node (lf 101715631349909) (lf 126456722931776) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187619047604256) (lf 7822338323837052616762) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 882806691430170636) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 29139809902627) (lf 864791188308672552) (lf 29139809902627) (lf 29139809902627)) (node (lf 8486430125394151096454) (lf 8486511200076538052698) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999689) (lf 828753600967917590) (lf 16711999689) (lf 16711999689)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 94568200896536) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 9150539918246993887276) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 7305541231908302716936) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130743) (lf 7674728331454972461094) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 109962706092076) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 1026943867054456884) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961290) (lf 999900281473581064) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211543)) (node (node (lf 837756402512576650) (lf 136353133035596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9445602264933595545760) (lf 8412616123096857378880) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17248821457) (lf 828750302298767380) (lf 17248821457) (lf 17248821457)) (lf 3342667)) (node (node (lf 1324087979945549858) (lf 1026926274868150312) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1646789) (lf 134702523547656) (lf 1646789) (lf 1646789)) (node (lf 7315497005) (lf 828750302701420570) (lf 7315497005) (lf 7315497005)) (lf 1008889888475185176))) (node (node (node (lf 1630343) (lf 900803493189976088) (lf 1630343) (lf 1630343)) (node (lf 12282388643) (lf 1008906378532012084) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 5903633718300100444168) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 882809992917844030) (lf 1007725) (lf 1007725))) (node (node (lf 116558232961156) (lf 15033172020) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356244535) (lf 7379562420672666271798) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 828743704692031500) (lf 6241869909) (lf 6241869909)) (lf 3408169)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 8486529200181396406336) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 7305658332095684329492) (lf 1876069) (lf 1876069)) (lf 3440993)) (node (node (lf 1400875) (lf 1144034160575987752) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 134702523662358) (lf 14698537163) (lf 14698537163)) (node (lf 2105583) (lf 828753601639006240) (lf 2105583) (lf 2105583)) (lf 14630838362))) (node (node (node (lf 112711552835717) (lf 9371783742546483036184) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091763) (lf 918839882200645684) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295802005) (lf 828750301493461000) (lf 14295802005) (lf 14295802005)) (node (lf 14093884496544365527102) (lf 7674728344649111994430) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18143619768341) (lf 105565599039546) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911309471) (lf 8412697182392592056374) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321435) (lf 7305631306099873546252) (lf 15101321435) (lf 15101321435)) (lf 3506485)) (node (node (lf 2886000675) (lf 1035922479140667432) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 8265096220299510841420) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 7453367392674450538516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359091)) (node (node (lf 59926672416811) (lf 1008900880973856812) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912724082829) (lf 1103503965503078436) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007667) (lf 7674737335355692335136) (lf 1007667) (lf 1007667)) (lf 123154362794024)))) (node (node (node (node (lf 1204363) (lf 1008922873824018516) (lf 1204363) (lf 1204363)) (node (lf 846773498580123788) (lf 8412580083304722071596) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 1103490773510832196) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 7674755351953225105444) (lf 2040053) (lf 2040053))) (node (node (lf 401417) (lf 13690830888) (lf 401417) (lf 401417)) (node (lf 136352328261814) (lf 1117004865827602484) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040009) (lf 7453250292487068925960) (lf 2040009) (lf 2040009)) (lf 3162371)) (node (node (lf 12416393365) (lf 116561655005256) (lf 12416393365) (lf 12416393365)) (node (lf 106115691389105) (lf 8265096210403906191418) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348640) (lf 7453340366678639755276) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3506497)) (node (node (lf 55528894341157) (lf 1035927976698888232) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 9371981937213971415130) (lf 44535120453641) (lf 44535120453641)) (node (lf 136354878750920) (lf 855785094336987158) (lf 136354878750920) (lf 136354878750920)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (node (lf 4362477609) (lf 8412724198492798189612) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322191048) (lf 5903624711100845686792) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023655) (lf 7453277332776530870314) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 123156845821996) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 1035953265466703924) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 7453340364479616499720) (lf 122610379350171) (lf 122610379350171)) (lf 3424537)) (node (node (lf 8043618172539877081226) (lf 125358553464916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 8043699256020504772672) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005126304) (lf 7453205263087864905748) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3424597)) (node (node (lf 1035923583015338118) (lf 1026930672914726952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399305) (lf 1103492968507588616) (lf 14027399305) (lf 14027399305)) (node (lf 24562876527) (lf 7453223280784909303834) (lf 24562876527) (lf 24562876527)) (lf 11543863340))) (node (node (node (lf 4899282953) (lf 8412490000317058220056) (lf 4899282953) (lf 4899282953)) (node (lf 837769598262853778) (lf 1144014369366392884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 828744803935240200) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 999903583229689918) (lf 2105589) (lf 2105589))) (node (node (lf 152833727062034) (lf 17046683700) (lf 152833727062034) (lf 152833727062034)) (node (lf 1432179870104240182) (lf 9150449851752004452406) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 6241820749) (lf 5903633720499123699724) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 106113677910169) (lf 136354877866086) (lf 106113677910169) (lf 106113677910169)) (node (lf 46734412161093) (lf 8043699260418551283784) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382426180) (lf 7305703368091958116372) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375461)) (node (node (lf 102816082665643) (lf 1035953265466703912) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921925) (lf 1103478676466827296) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248936113) (lf 7231916398394055458848) (lf 17248936113) (lf 17248936113)) (lf 15301927012))) (node (node (node (lf 112161729912970) (lf 8412616101106624823320) (lf 112161729912970) (lf 112161729912970)) (node (lf 105015642841255) (lf 1026926274868150324) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 7453205256490795139080) (lf 1728663) (lf 1728663)) (lf 140203773386943)) (node (node (lf 10330320810210796666888) (lf 119859250413626) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 140200551833775) (lf 9371972910223507357750) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603743) (lf 7010501415318493364236) (lf 17114603743) (lf 17114603743)) (lf 3424567)) (node (node (lf 11208532131) (lf 102258474123304) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 8412724216084984234060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 7674755343157132083220) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 59926672416781) (lf 1144008871808237612) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 882796794684669990) (lf 121510062301381) (lf 121510062301381)) (node (lf 111830139851395718072385586) (lf 7453232293481722200100) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 109960223064116)))) (node (node (node (node (lf 1597587) (lf 1008926172358901850) (lf 1597587) (lf 1597587)) (node (lf 11879702695) (lf 8412616112101741101100) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 5534653800828964536328) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 7674638259462424887334) (lf 8523817079) (lf 8523817079))) (node (node (lf 663601) (lf 15301640232) (lf 663601) (lf 663601)) (node (lf 136352328261784) (lf 1026937269984591924) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101239449) (lf 7305703361494888349704) (lf 15101239449) (lf 15101239449)) (lf 3260675)) (node (node (lf 12416393353) (lf 126457259802696) (lf 12416393353) (lf 12416393353)) (node (lf 106115557171377) (lf 8412697184591615311930) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212113) (lf 828744804740546580) (lf 123710025212113) (lf 123710025212113)) (lf 3162439)) (node (node (lf 125355869642914) (lf 954865381221548072) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614661) (lf 9372063005305799114848) (lf 114912455614661) (lf 114912455614661)) (node (lf 15235375275) (lf 936849887629803542) (lf 15235375275) (lf 15235375275)) (lf 3441023))) (node (node (node (lf 13221601413) (lf 119856968712216) (lf 13221601413) (lf 13221601413)) (node (lf 105564995961004) (lf 9150611975841031946284) (lf 105564995961004) (lf 105564995961004)) (node (lf 5704933395) (lf 828743704423596040) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161204) (lf 891813893100847152) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46732801122323) (lf 139649520484396) (lf 46732801122323) (lf 46732801122323)) (node (lf 855787295844155546) (lf 1144040757645852724) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245001371) (lf 7674728314962298044424) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 14966595743) (lf 123159932829786) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 8043735284817523802176) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 6493992585651732906004) (lf 1876195) (lf 1876195)) (lf 3359067)) (node (node (lf 26940786663461) (lf 1026932871938015272) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486237360156401730) (lf 1103496267310956556) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1958063) (lf 882806692369694746) (lf 1958063) (lf 1958063)) (lf 12483387450))) (node (node (node (lf 109960357789828) (lf 7084369463003828371480) (lf 109960357789828) (lf 109960357789828)) (node (lf 11363716796102272647188) (lf 954865381221548084) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308438262509879364) (lf 7674521149379438624776) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007229) (lf 999906881764573252) (lf 2007229) (lf 2007229))) (node (node (lf 100615582834835) (lf 112162400469046) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115691405471) (lf 7822338321638029361206) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 7231799293808627335180) (lf 15101305045) (lf 15101305045)) (lf 3326251)) (node (node (lf 123156108132504) (lf 819749693805658152) (lf 123156108132504) (lf 123156108132504)) (node (lf 97926090784102505085681668) (lf 9371864833728054919240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604257418382180388) (lf 855785094202769428) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3506533)) (node (node (lf 12550774955) (lf 1144050653250650152) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 1103496268653133856) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248690353) (lf 855785095008075808) (lf 17248690353) (lf 17248690353)) (lf 16644104312))) (node (node (node (lf 1302663) (lf 9150503878454858579992) (lf 1302663) (lf 1302663)) (node (lf 135802505322663) (lf 918844280247222324) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023623) (lf 828752500516749320) (lf 2023623) (lf 2023623)) (lf 1153061708313116862)) (node (node (lf 101715094462613) (lf 136351925076026) (lf 101715094462613) (lf 101715094462613)) (node (lf 9371810785588751548574) (lf 8043645209526441345082) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14967070927) (lf 7305658327697637818380) (lf 14967070927) (lf 14967070927)) (lf 3391803)) (node (node (lf 11476983971) (lf 116553870114856) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 9372062994310682837068) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 828750302432985110) (lf 127008828350631) (lf 127008828350631)) (lf 3449251)) (node (node (lf 97318390292645) (lf 7527091331768779194412) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769924) (lf 101166881923120) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007219) (lf 828759099465662500) (lf 2007219) (lf 2007219)) (lf 123154631229492))))) (node (node (node (node (node (lf 1138821) (lf 918836587625283642) (lf 1138821) (lf 1138821)) (node (lf 103915460059277) (lf 7379535393577343860780) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989720716) (lf 134703329247300) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1859763) (lf 891813892295540772) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 9150611964845915668504) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 1117002666804314164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843413) (lf 7231871349203642138632) (lf 1843413) (lf 1843413)) (lf 17249067201)) (node (node (lf 10268893321) (lf 119859653066816) (lf 10268893321) (lf 10268893321)) (node (lf 35738356162593) (lf 8043681238323460374586) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587343) (lf 7010555458514021908492) (lf 17114587343) (lf 17114587343)) (lf 3277119)) (node (node (lf 8338730055520019054755) (lf 136347495333928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893181639) (lf 9371972926716181774420) (lf 13893181639) (lf 13893181639)) (node (lf 15504023753) (lf 6493992586751244533782) (lf 15504023753) (lf 15504023753)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 1035953267949748324) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 9150503889449974857772) (lf 16040452267) (lf 16040452267)) (node (lf 14027448525) (lf 6493884492663606050824) (lf 14027448525) (lf 14027448525)) (node (lf 7986798647) (lf 936849888703545382) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 100067101294636) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 1026940568519524404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 891813890416492552) (lf 1794139) (lf 1794139)) (lf 3383707)) (node (node (lf 120407194820755) (lf 123158993305676) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197630113) (lf 9371972912422530613306) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305041) (lf 6051252713483388846100) (lf 15101305041) (lf 15101305041)) (lf 3195211)) (node (node (lf 1368103) (lf 1144016568389681192) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 1103469878763061256) (lf 13490512009) (lf 13490512009)) (node (lf 130857051963562) (lf 7674737329858134196246) (lf 130857051963562) (lf 130857051963562)) (lf 83571943735320))) (node (node (node (lf 1122439) (lf 139648178307096) (lf 1122439) (lf 1122439)) (node (lf 3557187603) (lf 918834384642424884) (lf 3557187603) (lf 3557187603)) (node (lf 14295916739) (lf 7674512142180183867400) (lf 14295916739) (lf 14295916739)) (node (lf 1040507) (lf 7674728336952530599984) (lf 1040507) (lf 1040507))) (node (node (lf 954846693886673028) (lf 13690830900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559213) (lf 8264979114614571089974) (lf 12953559213) (lf 12953559213)) (node (lf 999919527894007962) (lf 7674755336560062316552) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260711)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 8486484164185122619456) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 8781388850795878055956) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 1333088032240467976) (lf 1144030862041055272) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13758980291) (lf 134702523645972) (lf 13758980291) (lf 13758980291)) (node (lf 16040911055) (lf 7010501426313609642016) (lf 16040911055) (lf 16040911055)) (lf 13691347020))) (node (node (node (lf 1400971) (lf 7379535382582227583000) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578662) (lf 1116994970222805044) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916741) (lf 6125039683181291503624) (lf 14295916741) (lf 14295916741)) (node (lf 14093884496544902529118) (lf 999913478834339920) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12282224791) (lf 126456051843126) (lf 12282224791) (lf 12282224791)) (node (lf 140200686117039) (lf 9150539923744552026166) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701915) (lf 7453178237092054122508) (lf 69825498701915) (lf 69825498701915)) (lf 3391797)) (node (node (lf 2617548835) (lf 954857684640038952) (lf 2617548835) (lf 2617548835)) (node (lf 125907840344261) (lf 9150620998433449492552) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 999900282278887444) (lf 1892455) (lf 1892455)) (lf 3309935)) (node (node (lf 1417261) (lf 918828887084269612) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 855774097408770084) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974899) (lf 7453340377673756033056) (lf 974899) (lf 974899)) (lf 100064886702120)))) (node (node (node (node (lf 1204359) (lf 1026930675263766600) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 9150422824656682041388) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 134705074077790) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 7453340379872779288612) (lf 958565) (lf 958565))) (node (node (lf 401421) (lf 12482723880) (lf 401421) (lf 401421)) (node (lf 136901614297241) (lf 1008918473160097844) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843401) (lf 6494019600652427411464) (lf 1843401) (lf 1843401)) (lf 2105569)) (node (node (lf 10805780629) (lf 136352327729216) (lf 10805780629) (lf 10805780629)) (node (lf 175926222913568) (lf 8043699252721969889338) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051105) (lf 891813890684928012) (lf 53332690051105) (lf 53332690051105)) (lf 3375425)) (node (node (lf 29140078370853) (lf 918834384642424872) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 9371954915616207143002) (lf 1646665) (lf 1646665)) (node (lf 2040037) (lf 7453232285785140805654) (lf 2040037) (lf 2040037)) (lf 3441021))) (node (node (node (lf 4630814725) (lf 10200973336) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 9371900847131911159852) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 7453115184498247565320) (lf 14027432137) (lf 14027432137)) (node (lf 17114783975) (lf 8191237165519779430438) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403111059) (lf 112161729380396) (lf 10403111059) (lf 10403111059)) (node (lf 103916399583387) (lf 1035951066443415604) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 1071957875511640072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227927)) (node (node (lf 981871590588432522) (lf 139651667968076) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9445602264933595480224) (lf 9150485886046581620800) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101206689) (lf 7010483405318030360596) (lf 15101206689) (lf 15101206689)) (lf 3391821)) (node (node (lf 1324114368224616482) (lf 1144019866924613672) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13490495625) (lf 101164197568520) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194458083372) (lf 7453205266386399789082) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 1035911486239457304))) (node (node (node (lf 1122313) (lf 1026904284635398168) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 1026920777309929524) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 6051207670890045292552) (lf 1728659) (lf 1728659)) (node (lf 1007709) (lf 891817192172601406) (lf 1007709) (lf 1007709))) (node (node (lf 116558434312324) (lf 15301640244) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823350956091) (lf 7822284278442500816950) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869901) (lf 7231790286609372577804) (lf 6241869901) (lf 6241869901)) (lf 3457321)) (node (node (lf 4362346521) (lf 126459138850916) (lf 4362346521) (lf 4362346521)) (node (lf 8338874188302428700867) (lf 9371972915721065496640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930162520133) (lf 7674593213570546450452) (lf 59930162520133) (lf 59930162520133)) (lf 3490145)) (node (node (lf 163830185680930) (lf 1026943867054456872) (lf 163830185680930) (lf 163830185680930)) (node (lf 14698504387) (lf 134702523695130) (lf 14698504387) (lf 14698504387)) (node (lf 1958097) (lf 7453232291282698944544) (lf 1958097) (lf 1958097)) (lf 14630871130))) (node (node (node (lf 94567463469188) (lf 7527136356769936703512) (lf 94567463469188) (lf 94567463469188)) (node (lf 101717107957927) (lf 954868679756480564) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 7010483398720960593928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358887615) (lf 7674737351848366751806) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 13745439023113) (lf 109963645616186) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551866551) (lf 9150593966940080570422) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195727) (lf 7453205258689818394636) (lf 123710025195727) (lf 123710025195727)) (lf 3522869)) (node (node (lf 3422871587) (lf 1116987273641295912) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 8412670172889455689804) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007367) (lf 7674728321559367811092) (lf 15504007367) (lf 15504007367)) (lf 3391859)) (node (node (lf 24741897609229) (lf 1026915279751774252) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849541) (lf 1103512761596231716) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 7674755349754201849888) (lf 811091) (lf 811091)) (lf 125353654517800)))) (node (node (node (node (lf 1335435) (lf 1026937272333533268) (lf 1335435) (lf 1335435)) (node (lf 846771849111306380) (lf 9371810775139363586092) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714439) (lf 1103496271069052996) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 7453250308979743342630) (lf 2007269) (lf 2007269))) (node (node (lf 663561) (lf 14227767336) (lf 663561) (lf 663561)) (node (lf 1116998273120780440) (lf 1144026463994478644) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1646745) (lf 828759097586614280) (lf 1646745) (lf 1646745)) (lf 3195139)) (node (node (lf 101715631349897) (lf 119860189937736) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691389089) (lf 8412670162993851039802) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457250336) (lf 5682272796012252938260) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522881)) (node (node (lf 125905692565667) (lf 1144014369366392872) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 9372063002007264231514) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040878283) (lf 882806692101259286) (lf 16040878283) (lf 16040878283)) (lf 3359103))) (node (node (node (lf 13221568645) (lf 109961363914776) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 8486511174787770613804) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 6051198663690790535176) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 909828291207708714) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 125355869110316) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 1117018059967332404) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 7674701293364533772296) (lf 121510733439179) (lf 121510733439179)) (lf 3490073)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 8265060184905422045248) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 7674566191972782178324) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 1035927981061849222) (lf 1117002666804314152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399305) (lf 1103496267042521096) (lf 14027399305) (lf 14027399305)) (node (lf 1958119) (lf 7453232287984164061210) (lf 1958119) (lf 1958119)) (lf 1105972))) (node (node (node (lf 40134926082057) (lf 9371720692151699734552) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140480991253) (lf 864793387331960884) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995624981) (lf 7231799291609604079624) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105565) (lf 891820490707484740) (lf 2105565) (lf 2105565))) (node (node (lf 1252030384833749010) (lf 102266795671606) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1432213954964701238) (lf 9371810780636921724982) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15101305051) (lf 6051207673089068548108) (lf 15101305051) (lf 15101305051)) (lf 3244331)) (node (node (lf 123708011454623) (lf 139653412798566) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530505183301) (lf 8265060189303468556360) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426148) (lf 7453277320681902964756) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391845)) (node (node (lf 11745468587) (lf 1117018059967332392) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921869) (lf 134702523744288) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105553) (lf 7305703374689027883040) (lf 2105553) (lf 2105553)) (lf 15301959780))) (node (node (node (lf 1302667) (lf 8486403077401597247512) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 1035933474257109044) (lf 105015642841239) (lf 105015642841239)) (node (lf 1827015) (lf 7674566185375712411656) (lf 1827015) (lf 1827015)) (lf 1153061708850118878)) (node (node (lf 1261025489527668744) (lf 123157785346106) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 140200551833759) (lf 9371981917422762115126) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321375) (lf 7453223273088327909388) (lf 15101321375) (lf 15101321375)) (lf 3506487)) (node (node (lf 11476967587) (lf 105557411659816) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 9150611993433217990732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 8191291198819703324692) (lf 16577781959) (lf 16577781959)) (lf 3375481)) (node (node (lf 59926403915789) (lf 6863008545114027376684) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1103496269055787046) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 6494019616045590200356) (lf 2023669) (lf 2023669)) (lf 116557561364532)))) (node (node (node (node (lf 1597603) (lf 1008926172627337306) (lf 1597603) (lf 1597603)) (node (lf 12819243183) (lf 8486403088396713525292) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 5903588682303826657288) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 855785095410728998) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 15435874344) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1035944469373550644) (lf 1531963) (lf 1531963)) (node (lf 14295834777) (lf 7453277314084833198088) (lf 14295834777) (lf 14295834777)) (lf 3326211)) (node (node (lf 6789122479188201341064) (lf 136352864600136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115557171361) (lf 8486484160886587736122) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321425) (lf 7231799298206673846292) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 1026915284114751620) (lf 981886979388424232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 9372063007504822370404) (lf 13490512069) (lf 13490512069)) (node (lf 15973761226) (lf 999900282413105174) (lf 15973761226) (lf 15973761226)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 123155503644696) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 9371972904725949218860) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 7010429355525432049672) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161204) (lf 909828291610361904) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46732801155093) (lf 12214255668) (lf 46732801155093) (lf 46732801155093)) (node (lf 846779546229620890) (lf 1144050653250650164) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253867210) (lf 8191237149027105013768) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293467)) (node (node (lf 10671579287) (lf 125358956118106) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 8265096213702441074752) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 828752501322055700) (lf 15369789635) (lf 15369789635)) (lf 3391835)) (node (node (lf 22542605918217) (lf 1117004865827602472) (lf 22542605918217) (lf 22542605918217)) (node (lf 181424519471170) (lf 1103464382010146836) (lf 181424519471170) (lf 181424519471170)) (node (lf 17114718439) (lf 909828290133966874) (lf 17114718439) (lf 17114718439)) (lf 12886040640))) (node (node (node (lf 900803497552822404) (lf 7379517368183718068248) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1387172460461588500) (lf 981886979388424244) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308438262509879316) (lf 8191029983444245594120) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1810621) (lf 1071964475802632260) (lf 1810621) (lf 1810621))) (node (node (lf 10268893331) (lf 116560447045686) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117051) (lf 8412634131997808754742) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305037) (lf 7453160222693544607756) (lf 15101305037) (lf 15101305037)) (lf 3391789)) (node (node (lf 123158188531870) (lf 837764092583575592) (lf 123158188531870) (lf 123158188531870)) (node (lf 117111747289283) (lf 9150539933640156676168) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789637) (lf 882806691967041556) (lf 15369789637) (lf 15369789637)) (lf 3539301)) (node (node (lf 11745452195) (lf 819749693805723692) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 747687706351681572) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753461969072) (lf 882806692772347936) (lf 140753461969072) (lf 140753461969072)) (lf 16644137080))) (node (node (node (lf 1433735) (lf 9371864807339775852568) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 954873077803057204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1630359) (lf 7453223270889304653832) (lf 1630359) (lf 1630359)) (lf 1148553160883421374)) (node (node (lf 88520954929289) (lf 139650460008506) (lf 88520954929289) (lf 88520954929289)) (node (lf 9371810785588751483038) (lf 8265006138411358617658) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114587355) (lf 7453232280287582666764) (lf 17114587355) (lf 17114587355)) (lf 3440955)) (node (node (lf 12013854883) (lf 119852807651368) (lf 12013854883) (lf 12013854883)) (node (lf 179225227747394) (lf 8412697198885266473044) (lf 179225227747394) (lf 179225227747394)) (node (lf 135805189808295) (lf 7231844335302459260950) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 103915728511147) (lf 7822239236948668891180) (lf 103915728511147) (lf 103915728511147)) (node (lf 8117504253868195217548) (lf 1103489672657010736) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 7010555471708161441828) (lf 2023651) (lf 2023651)) (lf 125353654517812))))) (node (node (node (node (node (lf 1204357) (lf 900825487650652224) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 7527109346167288709164) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 134703463465030) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 909828290805055524) (lf 1728691) (lf 1728691))) (node (node (lf 927837191354269830) (lf 11543085096) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 9076653868811560468630) (lf 1144024264971190324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1745097) (lf 7305658325498614562824) (lf 1745097) (lf 1745097)) (lf 2105593)) (node (node (lf 12416393367) (lf 123158187999296) (lf 12416393367) (lf 12416393367)) (node (lf 175926223028272) (lf 8412616119798322495546) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587295) (lf 7453277316283856453644) (lf 17114587295) (lf 17114587295)) (lf 3309887)) (node (node (lf 1351717) (lf 139646432870440) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 9372062998708729348180) (lf 15503777987) (lf 15503777987)) (node (lf 2040039) (lf 828752501456273430) (lf 2040039) (lf 2040039)) (lf 3375485))) (node (node (node (lf 4630618117) (lf 1144039659006836836) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 9371864818334892130348) (lf 12819226791) (lf 12819226791)) (node (lf 14027448521) (lf 828739306377019400) (lf 14027448521) (lf 14027448521)) (node (lf 17114800375) (lf 7453340380972290916390) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094675) (lf 102266124582956) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559979) (lf 1035947767908483124) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909905947) (lf 909828288926007304) (lf 52232909905947) (lf 52232909905947)) (lf 3178773)) (node (node (lf 120409073901723) (lf 125358016593996) (lf 120409073901723) (lf 120409073901723)) (node (lf 7121298999747529801888) (lf 9372062984415078187066) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101304993) (lf 6125039689778361270292) (lf 15101304993) (lf 15101304993)) (lf 3260747)) (node (node (lf 56627600613411) (lf 954868679756480552) (lf 56627600613411) (lf 56627600613411)) (node (lf 13490512009) (lf 1103472077786349576) (lf 13490512009) (lf 13490512009)) (node (lf 7315693645) (lf 7674755344256643710998) (lf 7315693645) (lf 7315693645)) (lf 954846692946640920))) (node (node (node (lf 1237127) (lf 774702701744554008) (lf 1237127) (lf 1237127)) (node (lf 3959873587) (lf 954863182198259764) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 8191020976244990836744) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 8191237171017337569328) (lf 1007707) (lf 1007707))) (node (node (lf 116558434312338) (lf 14227767348) (lf 116558434312338) (lf 116558434312338)) (node (lf 105565801365676) (lf 8412553067204515938358) (lf 105565801365676) (lf 105565801365676)) (node (lf 1810525) (lf 8781587002582412951560) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 9150593972437638709312) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 6494001592850987663380) (lf 1859779) (lf 1859779)) (lf 3342687)) (node (node (lf 1333091880732508168) (lf 1008926169741606952) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14698520779) (lf 101165002874900) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 7453223284083444187168) (lf 16040911023) (lf 16040911023)) (lf 14228185172))) (node (node (node (lf 1663115) (lf 7527109335172172431384) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578646) (lf 1144016568389681204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804037) (lf 6272613635771236352008) (lf 14832804037) (lf 14832804037)) (node (lf 14093884496544902529086) (lf 1071971072872398928) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6715326495144419672198) (lf 136351656640566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200686117023) (lf 9371900852629469298742) (lf 140200686117023) (lf 140200686117023)) (node (lf 192420978090074) (lf 6493974566855176880140) (lf 192420978090074) (lf 192420978090074)) (lf 3424565)) (node (node (lf 2885984291) (lf 1008900880973791272) (lf 2885984291) (lf 2885984291)) (node (lf 125908377247941) (lf 9371981927318366765128) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 1071957876316946452) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 26941055131685) (lf 954857684640104492) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 1103496268921569316) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007715) (lf 7305793446681575456800) (lf 1007715) (lf 1007715)) (lf 112159246352424)))) (node (node (node (node (lf 1335431) (lf 954875280248963148) (lf 1335431) (lf 1335431)) (node (lf 846773498580123812) (lf 9371783753541599313964) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 134706147819630) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 7674701308757696561188) (lf 958549) (lf 958549))) (node (node (lf 663565) (lf 12885426216) (lf 663565) (lf 663565)) (node (lf 136902151184537) (lf 1026932871938015284) (lf 136902151184537) (lf 136902151184537)) (node (lf 2040033) (lf 828755799051681800) (lf 2040033) (lf 2040033)) (lf 2105537)) (node (node (lf 101715094446217) (lf 139650862661696) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691421881) (lf 8412634134196832010298) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 909828289194442764) (lf 53332689952801) (lf 53332689952801)) (lf 3408193)) (node (node (lf 55528357437477) (lf 1008906378532012072) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 8486529214475047567450) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876169) (lf 6494019608349008805910) (lf 1876169) (lf 1876169)) (lf 3473789))) (node (node (node (lf 9463472261) (lf 100065759117336) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 8265123224305089069100) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206733) (lf 7674476113383164837896) (lf 15101206733) (lf 15101206733)) (node (lf 2089207) (lf 7674737338654227218470) (lf 2089207) (lf 2089207))) (node (node (lf 12013723795) (lf 116559775957036) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 1117015860944044084) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584816600607743361050) (lf 7231979435594699227144) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277079)) (node (node (lf 981886983952621706) (lf 119860995244116) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9445602264933327044768) (lf 9371846814931498893376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248821409) (lf 7231844334202947633172) (lf 17248821409) (lf 17248821409)) (lf 3375445)) (node (node (lf 127005875364007) (lf 918844280247222312) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 1103489669972656136) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 6272631660065350516762) (lf 1957999) (lf 1957999)) (lf 1116976279532273688))) (node (node (node (lf 2751668233) (lf 1116976278524985368) (lf 2751668233) (lf 2751668233)) (node (lf 12550824099) (lf 1035927976698888244) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 6124994647185017716744) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 909831590682116158) (lf 893021) (lf 893021))) (node (node (lf 1237015) (lf 15435874356) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 8265006136212335362102) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321749) (lf 7453151215494289850380) (lf 6510321749) (lf 6510321749)) (lf 3522857)) (node (node (lf 53330676293657) (lf 136354743648356) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 9372062987713613070400) (lf 1613893) (lf 1613893)) (node (lf 59930162520101) (lf 828759098391920660) (lf 59930162520101) (lf 59930162520101)) (lf 3514795)) (node (node (lf 163831125213227) (lf 1117015860944044072) (lf 163831125213227) (lf 163831125213227)) (node (lf 8043708269824413548682) (lf 1103472079396962336) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958065) (lf 7453250305681208459296) (lf 1958065) (lf 1958065)) (lf 15033491552))) (node (node (node (lf 112159649513604) (lf 7822284261949826400280) (lf 112159649513604) (lf 112159649513604)) (node (lf 101717107957911) (lf 981890277923356724) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 7231844327605877866504) (lf 1827027) (lf 1827027)) (node (lf 140204310388959) (lf 8191291225207982391364) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143619768329) (lf 112162668904506) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200551866543) (lf 9371954895824997842998) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 7674566187574735667212) (lf 140202833862875) (lf 140202833862875)) (lf 3359031)) (node (node (lf 6644097059) (lf 1144008871808172072) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167502018) (lf 9150539935839179931724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007335) (lf 7674737328758622568468) (lf 15504007335) (lf 15504007335)) (lf 3424627)) (node (node (lf 59926403964965) (lf 1035922479140732972) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 134702523793446) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 6272640672762163413028) (lf 811059) (lf 811059)) (lf 136348502523944)))) (node (node (node (node (lf 1597579) (lf 1035944471588290644) (lf 1597579) (lf 1597579)) (node (lf 846773498580074636) (lf 7527172396562072010796) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040845519) (lf 1103496271203270726) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 828759099599880230) (lf 2007253) (lf 2007253))) (node (node (lf 401441) (lf 14630469672) (lf 401441) (lf 401441)) (node (lf 136351858475160) (lf 981901273039798324) (lf 136351858475160) (lf 136351858475160)) (node (lf 2039961) (lf 7010555456314998652936) (lf 2039961) (lf 2039961)) (lf 3227907)) (node (node (lf 10805780617) (lf 123158724870216) (lf 10805780617) (lf 10805780617)) (node (lf 106115691323553) (lf 9371900854828492554298) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401323032608) (lf 5903633724897170210836) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3547567)) (node (node (lf 125905692565637) (lf 864793387331960872) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477224663142154308) (lf 9150612004428334268512) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040878251) (lf 891813891356016662) (lf 16040878251) (lf 16040878251)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 112160387203096) (lf 10000375941) (lf 10000375941)) (node (lf 12953460911) (lf 9150593961442522431532) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 6124985639985762959368) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 855785096081817648) (lf 2023607) (lf 2023607))) (node (node (lf 7748434236364146507923) (lf 126455380754476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 1144039658134208564) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733373595) (lf 7305793433487435923464) (lf 121510733373595) (lf 121510733373595)) (lf 3522841)) (node (node (lf 10805829783) (lf 136353669906516) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 8412634137495366893632) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 8191075026037589147668) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 1035927981531652230) (lf 954875276826345512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1646729) (lf 1103478675124649996) (lf 1646729) (lf 1646729)) (node (lf 2089199) (lf 7453250302382673575962) (lf 2089199) (lf 2089199)) (lf 1138740))) (node (node (node (lf 83572078723204) (lf 1026904284635496472) (lf 83572078723204) (lf 83572078723204)) (node (lf 1387172460461703204) (lf 900822184887795764) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 46734814781461) (lf 7305586267904576503816) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105533) (lf 909834889216999492) (lf 2105533) (lf 2105533))) (node (node (lf 152835740327954) (lf 105565330604086) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115691405495) (lf 9150485880549023481910) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853205) (lf 6272568601973985820684) (lf 14832853205) (lf 14832853205)) (lf 3260715)) (node (node (lf 123708011454617) (lf 139654620758136) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 8412634141893413404744) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604253569890156580) (lf 7674638249566820237332) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424613)) (node (node (lf 102815948431523) (lf 1144039658134208552) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551710789) (lf 1103489671583268896) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105521) (lf 7453277327278972731424) (lf 2105521) (lf 2105521)) (lf 15436144742))) (node (node (node (lf 1433739) (lf 9150485864056349065240) (lf 1433739) (lf 1433739)) (node (lf 100617327796375) (lf 1116998268757737524) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023647) (lf 6272631650169745866760) (lf 2023647) (lf 2023647)) (lf 1153061708850118846)) (node (node (lf 88520954929301) (lf 125356808634426) (lf 88520954929301) (lf 88520954929301)) (node (lf 7084410014100092207262) (lf 9372062982216054931510) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140202833862863) (lf 8781388846397831544844) (lf 140202833862863) (lf 140202833862863)) (lf 3522871)) (node (node (lf 12013838499) (lf 109955995041832) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 9371972922318135263308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 6051225692985136201750) (lf 15503777959) (lf 15503777959)) (lf 3408249)) (node (node (lf 11068532859376786292772) (lf 7084369473998944649260) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301325) (lf 1103503965637296166) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 828755800930730020) (lf 2007267) (lf 2007267)) (lf 119856096297012)))) (node (node (node (node (lf 7158066364012550996100) (lf 1035951068658057312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040468655) (lf 9371846803936382615596) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 6051162634893771505672) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 882806693175001126) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 16643981352) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 1117009263874179124) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950537) (lf 7674638242969750470664) (lf 16711950537) (lf 16711950537)) (lf 3449251)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (node (lf 106115557105825) (lf 9371927876426256826426) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321377) (lf 7305586274501646270484) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 125355399856260) (lf 1008908577555300392) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399367) (lf 1103458883646619656) (lf 14027399367) (lf 14027399367)) (node (lf 15973761194) (lf 7305793441184017317910) (lf 15973761194) (lf 15973761194)) (lf 3539327))) (node (node (node (lf 13221666949) (lf 125354526933016) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 837769590141796404) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 7231790284410349322248) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161204) (lf 936849889374634032) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46732801122309) (lf 12482723892) (lf 46732801122309) (lf 46732801122309)) (node (lf 855786745484361882) (lf 7379535399074901999670) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867162) (lf 8781532959386884407304) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359011)) (node (node (lf 12819095707) (lf 126458467762266) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 8486457142587358347328) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 7010501419716539875348) (lf 15369789603) (lf 15369789603)) (lf 3440987)) (node (node (lf 26940786663433) (lf 1144026463994478632) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 1103469879568367636) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718415) (lf 936849887898239002) (lf 17114718415) (lf 17114718415)) (lf 13422878792))) (node (node (node (lf 109961364447366) (lf 7822239225953552613400) (lf 109961364447366) (lf 109961364447366)) (node (lf 1499191) (lf 1008908577555300404) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 5903651732698609958920) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140753864720572) (lf 936857586492899398) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 100615985504407) (lf 119858981978166) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115691372719) (lf 9150503894947532996662) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832804045) (lf 7674521151578461880332) (lf 14832804045) (lf 14832804045)) (lf 3457325)) (node (node (lf 1008911880453079192) (lf 864785690750451752) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840311491) (lf 9371900862525073948744) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789605) (lf 891813891221798932) (lf 15369789605) (lf 15369789605)) (lf 3457383)) (node (node (lf 12550791339) (lf 837764092583641132) (lf 12550791339) (lf 12550791339)) (node (lf 59928820162573) (lf 1103478676735262756) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007735) (lf 891813892027105312) (lf 1007735) (lf 1007735)) (lf 17046790270))) (node (node (node (lf 1695879) (lf 8486457120597125791768) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 981894675969933364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023575) (lf 7674584199774221926408) (lf 2023575) (lf 2023575)) (lf 17249067257)) (node (node (lf 101715631349911) (lf 109964048269376) (lf 101715631349911) (lf 101715631349911)) (node (lf 9371810785588483047582) (lf 8412580091001303466042) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967070879) (lf 828755799320117260) (lf 14967070879) (lf 14967070879)) (lf 3506491)) (node (node (lf 15235080355) (lf 123151745187880) (lf 15235080355) (lf 15235080355)) (node (lf 1468229558448218178) (lf 9371927890719907987540) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9076870067985174806694) (lf 7453205264187376533526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553)) (node (node (lf 97318390292621) (lf 8412535047308448284716) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 1103490772168654896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023635) (lf 7453277329477995986980) (lf 2023635) (lf 2023635)) (lf 126452897726516))))))
set_option maxRecDepth 524288 in
private def p31668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37cc04b8dce9be73a7471a46af9be61abc6bc4d23805e011478546af84c205ac0178f8b1b5a348c3b986af1b79348e36a8f7903991abe02286ad1f0a1abc6914f8b805e3c3e0228e9b1b7937ce0b5829f03a21b5436987730f0a1b0c38180971be609847808f0584663d6a6f9c02f008a366474d8d7e8ec709847a746bb9b6a00bc0228f0b1b1a028c70a829f1e0a37ca34ccf990d323e2c70a8db51b1a0a7c0518121053e1aec3b186d71be707440e7816302ce07947878df29f173e2c7ce4f9f806e030a7cecf9d18c2024c6dc4f9d9f3e0a7c0b581d10daa1b4c3b987850d5a1b0c3818f011eb60cbc1818f9d1b223d3c07482909f3f324c7194db78276147c0ad46999f321a647c58e191913024c64446999b6e3e647cf8e191c2a363467e829f014607a434c81ce9f3f3e7c7d2ce331b223e8e14f816b1f43028c0e886998d321b527cfcc93053e05ac0e886d50ee61ab43618f011f3b06fc7cdcc590146035a7ccce411dcf024c6594db79b6a31846dc8ce51b6e06fc0f48ee69f2f3d140e84f9585860aea649c09319253e4e2848f918892130a7c7c5b71f1b1a0433d4f459e8a1aea7c5c2611b22024c62c47078e8a1c1a7c4c6550cba0ca2197ce3d037e329a193c32f0cae0c9a395c70b0e553dbe0188f6e9f0f10342004f85813e03ac068437780360dda7c1c173033d3e0606d80b6875300d41d4405b808a00cc02d4f7f881617727bec02f1d39015e08180569ef700cc74e4f7983ca3c321d3c3a700b53dde20480869eeb102c0434f7391aa0b3c4754f7181ce001c7944f6f81f2015a77ec03f1df91c963c287249edb019410c80869ed70c840ac4f6984f20c027b3c48506e113a633184e885ab198c16a4f658b02066a7b1c64305291db63c5876d0be5262616689889ec30b344744f5f807a3d7608980c29eb70a7c16947058ec61c1235ccf110d7103de07b82869eb305d4109471f8e161c7a7abc03904063d560ba81989ea708e41094f5182160a6a7a7c0a301a13d3610e82fc9e67182c79946cd8d9a1df27a5c22f06193d2616683068d9b1da436681c29e8f1e6437dc78b0df53d163b186d69e8700f40b9823903313d0601e80c29e0701841048f029e7f1de43884f3d843606c231ec63d1e7719443bb878b0f113ce63748f378ed21b3278bc07b1e2d18fe3058437099618fa350c6a10e6d3cd676485129e67186c31e4f059e0a1b5239ec78b0e791de63bd87788e631e2c3984f1b8c22090412c4ee782d63c6c78046f9860e3b9c37c4f31885e1772797c24104ad3cb609f83009e57091c16882a28f2b1e5c3ca8eee9e5303f402b4783822a3c82368c7830da13c9e0198ec09e4b01141da805e9e471dcc3614f21862a056278fc7970df13c7604183009d0f184412b8eed0c79016601880588d4b17cc3288e870ed519a635286689e3707343608f198f0a1b4a786c0611e193a460198e909e2f00c402b4f1580ce3c4e20380869e231dcc35646998d321ab406b4f0f8072066277fc0611dfd1aa63c186a89e1b00bc0364f0b81d2015a784c7630d753c1e11382828e371e0c38d47278d761d8c3934f058d321ab40694f03807201b2357c10f00ad068e35787630d89066e0cd8009034504be031812e9e0305ac0d54eff806e01b202ec04500b93bf623580c89df70124113817303653be630d86671def39f431d4ef5801600740cc4e7f8cce1a963ca86a50f0f1e1c328413380c604ca17dc61b1cfd0be617d808105f13bce04182fc8def1a042de86768d471a8c37b4ed99db21be20bfc17d02fe182231fc45d0e6e18fc350c6a10efd3bc630e863a9ddf186c76e4ed59daa1be2776c7770dcb1e2c372469f8ef21a7c38883069dd708b41834ee982ee007a773c6a50e193b9631186689dc7053c1844ee18e1a1bbe3cb86ee9dbf1444398878b0e913b7632286689db71e5476cc7970dc53a9e12c86e78ca23a9c373476f8ede17ca399c77b0e653b5e31386768d6b1a8435a473b8f2e1cea76ac7970ee93b4e34f86f304cd3b463bd86e69d9f08dc04346938446078a21fc437087e0d6c00087190f061a4a766c4d9078e0fea765c5111d931de43bd874a9d8f188c16782649d8b001c00d83709d8705d410081e29d7f195432e84db1d7d3b0602283b700b93afe0b0815b02720ca275ec0a901853aee16282c1140d14c61a1853081ef03dc05280c29d730b0c15e4eb78d0a3ad6162865e9d67020c0ad4059808a042402c4eb18e3a3abe3b186ae9d5b012c2078575871615b42ba86089d5718342ad8ea98ca21d5c753c77b0f1905de0bb81790c113a963218ea38232128a750c417010d3a7e26e84009d3b011474dc11500ad3a660228117075a016274bc10d09453a5626e84049d2701ec0ae4e91808a0ed402d4e8f81020572746c04500b50ebe02283af00b514c6033840f079d148629885290cbd146e290851b0cbd3a2e033833d1d150e6e204804b07360cec1c543a9808a0ea402c4e8b87ce101c1e74e898ca20c1c3c4878b0e1d3a1e3cb87869d0b182c31e85550eee1d563c587548dbf191c26685ab03ef07dc32886df0ed21e3a741c4dd0cbd3a0626484ac9cff18f43338e7d8eea39ee3cb87949cf302d409646418c16190273bc60b0c3e18fa223c445088e007a73ac649048e0b2c1504e7382f608840dc4e718352070a31dc60b0c75) (ReplayFast.packedGroup 6 0x1e2631786748f0b05ac0e686d51e223b0c07e81151ac236643b2c0a101a51b5e19d839d06e91b0e01c820d00d91b06339822b05fd1ab675485588d5300640d046998ac20dd207bcdcd01ee1a62336c6510e2a0c2219fc341067e1822334c22b0cda0bfa07bc0f719110a1608586c081f71a0c31784f30ce903e635480d281ef3df4711405781f219a402b80fb1b7238cc68380f703a3022c6eb40f79c8205ac6f98d55053e097c0e886d70e0a0b4c18186d51e4606ac142832f193a042c0de8dff1ea218ac01e8e7301ed0a1608480311d8103ee02b80fb1a0104863b8874d0a2103ee090805701f636b40458ce481f719a407c825f02d6015c07d86d70e0a04840468ced1a260c147ad40fb839a03ec0f48ce48243048402b8d00824319a402b80f904be05ac090828519ca07a40e686d51e4606ac0dd81bf1b6636f47bd8c60850b05ac07d86d50dae3c8c38281ab037606fc7828cb31c1a00cc73c41218cd205ac02b80f904be09f40908dc119ca35e40f486c3039a318436a81bf1e463c02090c16b01f61b547888f23035606fc09086ad196504860df81bb1f363dec6da8d8881f707440e6829f03d2344a02bc66901f2097c02b82851c8236e47198c9d053e05ac0e886d50dae3c447918f09035606f471e8dff00721d946eb81211aaa1e146c880a501f6030a3c2c0ef1e9d1d9664e825f1c6605ac7208db9053e074436a8f23035606f46ff80391c7a3e9409b80ff1e2d0a1602b828519251c0e0f2806c8d8300dc74d46bb8c6e0a1a142c66900ae03e41428de502d6097c35d81bf18e63184182829f1eb6074478c87028d7705ac12f8f010d823c640e8829f18c202446d642859dce097c14281370d7606ec0df8c7d065e2ecc01c80ff1d351aee0b58f010d823c640e881cd053e07940f38db30d5f00e4036428582d60a140df8c611b1a3162142c16b1e021b0478c81d1053e3e8202bc66900ae39046dc8e33053e05ac0e886d71e1204846aa8ec3021e38f202bc669050a015c787816b1d861d940818d611be6393a142c2850d5e3792142c02f01f23a7473c827d84fa180414246699c321a6470c8c891c4e33f435d443f8c8a19a221ec43d087d15d602585748ef70d0c75642fb8c8a0bea1d3c04b074d1dce0258f768edf1924795476b8c8a3be23b4c6451dc912ae32384aa8aaf18342ab45598c1a156212dc61104b50966308825884bb184412e445f8c1e117a231c60f08c51186307846088bb183c22e42578c22095a332c6450cc90a8632482a0895f191c25744ad8c8e12b23b3c6471d010a9632482a485471924151445b8c1e116a333c6450ccd19ae322866a8ab718342ad45538c1a154a2aac60d0aa91d960238f6e8eaf1dec3b746f38ef61bca359c77b0d651d3e3bd87568e5b1e2c3b547178f161cb236ec78b0db91a5e3b986968e2b1c5c38a47018e2e1c02376c7170dd91b8638b86e08d9f1c5c36746b78e2e1ada3a6c74f0e991d063a787408e6f1d3c39b47238e9e1c8a3afc7690ebd1c863b487208eb31da43ac469d8f2e1a720b8c79702e11c2e38587668e8f1c2c3a347458e8a1d9234ac7850d2919463c986508ee31e44328476b8f1219423b0c78f0ca11afe3c686508be71dc42f9469d8ed617ca2d6c7610b5905c635f817080031a74000469b8d36000234bc69700011a5634a80009d8700bc7604ebd80923cf274cc6111e5d39e60228f288f0704e43c1469380ca1a4a739c03d1d79373e0328ec2879f019c1e7407180c201c20d8c049036106e602481b8836b01240da41b3809206ca0dbc049036d078e03281e28717012c1c540e7808e039a02fc04500bd01be030806e80db0184036407380c201ca2b1c6150ac511b630b846c9823018c73c412d80c604b2095c063025504c603181308db300d474c46bd809239ca0e7c6830cbd03e60e780f91c8237947208dcf0d7a03fc72746bd826e30447ce40f981f21af436c8c9d0112341a36cc093011a30b235ec1cf1f3236e470c8e33053e05ac0e886d90e8a1af471e81211aaa03ec0908f9f1aa9048605081209f47151c00f4f9d808e039c0038e9a9f3303e47cc8f9c9f43024c6304f9f814a3e7a7cec093012e31ca6f9c0a11be53e6607c81cf1f3203fc0498ca69f3304dc02380e7000e3c5a74dc06100da056474d8f8b858a083a78bc06100de01b40ad81590d2213741628f0b8cbe17dc2d14e9b80c201bc036815b02b208343488e8281f3073c0238e9b1b723864719829f02d6074436c87450d7a3c5c6f980a11aaa03e47854f17813a048274dce9b039d3c2e78b80e680af015c71a4e9b9d363c2c7c54f97811a343a7c5c0971ee302346764f0f80ae36f2785c057012e378274dc047026e03f47b84e1583d2079c67a4df3853e3e5c0904dcd812e373267ece2300af00bc02380568d33023467e41cf8d32073c72086ad1bcb025c6f246ad8d5a373e0468d128d5b01140178e9b1c9d073e0e78db91c3238cc6da8d90839f1abc0e786ad1a03023468046ad8d5a023466e46ad8d861ab4369c08d19c91ab6130816b053e074436a86d30ee61e1435687030ec63d6c0748303060a0a446f046c384c205ac6da8ce503d2073436a87730d863c040dd8f0f006636ca6dac2611f45363614f8fa0839f38546da8d8d19fa0a7c05181e9039e1b643a286bd02411abe35d86af005e)) (q (ReplayFast.packedGroup 6 0x16840f587d50b5e1f7c2d48e7e9ff719747a9c06100ca3d4a7fcc06700c6112427e84c49feb192439641eb80ce019464440cf8f721fc4263865d0c161eec32480cf00c20194123861f0f7a099c37886f30df61cb43888e75060e08b40f582130f651fc63dc87bb00ea004c07387f11ff2122c7fa47f188f211fc3dd80cf0d1e1fc43dc8ff105920b4433c87de8fe3091c12087f09ff33fbc3e64ff18c3e3fc27fbc6fb0de13fd6067861f048e182c324806700ca1f243de84370596099c378876d0a6a168a769ced30f353fce30f82471fe3099c31d86a38d461e027f7c06700c63e427f6c2591fc31bb47f047578eae1e6a7f5c2c504720cc27d2cfa508b53fa632e83309fcf16dc2ee4fe58c1618ec3bb8fe38eaa1cb42f385549fc31e0431d4fdf844205ec0d94fdd84363f624d8c9c3136e0d544d84fdb8302060c3044fd982e606ca683c33b1a0d3f5e190823a9fab159c1c143818ace0e027e9c08d012e30727e8c139010d204610c81fb101b05d40f147958f2a1dd2404c80d10120d5c408480d86b20d4c4064ccd87aa0f4c6664fcf9e7639da7e6c4150ce915e623a83470cea15e41c54fcb843a0bda3b8c74d0ee13f260328fc78446021a7e2c6830ce93f0e08b805c9f83059c0f381cc86f3103c1bc4fbf827e0acc11182f69e13133c78485109f7b121424683709f773b443884fb985ae092415b4e7d85a239dc73e8edc9f6f06a470e4fb58a6e15527d9c74d0f393ec6345865e9f5f136c32f40cd814e04aa063c0cd000e031a7d6c34f08b50de61a1838a86df0dbc00583789f571a1c32f4fa980760fbc19e83709f4f08fc37682569f4b1cdc3b84fa389ca13242894fa19cf63e627cfc7310eaa154c7cec5ed08b53e6e221846c9ee3136430d853b078e12f47b8859c9f3316bc3324f9786ce11b27bec7170e913dee0708f798c6e120a7bbc63705013dc62d784e30cc93dbe11f82cf04cd3d6e1b385629ea30f1c6dc4f3d83b63ae2797c4e3097d3cb629d859c9e570b2415c4f2989b20f1c25e4f238e921442790c7370efe18ea78bc22305f93c463bb863a9e1f1a3c32f4f098e921d2c398877908ba178c31d4f05829e145a773cee704b13c061a785529df314fc29e801e9dcf179431d4ee5888612f2756c449097d3a8611a80869d3b0b0c32f4e9b8b82021a740cf3f061139e616483089ce7076c2cf4e4f8ca2177c31d4e4183b60ada71ec5b70ced38d612082a49c671cfc3bc863a9c4f088c1598f2c9c3301840434e15800e0662709c65d07f5383626c84c29c0f00ec0374dff8c2a067a6f9c5410b3933b66f98c73011233b26f9c091011630b26f6c4d509ba04b4003806e9bcb00bc0374dd789f6373622484bc9b8f04f4056812a9b8318bc33b43af806a0eba068c26101a136f62b083ab06e536e622484d509d612f26dac135025536ce095812f016a12f26d6c3b71d1936666c68eff006e082c0b080cd0c2e14826c8c5491f45363601b806f019a137c30b831e9b13082c32f4d7f8c6219d23b1c347068a1822192c4dd07f5068e1308763034606aa18fc325063e197a6bcc4090715355621b84aa9a6711ac1ba4d13826e0562683c39d071534060238143010d33f6291815e80af015c67ac5cf0b41339618d865e9967172433a4c93841601b2644c5b70b4131f626486be8bb7176c32f4c61810a10ca621c6850ced2ece0a382f68f2f137c32f478b85fe092415e42db85b6021a0e8c14703a10df619a837c80b316e4043405780ae016471e433f80820dc202cc05700b238d2197c33f06e907461158ea081ff14ec2d1405980ae0cbc6de405780ae016407f8d070f16074207fc09701fd1e4e12082a08da73a6476c82a08d730eb402e40ff80b21b4c02c80ff1a01016602b86b900b232743c580911bad1e4600e819e8f1f095c372870f060d1e36069869b9d5e1a6a3c5c315027204640ac4785881210ca07bc5d50cbd016635c8c930d7203dc02c81bf065e31823c1c20d0cbd1d961fb806e80b3025c02c41039e3e1e1a02cc05902051c0e0d086d5803a0dca02cc059023236b2081c05700b2040c6d646b982363b0a197c09701fd045606986b9024503e606080f90d4d042608482f681ff03dc02b805901fe3dc40df81bb1f2e026c0468115185a3a4467a4115998a3dec70940ff837e06ec07f8c731b8e3a4404d8dec81ff04e408a831501fe03a40ac411583760cbc7038e910136398a07fc1bf037605ac18a81390462026c0e686d51e22056408a8c7d01fe331202cc09300b110ae0bb81a0850b105419d838a820704e4790405981ee015c02c82851ee203a40468c2d1a1e05ac18a8f7b1c2a073436a8f2302050a1602c82851a4631ca142c05900ae348c653813901d23c82084c22b0ce9040e0d5825f0521016602b808d00b233b4616808d0f06343a02cc09b01ee01646398ded02063a446e3410382d6079c0e686d51bc23c44761810f020634cc3b28d7e80b303dc02b8059021200e4381805701ee0164084809b198a05ac0e686d51e22329c07fcbb302720c541428c43014203fc361852102bd04265d9813902d631f40f381cd0daa3c8c0d5825f0212310c1428ca6821331f40f381cd0daa3c440508ca7021203fe07f80d318b1042618a829080b3015c09c809b005e1e1402c810900de1e0c0ad842b1cc51e167bc878501ed) (ReplayFast.packedGroup 6 0x40ae1668eee8db7159c19c86daa053003400180c2a04f1ddc812c6e504ad408e245829aa043064474c47e58fca190280fc1930b52156a80ed0111949406e05c814b0239015e2d48056a03315542f386bea02f01146515015809640541c983951ad140560258045202731041c78c3ea00f011c0229006a0230e4c1ca8e54a01f02f4231478f847e1e3a70dc1c11c35403617d8256a0170b2414347e18fc202f43f45001808e011480080e9091236743219005200f35ec8038c3b008e0114804c0eb18a5401e0238d7b008a31aa6bdcd7b01de03c468d4d7b9a5603b46bd5005801a000c064500381da366a6cec07b02b535966558d9d01da3592800c4970f4134b669687a09b5f36bc78d4d978096011c0228d97194a03bc6ef4fff809201146418e17038237c27fec1bf037a37ea7fdc1bf0f493fe6001800f033d37fe32d8dfe9f9f0edc02f4fb984920b0c15c4f69805e017235cc0350d713d4e20a838a9e1715042d24e618d0232ca72ec2271ed137f61f78745867a0f3a394c6310ced1b6e1de85b10e8a1ca208ac4d9077e375a051c0a301d604520d6c56702d61b6c0d68dfd0d8d1b6e11881cd0db637f638585b09bf30db401e85629beb053c6f7ce810c8136a61608fb89aef233441f80bd126534b63da80bd0f8d34a63bb87550aa5349e160865e9a4316f431686749a33110468bc6370c11337e2d38cde9a2b1a4475a4d058062017267fc5ef04b533d60708637092a3382679c5e30bca3ff2670c449097a0de42414cdf86aa154a61ec1391f911f361ab8f9e8f830f1c20147bb8a7607542cf47b3899213942554377800e0dda37bc03b00e10ff672e8cad072239820fac611187907be6418e1f07223882090c75d0d9e070a081c29f002f1eec00b848f03de1f72079c62d0ded005e0f780170fb9033e0f88cfe80af063c2ad40178912015c345864901e601e403a87d1092e124c0ad80170bb210cc198865d07f9005e3e484cf0c1e1ecc0fa81210f82019c0308017000a10743e2858d06ea0ffa02bcce1019e1f34679806700c6019402b8075002600142548489092e056c06287b302061e8a66dccf519be0f4c66d4cf587aa0f646d14cf380ee00540d843fd80ce018467983b107560ff2679c06700c2005c002858d06ea100a670c68b01e601dc03a8fef1ff2125c32e83011863056c19547b98ee2144a0f7c1ef0f71209626e8c3083df1ecc0f78825051e1f443e684db03ea187c305864918621f14266863c904b1ecc0f78ce10fa21f244128c310f8920960fa860b0c92134c32886ed00ce019407f882499c31ecc0f787d109aa131c123861f0c161924033806503ea1f243e684370b4614d435248278be6200e39b845a83df1ecc3dc880303dd20963ea87b703263a62401c28f0f9a132430586491f9e07d603380650b5203fc3ea41ef81e61ee430f860b0c92018403287c9099e1edc31d87770dca1cb474c81f503de33fa3fec5af0ccd1f963bb86e51e3503ce079829f0f651f8e030800500ca00540cf82148fb3018403282128d6b155417dc7590dd10a7e1628f5284c308fc12c40f381e61eea081c06700ca03fc3db81e5000a005403181a10faa064c6908da901d635da079c0cf053e03cc3d8801503ca00140cc826100ee00540d8800500ca37bc17d8df5037e040c63b42fb80ca01dc00a81b1062633ca130c18d0f6d040e2c78e8c81e703cc03280670b4103ce0f28015000a067414f86b5019e03cc3ee860b00ee01d403285af020609843ec82fb0602209c0c78df88fb3079400a8005033a01dc0d880650fc6063c6f787b90b7a06a43ec47e39006187c12382a10dfa1bcc13281a90b7a2092130c1e5002a00140ce82c90fc601dc00a81b100ca33ca081c1e5002a00140ce80770362192403287e50fda091c2d4810305420b243f182608207131c3058102862b182c16882fa853f019c0328cf50d6a197432a807700ea0a7c19681eb06010a7e0f28061000a005418a8ce1053e34140cc87fc99c30794002801519c134160f681e71a0930f63738e988d6b033c61e86b499e709843dc46b58d1e1ad2671c7770dca3a62670cce303323382671c06100c607b40f38ce2987b0c3c18d81e5000a00540cc80770362018403287b90f621edc0c68ce104c20a7c3feccf303d237f23f1c7e3031a064c3f647e38fc6063c3fe4c3180ce018421784008d6b019c0328f0a84c337e46c182611bdd127e21b845c81e71224079428f80ce018c26b8ffa81e70a3c13380f30f71099e3d187b7017a1f22079c0670f9203cc26584cf0f9a36e43e840f380260a3c00280c300ee00540d88ec1019e01d403280630f761e8c3db87b1048e096437186eb0dde1cdc079849f04ce30dc6188261187a117418084371ff21f32133c24701de345413385e308b9127e6938c331a2e09840df8d2d062634a2079c2470f6e096437586b50f620a3c3d18013000a030c760807502960c540ad80f300aa127c3e040f381e630f41308c369a2b346414f8d149ffb11746d8c2591b5f1bb439c4ce180c201940318ce11b5e07a46d84ffb8886130a067c0cf002601d47fd80e69bff37fc10a4ffb892e1f723efc7610eb2154a067c7bb0fbe033a73fc5390c111fc610a8005002a067a3efc7b905a207ac3ef40cf8fe21eec06787b90c3e182c263864900ce01947fd87b301fe))) (q (q (ReplayFast.packedGroup 6 0x14ac32f40c5821a11940af800d0006149426d80c5188d1b6e023804518aa14561c78c5a82bf057c086846510361b6c32f852b0a2a311a404c38d1011311e02290151889206e022800d0006185c0628ba08db7138c36d47e9885e01ba36dc14b0cba195c29980970bb201144098c3888cb119436d87e90a5a02440258d31208a377a3f4c46501221fa40258d59208a34c23f4c4650096357c81e8dde8db71b6c1ca84650096397c8228d6e8db7012c08684651caa41146b4446587260e44086804b08ca41042ec80931c7111961c6810d07220e4c232811309221b6a232c38d021a0e441c984650fd210bc6238d6c8fd340a436dc6db1ad91ace27387470d6111961c98391021a0e3403f804b0d661194089849108664102359cced1ad911961c98391021a0e342328c470122359a232c07f188e10ca086c38d0022000c35983710916000c1c680110d660434321837108ca057c271804b008e120c31b82968d67043400680030d661fa23fcc049008a322c04c8c648fd31fe43f48045103610bc622481b821a1fe43f484dd071a331440d808919920fd46654cc98126332240dcc190bb2022466847e98ff21fa4086838d198a0d3c40d86db011233441fc8c191997024c6ab4c1980fa0c8c11d85d71b110c8e1918ce49037011462283f5183201142ec808d18711fe63f4810d0726011403d8099013630cc61c81191ed51fa602587e90ff235bc0258045012a310218ec31d02b106ae0b281aa8ff31fe408646a18d4219023f5c04b008e180c2fe84828fd304343fc804500963544620410d903601143f48c3b008a04342ec904b18d51fa6665881b071a00440018f5d06ea0d3c34c8fe10b1a17647ff87e90fde1fac32084cf1a693f8624890049997206c1c6801100063d741b883f50112332a7aec81b08d6011461d80931a9f17646a7481b8096011440d846b1bd330ec6af83931ac5206e022881b1ac632a408680911bc5206e40d8045072640dc61d481b809640dc6af410d821a206a6cac6070c02120a6bac2fb0ab51e563ca8f328217042c8144d7189ba0dc26a9c2c302553536001806e9a6f000c0364cc58022000c30b861506e9205666283d9185d203e12482b89013202440783551029127e265849e8a2b044c623415f8a2a204c0af4c47890a4012411cfe11e3520866f183931bbd207e6f383931bd1206e23590048ff311ac3fc4813890a40da3fcc11320091ace23580c58226031228ac15f0a2a0e34023900110421acc623881f0c3a18ec3bb86e50e62206c1c88d370ff2128c3d58d9d1b291fe6245881308be17c412c87f89037057c00680031eba14548008821188e207c30e863b0eea39ec3bb87310d66057c0248045190632ac2b38cad0b9a32a41c78ca308d6204c23184cb0cca206c27e8822988f057c1c680110006353428a815f0d66311c02480451aa6320c651838f195217642c08c950fd606ec7fc8c7a9aa741140af4c47871a00440018c471a9b11ac6a5c58106e935060de8e08988f0e441c98c469a6f044c69b4c47809601243f580550f56044c8208e1f0bb240e2359c15f206e1acc28a848b1a6d1ace0af804b008a1aca0afc15f009601146208c47012a35ba69ac7770e62118a623c04b02be35c428e851502be01140258c410092352c2ec8d411aa5057e0af83910a2a0e346238d3500921b6c2ec8d491a9e35060df87ea9a6b0e441c98d351ad934de3d580550fd534d669a82091a8134d60248d4d037a1faa623c15f0726311c6ba852d012234da623c51d0a3e024469a415f82be05be247900082bf0114623815f092230ec1c6816f188a122c7528099186505be022904f023230ca0afc04502be147c28e8c33013231120afc04518764124622807b008a026404d8c3318720c840af416d82de05b434e47e78c761a743ba4515808a142c20f87e7200214546228c3b209204646198045188a413e02285d9012e30e2824c38d00fe10cc02284a309be11046ce846d18660fd40458c188a2b142c28a46b3a08a329228ac7e7083e400482480450a2a1d2c3bc86b301ea4134089810d18d5413632087aea0931f9c82485d9208a412e022809719291c8e32083990e461dfa824c045083e32a45da838d2002044c2518469012e327c823c5d70cbe0c6c14d4d6780f6056c6f447e78fce359c822c1132051410e1628f0e9e131a3c6934d978dca09723f3c41f0fce012c6b78d518bb2024c6a947e79ace107c1c683910db635b46a887e71b2e3fe46a04d978092353480081bd0fde19043bf874d012214523f3c0491a9a40041b385611a8206f43f787e70c8213447654d51871a0e4436d8d6d0092353480086991a8206f478446db80fe10cc2e686db19db17640498d508db70f442ec83e707ea33b436d8d5982323672676c0490126351a36dc6db0126356236dc0450db633b26b3c41f071a01fc02580491b2e358c6af8d4908660e441e88d5d07ce17346b086db1acd365e6cb903d821a36726cbc38d2002011c81e80e91b2e0e442518d9588d636540778ddca07b40f43d050419cbe40fe1c88e58a07b122c81b503b9c3e40e60df8e388d33004400186989fff3ff47ff4f098fde3c243f45037801a000c06542098ac23fe20cec5610412067281ac6150cbd40ce69486409f2f110426f8f96a063186c332502f878e1672816c6330b25) (ReplayFast.packedGroup 6 0x122c04c8000877b1a7c3204001871a0044001837107a2027c0228c7306721a64631802902ca000439583bc8707046402283830f860e0c08c85d909351dc63b88516893701a4022808b10110e0e08c80450706332c60e85d909350e0e1c68cc50232011463a8c2f18e2025c60c8c9e81a300ac1c6801100060344245837081a30e3401580d1196e003c08c804507de0e0c04787c3811631d21c1ccb7001e04640228c2f013230720b6c09b18d1042e25d812c81a30f9c672402b996e003c08c8383021600ac0b680d1071a01fc3e184328937025c61244578bf217d424140d1823205b424d80d108ae1f0e1f58045012e022c61240d1808a03420b6c045000631a47e983eb00dd00ae19b8cb70706003c08c80e9018a01140b687c3067200ac3e540d1812e3262015c09f0092011401587d318ca31a463680d10d563f4c34a8c3f02ca319c7ab8c628fa700ac04f8049008a025c64b8c8101a21aac34a8c3f011605946468c251eae31e23e1c0450f8505b665b8383001e0464022816d0f8731cc04b8c9c861f0a9c6e7416d801e0cdc65b810b0706046407480c500fa01ec0228003067205b418787c3186601bc1e887d305ee097c39286ab1f0a3d3c62f47d380060b0c03647c38cba04641c6807f008a100c219849b0f861f2e64c809718dd1f0e32e840308ad14960cc856288af1f1c1a987c282db0cdc19c800f196e042c1c18119018a0e3403f8cbf0a4a10cc2018cc709b2137c01587c70f96115c1ab86470fa6339c24b87c70c1e32dc07480c5013e012402287db0b02190406987d70eea1aac30e8695011605b46104ce7808a20267e98c688a4b149424d880901ed331e0228c6f011630a2404c0450c2a2ebc2018808997f0e346638045197e057a663c07f008a10cc1fb80f7197f2e9404b8ba882170cdc65b80450706042c0078119012e206a295c6810ce90e0e0228cb7001e176408c881b19ce0cdc0228cb7018a17642e78cbf0a56159c074809f066a034c7588382997f331c1c78cbe99cf026465d452b809201142958c84996f003c08c8337072232dc0488ce7199633ae04985d91ba5339e65b85d90122003c08c80890126339a672c07f0022000c219849b06e132de19b800f023232dc0488ca7871a0e441c983fd194e30640498dd8996f0cdc0078393072204641c6804b0122207c6388ca7811233ba649c73108b50ff66628c14833b1a0432f40258bfe181c143400f818a02e4007900701d2011419b8047033a314c1c9802520050676062800f01da067402280c50172003c80380e9066e405c1c780251951067600780c50172401c074807b02b20674022800f018a03b41c680e90172401c5d58465196e309c18f8cec833b003c07480c50172367480340258a5a3672007c337018a0114001800f19260ff4654838f1946026c64a8ca7004a00a4613819d18f5329e69a804519260e34062804718a6027c1fe8ca9066e0e3c6518ceb0d5633940248c831a6e1a6463d81650d2a0ce465383ef011e309a69bc07b090a122c0ad4d35808a324c1c683fd19520cdc1c78ca3013632546728bab00f60044001837108ce0c7c749849b02b13396649804507fa32a404c8c6a87fb324c6728ceb0d621c7c19b804519460cd40248c83009617347ea83fc99db023464a4ce5808a324c19b8ce507a20f9c65383390e4a1aac67547258e4a0ef2675cc93008a03140238c9118a533961c6807f0022000c6724c938126022419b83930722324c71f8e391996340a649c5d901120cdc1c9838d0096000c8208c091a2231c42eb8c930cbd31c6008800307f231c2648c09f01a50cde0258337192233ac8088e5f0bb2024c71d4ceb8096324419b8ceb012a397a675c04b199602246864ce59ece10ca665c00307ea01ba648c33700a2324265bc07b000605640ad806d0a4e3452648c337012a0cdc648804b1986046465b80491c5e3fec7244cc98a5e0c7618e865e998701ec08c8cc18a5a056a65bc3210c86046414d4c91866e012c6488ddf196e37546618d4d00962f6460c83f707f23302661c04b011233aa660cde7072a37aa65bc093066d3246048833698e3119c1b84c4789b21002620c41f0f9d30ce03d800d0006354c03647e987ee03da0afc52502bd0cde0258045000632946198c71066e0264661808b0fd230aa19bc0450096011c62b80c5194a30cc638809f01d6034c355838d066e02646614337808a012c638807f08660cdc012802b18560fd465b4337808a012c0238c57013e0124643808b18560fd465b83eb188233046488337187d3106001806d009601140ff8097193530fe0b5869498670464025804500f605640ad83210a5a326c04d8cc288cb004400184db1ae10436301846c818b11940628c3f021a01146ac9045209e30ca3b2c4a3035b137c220846c821b30fc232810d0096012402280031756329464185cd0bb20ff464a808d184e1d9407b8d37035a08146474c3f88ca04340258045187e3294651838f195130fe0868465208a311a40dc04b008a204e6378c75071e31c2295c38f1915042e64c838f193d0316232810d00960114062852b102631c40858c40902701144098c3f021631ba409c045102614b48228c3290270e3c0228c47021631d2295c0c508ca04340258045194a328c635838f0a5a32a2062c465008a03144098c3a82bf)) (q (ReplayFast.packedGroup 6 0x1f2c33c4ed784920bac15b4ed5856e04fc0964ea99d521552764c23f204d3ac608c82829d2708ac2ee4e8180d6084a73ec5391cdf18cc3044e5d8bae085a72ac1fd0bb938ee669863a9c6708f469a4de78c8a1dc26ecc08305fd37562f18edc9ba7144c764863a9b7b18bc3044d9d8916030a638c2c518e1362605380c2989b182c3068ab4900f19fc62640018002201a24ec2cf18d90d8e26f836308da12740614d81827e0bf26bfc73d1e4535f600d800b019104ce00c81328d13184c344865e9ae302f431f4d6f85362f826b4c623059e199a6abc2ed1aad359e75085dc9ab318cc2bf4d578c6219f26a9ced90f2535461668f331daa1e4a610cf1b1dda3cca3cdcc210f35353676d86669a9704f4056812c988718ec3bb86e50e62310a69bc5f108b934d681386409a331ddc3204cef8e5a1afc3bb8ed11dcd33b624b80c699d7190c6354ce7817a2112672c0e70905334e6cb8776999710dc3d94cc9886e1ecc30d8e32998f11343044cc587560dd2661c2c90f2932fe05e8832996f180c07180b6994f13943ca4c9d861a3cfc31d4c978c263eaa649c00b033d3206346853298ff1094209851898e73c842314c718c263ec2637cec90c8131b67408e7698d30dac633c1970ac53196305860f153d317e09a808698bb08e428c4c5b817a20f262cc5fd18951fce00087f28f7f00043df480b8002202a628c14f1059313e040812a989b189c33c4c4b8a723382624cc210df9310e22e8c418be2096261fc6450c3618f2619cf3b0c8130be30d861f14a530863bc8f328af311ec2bc4c1d8c4639f260dc0411b791f0626c87c09833185c68c49af843a3f4240dc1171f9d0ff60a083fc8217050408548198d1e3faa40bc1431cb920260498fd290030b3c3b446c1828e1b023d7c6850f5d08262b78208861f088c18747ff8d0234823fcc02f1d191fbe33f8ed68fd7105c3f0c225010d1f5e32287608fa7184432487608f97180415b47c3849209fa3d7c2e30e511eb60c785a91f691eae10d81b68f530064003819e8f4f18bc62147a582e606d2339c417028e19cc284472b89fa3ab2393c6830cf11c8e01e80ca8db7132c26989228d330d641ab89ae8ad3110c25f452f8282033228fc545003d05b630d816c8a331a3c2ee44e78ae23d4a232c2fd1afe0bda1fec411097614221ddc547078a16721c1c3830776228c0c888b4877706340c788cc8707221c44d819311110cde00580c2863b076c10742098bfa17dc301817f01f3086c0d940d183fe031601d806c80ff056c68a81588057169c2a940238c3a14dc694863a801f119c32f4001804600040078337008e01146ac802b069e0e4436d8c4b0bb2025c628402b801e008c6ac8047008a000419b802b189631546208c5b1996022c60d402b9ab2011c1c9807f008e330c0158ccb01220312015c047198602446be402380020cdc011802b072214b402380911afa332c062c08919a500ae011851d008e01140008337018a2e8c62e815f01a200ac60d40d1808e01140018ccb00de30cc62a83d107d6312419a8c59014212a41dd8727024500ae02380450002008c296808b1895008e000802b008e011419b802301a2082462640d1808e0004022802b071a003c19b8023198a119432180c50922411c6288049189e06ec3d284850fc100ae1c683370002008c023800f072600ac03fc0911b0100ae2328cc50a5e046418e4023808e1b6c1c883931b450006011800f066e00ac1c8839301a20e0c321838d07fa0004049807f1c8a39bc28c90468047003c0158643018a03b4011800101f10e0e0078cc30705126e26f846c870700ac19b839101a20244675407f8a16031401580ed066e0e44000809f01a61214358848f0f4e1d1c3d784e707061902015c0c5001e0004068849b01d600ac05c838d00fe01ec32184a3088211b426f815b0866206a068c001001e03141a780d10c86147c07587af0e46024428fc38d0022000c2b48d4b001e190c00080c501a2147c395834f0d320e64390877d20991a660628023090a0314007800101a2147c395864301f30e3407c451f8ad2003c321838d0002031428f802301da1a6424280f88d3300440018d4a8a3f003c1048cc30ad2190c068834f0002012c02480450732322c63f87210efa367428f86330fd615fc2e78641193e06ec3f7456980021ea43d58d9d090a03441a780c501da0e64390877d0092003c66180451916190c19b86990ad218ec40c80bd10011eae1c6800f198a1ea432180d1069e0004062807b0f5e1eb430e863b0efa1c841cc802301f2119466447a9801e190c068834f00020cdc062838d0022000c39587af0f5a187431d87770efa1cc43908399004603e423284851f7a329c3d383e71b721ea43d0c4cb086e116a07cc09f0946114c07c472b808a03b463a8ccb0bb2202234cc817017a1ffa24dc0010f410e0e3bb84cb086e324a0b6cef70cc9034600080c50022000c06880eb083e1eac7de8001018a05b41b38d2c82db031406880eb00020e3420f87ab0022000c242837481a30cdc1c9838d198a00040078045011e05b46ce8c1d18e203420b6c08f066e0e34000800f08ca05b42978cc5063b01ec18e416d808a0e4c60e838d198a119402280d1983205b2015c4851a5900060078cb700560e0c20d81190ff20cdc062800f196e00ac06883830232) (q (ReplayFast.packedGroup 6 0xa6a8a3c07d1a2f112468b4f939f26130210fc0850475086610c821f0b3d451610c81e2a287020411d51418b9e3cb2056c13d015a039a89fc0850866177270ac0191c2944f619e801ea2770cf479183cea273002400e8faa8b6716cc3858708a26f08e410b513589ca05b21a4c349079d31963088c64a26713ac6405131844e06ca897c6231edd2bde59382cb15ed442616683089c9343347dd8e989c8b14ec79685a302ea447264fc3c307f52b4e64f8e4507223922410c82118d526fe2d589be93b3159c4ec4abf936a273c20e89bc932f4424569498b859a2afa3b8c4d10ee126264cb89891315442e88e8f2c9ffb442c63d8ffd1be144b60c681c2a257063474c5129938a1e844e5512788de11dc0bb51258c6e331a88ec5a30b76078a31ec60b15ea18f203ec24b2239011e024807d008d448e1378608a24311fc88bc4730c11442e88b910aa23f1034219511d849a007a205c40b0865265e16782d1132d446e11481b29603134488c4ad396020b445695119883a145a88bc1c10376320a88ac637089a0934304511389c605b2888c2411a69443e7bd84a2a21b0b34150486b859621aa885ce171ffa3252884c2cf059a2b22883c0e51ef1441616682a11e8e19aa881c0a901561822880c44b069943fe146827e9aa73a641668d52a107090411f8ac499c7338c7994ec7848e35fe0d48ec6973313946bf407b939e06a45cc4047808e01ec17e827c85b713d4072848285b30b6416d4da38326420a6cfc25508c135d66ba825698ab368c62a83931b3d42be0c990aea1fb31ec0488dc2a1f72bd431d50f9859e0c1a5acc35916b143de27987fe92f725ec4f346e18dc207e27dec4e31f792d661ab8b58a1eb0d5402b50f385de170433b50f189ee19ea211c423010d42ae347832c8a8742ac2aa451f8c6618242a1851ea1d70d74236470380821c0a795c5a921d512b621b87770eea1cf473d8f2b095943ae30681930d7e1d3c768825d04ae02e42f790eb08d930ce267860d186543be3408676a1db1a0439447e78c3e1f9a820c193208227ca69bc0bd0d7e3a9c3998d36a1d70d3c2ac46e18dc21d72874c18f1091439e1ab87a08e7f0d5c39f47679dc63eec12c456b835215aa210c421010d1cfe39f87669cf3053c73c4f7d9efa0f8a822c0bd2089439604184328f4f08943d34c3f8c1630fa6bfc4c91afe12aa871c44b0c113b7e76f87a08e7f1cfc39987a0a1c317c485b4db1817a36c424f4771883a1dc286fc34f0f41199639687990cc9437605e849ea1b7138c33c50d9829e0c32790c61f1e41435e1a98f219e421e8286acecb0c751d9e21b8766a1a7038435d50d1801200741b84fa58bc63e9273fc6151cfd393e72786ed04ae17ac2f2863c95c7187c30e8ae2a19f08fc30f8264a19b08bc18350cb899e118a864d0c1056d2bd630d861f0c3a2bd2863c4d109922a2a862c2b90576019486050c380c6019415d50c1849e094400f4ea78c223a9a727c7811c9d42fe34282dd0cf142f630a819ca177186c7f650b98c6e1f0a85bc18d04ad42d60bb8198a167092417682b6a16306347ea4ed98c3e3b627ffc67f1ffd33be67785df0bd63fb2857cf33215b3a143bb85ef204942ae2f2900ca153191430d85a7211d334e6698640a14f0bec7da4fa78b523e9a852c1930322259a67fced119fd428e27288009f4f064c7d350a1832606444b6509f929213244a0509d951a1334551509b8c1630ca84cc8cb09922322677c60b19dd425e30b84df1e11425620e85109687425459a84cd1685425626484d11665424e2648896a12324142648906a11f182c31e508d8c0a0ada845c61b1c7542261248c18a10f18ec30d861d12a92de630d861d16f142160a78842939b06344e650838d6a0972840c24905d20ada83fcec911c541f649584d1129122162458884a0f70b3c73b849d0eea143473d8768a0f325142688926a0ef1344480507592961344496507391961344462507189ae110c837c041007a11b2795ceef023e3caa7d3c6111f4d41b61678e88a0d708bc7445069810604b2833c6110e5941960c99046a0bb41744975063845a1a7e34f863aa0c316bc11685dca0bf3b2c799505d899224c23c7c2cf0f1d416e2d4872c9007200c3ad495f832606444af4b718996134c5b850598996134c545505786ae116a82ac74f0e21414e0208374a0a3132c4a147e7847e1f9a827c3591f3d413626584cf1275412e05e8c42a093195c292478b825a1e2c15d5047831a270a822cdb108c541060c8896ea07b002475e50398c560a2c13f5037899e2382813c5370c3a3a1280bc23f0c4a1a72527c61d149d3bae1648eea92f7063c4bd4771829e1dc273fc6371cfd3e963078fa4a02b02f441a4ec99d9239da803c4cf119540160638bc28d6f10bc29940f58e721adc07a50038c263c227ffc6270ce93fee1168ff9883616bc2ee4feb807201c27f0c1931fab08fc12b434b803a002c1a54fd38d7e1d3c0154fbd829632027d3cfa70ca13ec6160824905ae0ae2292c23b1e450d2e1a5833d0a493eae2b1858f06e13dae7b3892109a224c27b3c4d3099e24927aec03900dd3d3e3ad875d0dda1cdc7a7825a99e708b41074c4399e6310a7a7c5f108c13cee3078c329e47101c20985dc9def114409484be9db706447da4c419882118276cc6110c791e2e096878a8f97) (ReplayFast.packedGroup 6 0x36e0c889ce81ab1254746409d813a17645da409d800e006c30a8617198a490491e8239046a2ebc0038ec1247e036c00c85f50bf602742c481b31d6102760038ec1247e036c5d1825f01d2027430a86130b2615949218bb1066a0dfc38e8eaf01a9490e06d800d002617d42fd8577050e0e244d75241a47a08e40038ec1247e036c00d86150bea17ec3098617071a0dd42c98baf071e2ec42bb8eb0a47f184c1498baaa47b02645d24ec19d8248e291dc29b1eed48e6309829b175548de75c813f056d14a6294843290b7210449a80bd119d216642c885aa46b339c4695231a46220a2562c2cd059e2b12919c4cf112948c644c814f111d48be2848075010d48b6059812a93170b3c4c54b1795ce2c5c1658b40935725d44af89aa942f169c50b4f95806a3a327c9c3ed09624712785c009003a0dd2737c4411cdd38c6033806500c60aec15f865d0c0e130a3e2c7c909a6133c3e288250fa101e61208db080eb01e403a806700c63e4a646c2c11c6131e603380651e1530966ed80ef1b25308e032806304923ae260fcc2318f2307c0f38c2498f307a40f68c7898ef01940318f949847308c63b81f11919422e0c8908a9cab195c2db8e55232d48ae00e801b04a5043626f8367021a3d6a914c8f5099e23c2913c01b089e38348de84bca44b0b0c0ff821d057a04fc0435223926e133c4a452218c9e47a290fc4cf1265487647984cb11e1486e47984c911e9486600f81292189485e26888f4a42b14ec00d81db04a239cc07f8eb9082604a41e7521380ca019c07f4c6786da319a908c1db0586483e0378214a30f13f43c44dff859a461c884401789c63ca200ac5fb0cb60054032800500c238c46ff8016a04b1d5481285ef0aad48362d38542980302545f3c09318012f7e5f385d917bd42964a8819111412aae4bf8aab031e27aa3c8c0410f220dd24e6d0a5139a28ca905c191113148260c8889ea40f17bc12b5065a0ca185430b920712c9419630a861720c9481e0c88a28a40b18541c14f9f8b523e7a38dc1db1b511c6638d8718a4070fd470352018a6e1f7a8ffc5051cc147f603280670b4547ee49b80bd11a147e631a8286a3ef15042cf51f58322338a2b5c6250ad53ce679c912ca3e715042e1859ea3e30b2c73a830719e7072c67946d384821b4a8f7c0b90fc947b670691eb8a5e12f27cfc1930a853c467cf8f1084e718242bf817f04e51b5600486d484e7089c13981b0a3d306442a15125a24a007a8f3c62f0a0e19e28f2c2d10c3e46143518f32a3c7105c2088df2a29f05048a751e188920d228c2c1a9230931d60498097013631d2857c61b0b5242ba8efc4432361477630b84d70cbd40c62729030a3b7184446851d989aa04b28ebc65d0425475650589df032225728e9c2d1048e0a82085c1db05760adc30280b30216168a8abc54122ad02ae05380ab097d0c962178324a3a316d46f9517f8c4a06a48bf496d93aa26140c9896ca39f06340c78ab4a39b4734526818d13fd47360c8818f13b942d601990b4a39738540615103a206030a0eec5c703ba167a8e4cfdb03c5471e09f82b31b654716208874486830d041b951c39fb61a4a8e0c12b2377001c8dd51bf848e0a8a8dec141025546ee00d8372a373251c420814f1215088648f891709ca24520bdc17b044206c2058d19f036e02c404080e6a36f00c406451b5921e252c0a78844a36708247ee85628d371a6c8d551b1878e38328d7c4d509de12fa8d6c229036d42b626b872a8a8742b42f08542a15b42b431d47e78c221f9a503ce99140d068602081a09fcb18347f285e10bbe3aa28d5c0d304d11d5e3ab8edca35318bc33a84fd234f10441e751a59e4616e42ce51a38b5e3172855c2c5047242aa8d0c04122793b4e3118ed30ed13c4e09a80631e25467e0bf81b4a33b019411080868307078c0c1859ca337101c1f5806f00160f3a8ccc53b0b3d461e8c3870ea32f16dc2cf456989ae15a286dd0db0a25465616490daa32715047395191899e310a8c7c2cb0e854636268872ca317026c1865189877216728c3c6fb0e87090415147078e0e1d0a8c2c24704c9460e08f876e9e6b3cd47784dd3899e374a8c0c64904821a72652cc830ace32928bfc24705960992720c2c31c8145f673981db211943ce0758c90a0bb1a04879504da09a417218ec2c30639416626a9058963f191458f4c4d8c223132774c0331dd1416e306905a9f6714447d98edc9fc718347f1517b899a1afa74dc4f90a6516fe2df8e9aa2f313dc730517785ce0b94043517589ca1da28b9c03500b945c60308067080545be0318067098545b60718282a24b01f489250c78c0e3dda84ed0c7213945ae1668a5686e310dc2304011800600441b84859859a21625a7c40708652bde57b8b4ea2d338740de8ca0a27314fc89c5167a1ca14228b2c53b0ac5438e31b90e2a2c72a643d08aa29a9b0b346a68e98a2c316ec10c85dca0b313ac7565009a0b22a5c2668a889af735ec63590091875457e120914ca2bb124414d515b86ce101258fc6470c922c7a8acc361088a11b28abc5b50b3d45562f28edca2a7451c5604e4983961e4a663c633198d38c60318065057937de1668e48819f38c40678df6826704cc0f1513d80ce44f28a8c50907fa453e0a382b893eb0b3c16689f4a29b0b34151514b899e145a8a4c27f21a6))))) (q (q (q (ReplayFast.packedGroup 6 0xb347b78794a48f1c548844ed39da61e643cf86e50df61c549238f1a9edf138c2868ead023e37fa21fc623059e08fc30886450e5a194421f8ea70de21c3c38084e51ede491e88480a3229934de26786111a6d3d660cd8f59033d49166c885a2875b0eb41b7524389a242522e9c5d30cbd42ce05e89029d733a6412e80bd11e135d61208d749083110c1e391ed08d91cfe30986870b22161c41488351082064429b92430b4e16a441b882b0e7e095c37487590aae0d5c24488388e7f08f411f8241105e20c40ed8e9d05863ae426e84d909be42cc08f883d107620e442284e50e7d490e41481910b0e210434386130c223ed43ae87590e2a1b3c3768e9904ae3f5441885eb105e1d842638e9d105608bc89690cd034a0b2432190b89d0f185463491469b4314ec6b991651eae1f026c7d17701aa16fa6c1c573235935f630e8e86997704ac0988141097932e665d83d5197126c666d8da08d331a644d889ba83e300fc6be837480d301a41d38d8303e2363a0f4c06903d2033a4d9ca7b06b229f24d8c9b10d320d4c4d946998d3226c2920c6911a4d48fe2db87ae8213042433c4b2f85960b44597523d880e0f3a91cc6bf0bce154a91bc2c523b947ae8f58f90a36f1a3432f51198b6e43be31790ee9bfb168c10a84131bf93df6268841d1efa4462891c01d03c608941dd5117832240f412e5039878e32227e8c1111a093eee019805c8dc31b842aa4faf8c92423a742c1db05860852741c19104823a1a5c9c68d1d052e463468fae971b18447444b8b8b6a464a02cc5bb00b12e261b4849a95d3179c74249cb8caa101240ecb61139618745c580f316c2271c5b0861d17162e3440e8b88945f072c150481d8c3e2d8457489cb05ea0bcc40e87cf0c3216a451791ff1d422bca5c6cb6115462d8430e8b8b23d22e262c08b8896c3272c7dd80fa9397187430d85e50bc22e345c9903917222aa44e5819104ae1ba43ac85571fa216245b0503d85f6155a81cc61b0c3a16045c94fbb9f76186c30e85b517253f461ab848516fd3f0e2ef909a9f7718742de893e866f006c19b4f85817a232a7c1c0bd11913dfe1d1857706f13d966cd8d6301da32a2195c2c106553d1688d859e9d8308e419442098c2618ac345903905020ca4104911686833cb41a0859c9d7b3c7c72446e78dce42c2091cf45024536b60ed85a29b0b007c2a481e11ae70f1c2d14d6f8c0a17f413f4d6d84563f42431c0e9018e35ea430c0a70259216642c8861059e0b444314cd9807644f266ac3c11be53346124812a999f3d947ee4ccd82fe06ca337c10701ce11cc23f9122873b0cec1ce457d8cde18222bdc57b0afa1822602c6750bfa16725e6c00b00b92f2e1c7837c978b03a47e74b9d801236b25c2c0071f852d3681e8e8c964b046c793439d873a139a57fd0cd1f7642da579c681010e16fc7bf8e60944f16a45134ad1956e2e146218b9c944f169c5134a0f95e62d341658b249407280c56882d115fd280e16782cd158d27d623d84710c1121ae43589f714060b4450a486b93ea28041658a0e90c32164435887090b321644304af7932e2bda5dcce7715e52bf656782d115f9220624a829a8fe30b0c91b43a7874e07b40f38cd8874f33540f48d8486ff48d4440416380fa3dda06cc82b115e02f445140d58d02479a04ecccd1ad900be0178d7307b23342017c3dd07a6333a006c23901b200340179239174a046406c8bab005f08e46b7800d10362f52006c2390c26003412f8293179a08e4006825f01b20e9a006c0d90bb22eec00686170fe200bc5dc82391ade0dfc32d809d02f63af45e58be1178a08540b1809f1f0a00a43fc86ab074a0eb434a8c07066a301204ec02f047235bc1bf85d90092052c06c85f50bf608d414080d5001206cc2bb83b71d82051c8f1809c9d83196432986130c2e17e4299910e81ab03547604bb980663e0a1bfc0d904720dfc5dc4f838c2a3e0a758c10717552ee691c80e1247d0dfe0a586590ca6041423c8d6f1e4a3b0c35c837f181a14cc5dc8c09080a0f7428789249adf184c6b7402f805e0364758808b173d3ac611c8613005e2f346b7c11b0535344e005838a979b022c5dc47f1822246da1d3c7f1247d00be2e785d901b22eec5e6802f074d2f3630a85f70bea184c2bf8593076e2eee04c8bb48fe30edc3fc40d981b202542ec808917750dfe309837e8da3455c2c9437f853630120d8c6131add068e36881cc81bb00fc06540d983fe17dc052c5cf0b3d027630a865b1d423db403087f0801b184c11c80d9001a044c14d400d813a001c0068013014a3a8404a808918122ee4212806e814b036430b80a501d2031a052c083013a003400982350032036405286150f522f840538bcd01ba26bc0488bd481bb2f2c2fa85fb0502300c0d88bef037a05940d140d981ba184c11c80d9053618543d48be106fe185430b8cc59aee20b43b9c1911051037604e82390c26036414d837f01da03c45e58d1317a903662ec8235003203742fd85f901b202dc09f85f50472184c04e804d026a047414982870366050432c86530c2e14cc2bb910f046a006406e85fb0bf2036405b813f0bea08e4309809d009a04d408e8293050e16240d940dd813a08d406e809501222f6c08c8c0881bb003400985f50bf21dcc7ba80dd09050dfe309829b178902760038dad0139) (ReplayFast.packedGroup 6 0x53c48b43db8c9e31ac6ef8ddd07b60e4428b891690d305848da8c6b1bbe37741c8891e840f1af40dc8229233100461eb858d040e0f5c161865b002221a48b281870abe290a4d3c595097921a616188fb0022081c162890d07ae160432b8b2122ca061c100919904ab16bc4ab89530c423532008ca03040e0f5c1e8844905860b1432e865b0cae0d3c76290d1002232ec8d0913d0b0200d429d8b2104aa24dc47d8869121a0b0c47d8e9912ae0b3455c486987ae081c32d865d058a0b0c501853b04aa24dc48684a512ae227c4a982cd0c422ae478d80bd1086269c3cc879f0df61c544344ab992a6188444f864f0dc61bac73d8737134e118c05e8842934f0b1432e86671dba16bc271859f19ea07f47ef82931ff9095652182550c821ddc3bf87810dca1bec3a6871511e2129478d89a7150a24e24d3c9a716522cfc5a090b323ca21bc5668cf509c613ac9218b3c84ab095455c88ff111e242c48791e51de2308446b877f017a1d344198cf509c613ac92189069573193c2528c430c821ddc3ba877f0f021bec377874d0e2a2a14673891f12aa2ae44508cf522fe23a255cc4e309d62ad6921894a950b0b34434c8691e91095632788eb1886190405e82550eea1dfc47e883111da223447c86ef0e9a35fc46a8cf509c613ac92188f494873b2469a823d0482345c46a4a038b1e0f5a103c3d70c9e0b0c162820714ee26142c786570cb6197429d87f3157a29941668a850b022ae43108a0309c613ac557841d1f65280e55c8a65059a112475684bd023e371c1bc8f7914a246fc7fb8ec6840f0f5c2c78207118d212616687948fe7112427e872b0c5e19e46de8767827e48b2103c3d705860b1432e8657040e19043bb877d0eea1dfc37d87310e4239ec3a687668f07283c67047678b022c843b38ead19ea047c6e3829309221e0c3f98a5f15621dbc52547f386a610741cc8b012196013480d478394ae2a1c3b78a428ecf193c27184eb07fa425446143fd94be29c48158ab0840f031c16183d107ae14ec22482c50cba195c3f982070ac63b148688cbb227a00d41fe84a320b2371c0958db5010216042ec829b036635ec7fe884887fb128c1f0d05909d636d4299420787ae1974162865b0cae15843c1820704020a6c8cc83fd07b60f842e68d1087fb342c0468e3887af169c3278657160e0f5c246848f092235dc1fe8a9b16562ad454183530c3631ca1fec5a7160e0f5c2488d770c9e123c1618657129e310c58a8b2118422b421ebcb070b4e129416182c50cae0f5c47b8b2107fa1d9c484894f0b4e24cc12085a70176254479982cd19c61ddc3c086fb0e2a048e0918f488ecf169c46643fd8b4e193c56888cd0b4e0b0c47b8c21129d0f5e2d38b070ece125c0638d7707a2124c1b786290cba0b0c50786430b0e357467083d709fa0ff46b04767858a125c0638d770cba0b0c507865b0e56161c321876705f2280c6ad4767818e35dc3148449050208f448491ff0ece23da8ffc161236a34aa3b3cd77119a25141668767107d283e23c8dc71d59280e5018a0e960f0b0c162865d0cae2c1a797c11f1e5d2c1e2d38487160e25448cec4fd230e42b43178dc70b863382595cab7164316dc8c34b078912122c24384850b4e253c4a28b0709c63ab408f8b2114c229cc8a888569643169c79987770df62c848af88f69643169c4844b078b4e193c3ca8f330efe1d345839095059a2caa583c5a70c9e2c1c84a8b209f9b1814025913d0302139c2cf45058a0a3f32533cfed14cd32ee65d84c29d83169c7605151829e3cfa82bc4cf20ad39be30b8e6e87870f0c913410b8586042a67ec13b19f943ae347923696c3142c5b04e3d8d0238f22a2c4df21d507762a281dc9f1708e47c5404980924672772c4d71dc93f461d98fd09dd318bc8ff4045808a3ba2413c60f104d44de20891509c9f18447274c338c8e30ca3d3c2e50f4d327e26c8c9e8fc30b1489b42db8c6e0b6a1a2c33b068a11b2359c6b3192110562ce85a3082a1f828ebc2c1218905d60cd819f02ea475a18cc03b067a0fbc1b9431186220c6432f501da03a397a788c227036d337e26883591e211d3e30586bf211e1d3c2f08cde9e7f442479f8f32a4bf3e94847525d8eee1bec8df4e818c4a461215ac2b51d0243027acc3a309cd39862de87ae8a0314047304d2984723d6489b41c78352071a2f3d08f0c76179c69450bf9fbe0ada827c7ad20aa3d2a0ebc1d705793b06269904e9d3f190c40c4b918c2e2e4235bc68d09ba1ada215d071085536ce162868f1d8134ce1b7837500763a7a22cc459004530966128ca0980b09240598db48a07140c60284c1097a04fc2ff867c8b4b021c28085c90b4a301632a8c048b4b130425e8db30bfe180c85f8d570cfa3efc2d24cd788d607c21d3c52d086500fe01f8d3280d301a41d38cd6a4b748ac3b1418583c2061292cc46b018d0a061408283044e333292bc22703713b867708264a4ab187c847500b834a402a929c1910ec149461648a2ea49b1924123876ca3bf13f47e0c4491e51367e39886111b3e1db2434c255229a0284091450d8f2a14346f741238f2645340918fc08ec318443b086510eb21bb4926486790d2477c433524f8b52064c3aa86e5249b481c2aa47fd8a6a17843fe859ea49735cc30191b0a48f0b3461f8f330f2a1e042869246a493)) (q (ReplayFast.packedGroup 6 0x15ec22483c70a76445465d457b9256240447784e30af614e45bc863b0eea39ec815892c8af7138c2528d17047a1cac320857b0eee1e0437286fb0e2a0964542892c8e5729ac52c8a9510922a4a2bdce33125515e62bd801708920b0c32e8ead1b8e12f47bc85791efe09f237ecc4922bd15ee2bc8017058619747568dc70c6e15ec249858719c115ee16288810892197425e83c705863ab46e38f790c6e0b1432b8ce10b6a455c2bd81fd245a177414d849121c915ee32d857b050d15e600b8449058619747568dc71ef212f432d813f07b748b41d1877a8633112432e865b0cae13f48c389a70fe5005e16182c50cba195c00b84fd07b61caa00bc00300220b0c1628017063215e4379c2cb1ec115e616282c300060be432e8a0f094a20040a585790a1613ac2478491052a031c1ce8d931ca61acc6ad4579800615e44988003063220042bc8939058a0b0c0088017029e20e446e849707be24da2bcc8010af20b1416180110006005c32784a50de646d424b824112ae23a46218ff11cee028c92e46f3900215e418c82c50586004400180170cba054412084a511c2011c2718ead023e463c37e8ed10de6096489780eb0d65200616282c30022000c00b85790632193c22484a50cba0c2438787130df61d343a1811f20b212fc27185131296011c4704579917a0b1416180110006005c2bc83df11a515e62bc849711a115e62bc848f11a115e616281610006031c18c82c50586004400b82f90cba283c165882d05220e721efc62305a219743ca863b09c61ddc75686fb23050c6616282c30022000c00b84490cba0c6416288d707be123c2bc43df8cba000c1ef82c50586004400b82f9141e058448782c505a2031c148839d10650f7e24b83df0af30b1448643df858a0b0c0088003002e1974224831991ae187c31d87770eea243c37d8e7b05a21dbc7978768802f1974507801711d502de3218d2a802f193c05b88bf08920c6424b88fd11de235447d82cf002e1e5218cc0c701563d8c18c43c3829e23d218cc16105f234ac6ad91b510b2053c56240b785f2123c2488295016e28fc5618ac904c702ac62140b7917e031c11f80ab1a36356c13182cf14ce2c9a055c8f1017a20c2023c2cb048e3b4c40040038912000c08a865d0586121c224865b0cae0f7c02384fd215a1fcc6e385791ef1011e16283df05862014023865b0cba000c1e183190c6e11248b780ab10d22e24507801f00fa058c14180b7035e3602434c65d0586000c22483c723d5219e2bd82828157121c0558592900b122c162829a87bf0b1414982c3058a195c1ef80030cba0f1c17c8487089247b42618db90936122c6e38161100a35ec42c8ddb01223282402cf690752311a1efc4fd215a0f6e3178679027e04221cecd5b1bb603ac6c943198c6e1124125817f141e0a0a152d1bb08d9000e05584490586197424382a5017211b440280ab0912121c81680ab0cba0b0c2438449054a02e4236833d06e6000c60d8319141e0f6c10883df090633841ce91f687bf11248b784fb09fe3a821edc65d08920a9405c846d0156195c1618487067a0dcc0018485233a07f41ed84fb09fe21a21edc487089202e4236833d06e6001c50784851d5a120c095839d21ca1772152c6570cba0b0c0088487233a283c24484490cb624ac32083db0eee18dc37286fb07be11d47728ead19c21dec08f85410ae208f42cf825903960a9452c43df8cae197416180110156121c8ce8485091224ac1ed848b141e11248b78f7909f613fc1ef846d066e40a44339071006e21b4750821090db13fc27d865d10d307549174867889219748b7865b228e15042c943df8cba0b0c055848708920f7c402d1bb19750f7e32b865d058a0b0c00880ab08d6283c243919d090a122449583db08923de4271848b02c2129419e84bb06e600d41ef886687b72314477824118423fb430f8ae08157122c162801101560d9c32b865d05861224243919d06c20db4224916f0cb60f6c271853b125a24ac3ca8901059a0b3c402915290cf21b443e8867109221ea1efc29b1af50f6e32e82c3141e121c62c865d1d5a3b941618a0f01560d841b684870892196c1ed84830c1202cc7e643db8cba0b142428161015611ac1618a0f090e0d9c1b68489002218dc14a805d1af620da1ebcdd1011a33a2055c4490cba11b424583d70bfa11dc05543d78cba121c1618489089211b4242848b141e45bc1ed853919c213ec27f83d687b7196c633910287af0b1432d86050a7e14e42af83d705360a021ebc2c5052a05848148d05036a3a847fe92311ba2024c63540118cae197416183d700221224243919d089245bc162865b07b6121423691590916283c1b6855d02c221a414a83df05f205842b0858122e648c46bd8859194238040e081bd1c6e1eac70e4869a28e0a6c02343df87a20be414a8ddb10b235ec6f283a919d20f7c6f143db8cae197416183d700221224243919d089245bc32d91eb090a122c507846b20520cdc1ed853b18ce451a1edc2c5052a0b0c17c81610b020de468283db10d246d44cb8ca11c9a3094725839110ed21a617c8c6b1bbe376c6ee899707222da21edcd05058a2bd431d87770efe1b943a68869058a058405c82c307b6290c55c88cb2106096255cc64f0cba107482f853b09c602ae63380ab0185290e41a8a0391fe) (ReplayFast.packedGroup 6 0x127a1cec4cb1886339c31784f30cf20b2402587810e2a0c6618480ab812e0c1a025cef1008f1ffc42d4017890a123c00182c5120a240c48688c11066132c825400385860b1400b831900061214023804b121e243447588c11066090485990ba80971244001404780061244161848520b2047c18c8047073a012c1ed80ab017a1bf449c439d808e000c24882c320b2047c18c804b073a0f6e46988bf029b053479f439d85860c640019059023e011c6e3865d090a1234275865b073a1f9447e439d9e6642ec37e87770be208f411f88f111da1cc422f88d506ae18dc68b8c4b11ed012e422882d0dfa20c2023c0170cba0b0c00184850922123482c8dc709d60b1418c844912ae011c31b8f7919c20a6c02540a3a3f6210a025c0c71b8e1d9c602805f1af6210a023c0c705f20a544cb88431ab6371c6c9839d01da36d45c28ca080070b1416180170006012c31b8047014619141fe83df07b6491c46a82cf0a1a3b621efc0a3058a0b0c0018017009618dc02388eb07be235a1fec0a3058a0b0c0018017009618dc02388f507be2382051c2c30632252c16282c30632243c16282c3094a000c00b83190096186431b804701461bcc47e40a391a6243c47e88e90c92090476c88230ef631b40518ff0808f0c644ab89490cba234448684a5008e23ec21f88e68247192447e404b802e0b0c18c80030246012c4ab8319129623f449c8649099e3cea025c1230cba012c7c88017058a0b0c18c800307fa122c243860b129623f44878845123e19243b883c712590ff618c89568247012c00b82c502460ff4486404791f6234402388e687fb0ff432e80170006112425f84e323b63e44245856d078e41f22b6c645129242143dc43fd8cba112425f82c50006005c2718c650c8a488c486894902a21ee2091c3fd0246012c16280030cba3e4461f83c720ed0ff609182c5120d048e32e8449009612fc27182c505860c64091856d0f360ff22b6c1230586000c297d247117d048e32e804b1f220b0c091852f09a249241e388ee8a5f1974224804b097e138c42482c311e9048e0018c3e80970b0c001811f0096138c29784bb024615b461f82c50586000c32e8575119623d4483902b1e8e457a2bac44909a215d4480801108da3e5c1a7890902da008c2d78df3121515d62678575117e231c8a8848b105915d62688449249248a4477846d1f2e0d3c47b816d004616bc6f988f88adb048c32d84490586012c27f922d0c1214d42978319000619742b690751296133c49c846d1f2e0d3c81989508adb0b0c18c88fd0246000c1bfc6492135048e16180170632255c161804b09c6047c00b82c50006048c24588fb121a23446ff90851291048e3228c6524461cb43c387991e3e23ec48682cd22aa4532025c2c3023e005c16283190006012c24384950246488c4ab88010632255c3228a650ec62a7a091c4490586371c241804b092a0e9424382c502c2047c00b83190006048c8da829b018e218c1bf8d2a824719147998c3f0eee48a400892470dfa183c54c404b8246112432e84bd0586371c2418343081e012c08f82c50632000c8b7865b19c215d42b684e70d6608f403e88670c821ddc37286fb10da096405c887d187e220471a89a78396167a440d229242e2e24477487d85860c6447e80b905860c6400184490cba45bc324909b20ea3a1c5c4895123d248cc4e8486d8df6234c1ed8a5f229a29c2433c2c505860c6408f80170006219c468880112ad219e00b82c52046488a400c6450c221e1c78f890d22be23ea3b3c65b10cd1ace1a1840f1b8e3dfc2ba876704f9048e224865d0586371c2418017058a0c64252865b024604d409286b319c215044fa82531fb6455a359c2f9090e12541cf83a5018e0a546bd88591ca2356c6c98e531bb6143c359443f9ede10fa3bdc77b0c3e18ec3bb86fb100223f48c7890e90031dbc83d88ea8ef7235447486fd11ad15ee16591be87b722fc92388c08247112432e84bd0586371c241865b07b5005e161848f06320b0c00b8003058a048c45f82c50586000c00b8123091223f447a88f10c8a34dc24b8830824719242448123118e183c38784970af5048e2448591094a125c308864902462484481893112261dc441c4123848218443248f6703ea1e1c3288ea71e3e1c5405d80bd19ce20cc16681228ec7183c387857b905a234c465857b1181183e30790070e5915ee1668ee28af300441669228802f164400b432f8c0a0a0200bc48f091218a4224865d22de0b0c32d8f2923620f1c27f922d0256400430480070a760cbc3e0820500b21682008c903099e241a001c0030b2215e427182c306320044162857b000615e427f82c3002e18dc22482c50cb646c44008dc7245a2204140472b8ec615d22bdc901125a1cac49540038ef615ec2bc84ff0586005c32d8003092e20042c940038cba0b0c3bd8579141e13fc27580170c6e000c22484a30586196c3218587050248b48d848699ed245cc402cf25080920062248541236248b468b477b8ef615e432e82c3141e13fc27d84eb002e0c6431b8011089224ac2c3865d0cb6195c321900105021814917840b22c11dee3bd857b0fe718e42c9477b8af2197416184e3002e0c640088449058a196c2a0911519760f1c480892d0e572124477457b8af21974161801706320044162865b0b1a))) (q (q (ReplayFast.packedGroup 6 0x129c2c2882c894f3464000800311921cc424f848b118d108e2e18df282d71ffc0798ee90a0e0bcc04340018002000c4648017000205ac31b800321320b1425388c11196028446981510e9505ae000816b1179091e03e801f0a923062014c5a70e9d00060b580b900060b0c162865d0052091c2d6844108da121c8ac836d0f7a000446b844100fa306473f8ef9084604bc04181410716441a2d6c2c50052240c16280030052241412385ad030e190437987768b5b444425342478052129c1628909111e06448884029805212541234517832240f474c4247848e18bc00180170052121c8268517126220e42c2c14f0e95153e3a4870f029e1cfc7714517848e00a4253824102d6000c22980bd092a20ec414854f10b6346412086e50df63a640c885168a9f187431d8d350eee061c0c887310dae20fa28bc5850b59091e2538017048e252c206cf3f1e661e0438a840c848f19042538003002e153c05084c904821ddc3bf87810dca1d3438a8e990a2e005c16291b5091624e412390a48a9f24ec060c697128500a62538241000616f401480c10a9e1a5e0a88f3e8a9f247c4a1843702d22544123c6fd0c8105a635090568183000c2538241018234d40c38169034724f40c8889682d3000c29d824722c9030601480bf0176000c00b854f0916413425382410c9205ac21b86411a6a426c3bb81870df61cc43d0834f0aa203041a8835302d2068c2d685390ac516b647186570b861ca492891f682d319043bb860b03ca18743b681690d2e16b20d1d165129903068b28918805316f42a7848b094e000c49780a1005224e2050c4e5109100a632087770df6129c1208d350052153c245816b11ba202c07481e50ea20b243a182a10142059c06081a30d4d1d463e4865723ce16fc394474b8c821dfc3a686571bde1cfe8ca85128e231d3486d45bd8a9e122c00b8931002e153c2458003209a129c12086491276190484d87770e621e8469a834f030e15448b289448a9f129c001854f0b7a454438884c90c82053c3bf87810e9a1c5428bd18b0a2d1c464a186b38c7e37d22dec7bf094e09040b580b90006197432d883b105e1acc41f85bd10721c4442d85390c821ddc69a8731030e1e841a785628e233bc437ecd350eee061c379c7310daf437c8b245bd8c6e1e8c22085bd08d91ace3b98d348c7f0b2488c454f802e316c3e7816b0172197432d88e112621f4431b844108da153c4a285bd86da456403e853b0c11153e00b84a70482482c69a44a7802e0b0c47a82c30006005c90d82c511d6129c245816b0cae20c40a788f311aa18dc2a785131e6a1d2c3a888f90ef21c547998ee311fa0b242de87288a9f138c27288fd0cf20b246f744a78586153c00188f3086e005c47a921b0c7e23b4253834f0d42116a253c2c3094e23bc2c788f70b4e30ca253c2c30cba195c21684050416129c2ee463f8586153c00188f3086e005c47a921b0c821ddc398845b20ae0d3c47b82c30a76129c8b282010b3d153e16188f0894f16bc2db913511f905ae253816b00060b0c00b921b11e622fc7908647086e3b2476c834f0aa21f9c0c388f70a6a158a253c2c5058605ac4758003002e486c12f865711ea23c424588311cee053c3bf8c6d093a1d3416488fd0a2618bc8f384e3021107361b2916482d7005c00182c502d64244324861f039a241446084371d923b643f3863b030e153c29a877712121cc47d68562839b0b140b589030cba0b1405c825f0c3e005c0b5863b0eee182c32b82c30006073492685350eea39ec220846d048e241c482804722ea243a123c5b71caa3a2c2ce41cd8172097c12381cd05920b44253848b223246d2253c2c922322c5a123c61f0c761dfc3a69091048e2cf459d85131f46243c14ac5b709c61e22123c61f0c761dfc3a687770df6097c31c848b090e058414a8247237e1dbc6d582c9026204bc6a5800723ce01746bd8870848f42444838905094e144a0e6c2471206122c7f880eb106505ae123861f03ca0b2c73b8c6d1fe21ddc3ba90f30df61bbc3558e7504ca3c640b581cc81570b2c73b8c6d0f021c54055460f88260f3a2bac6ed0f0239da2b6c58d107e1cfc41642fd85fa0874749450da46a24e2279c59111d9117e24280c6887f07542d044238c0a32da0a6c2630f29005e248801680ef01dc03e814c87bf01042b086d684c73dcc023c6f3008e243a0b1cec501b9053631b8f0702c5011e16888d6802f000c161848f091a121400b804707be098c30d863b029a1e0441887151e7e103604b8f4884c72504051893707b623ea0a6c14d243a098c47843df9192234446388bf1186186c79f88490c76052c27187770e621e841a986b711890e76398849e80970c2438787110dca1de47734047802e1214246848f00060b0c32e86570f7e011c46488d311a2231c45f88c30c5e13cc33a86790456012c31f861d0ffe233a025c82d118e012c16487b70eee1e0439887150f420c241a9814b01d62314299842305ea3fcc45e4047891e12343df8017090a000c161865d0cae0e7449c88f1126e20e43e4862f09e619d433c824104560b241ef80470c761e0438a8309029603ac2998ff1081a23741fec2f5010d011e30e804687bf208c30e87ff12690e76285839d128220ec479881d1f06208a1cec4cb073a098c47d439d87b60e7405143db9b5e) (ReplayFast.packedGroup 6 0x1e5e0b783c70a76168c0f091b105660c94156836b06be48621b9c36906e51b0630282490d82167a192c16f2362049c79483c709b20c94766879700b2077c2d042b382de46c479483c7056607442d04aab83b642346d648819102191448f4a9f86da37e4236407180e21bdc01c9164950b34cc766473f82de484c29d89930e7e3682538c4d9078e35cc8e384c091032204533c68116411cfe6b9836b03c20aa439f4a4396ba2d645b149f589aa13bc30185fd097a16544cb49d189aa13bc2db8f8d232e265c15385f5039d0dce0b78373236204a46c249cd82de36424d8c5c32325265e2778fc49327136432f48818c8e2452411c547234d1f6e159812e8f6b32e4614416f82de1ed21adc3911c550cd619a835a8f7f02f441147b58f6a1efa3e7c4e3083643523dac4870f691f1e6358cab0a1e32a23dac48d092a1f3c3ed8d2d0f8e133c62187b490fb0a5c193487181de03ac5d0486d9a8e30e40de8d3a90cf0e446f5483389aa46da405c4d71f35200625283ce89d713ac67047eb8c2a14823f3c0bd18811f76323917a8fa3169c66f47c98b4e14dc7e947bd859e3eda3dcce051be2159c70547b7a05e180c79447a383c20af23cec61d0c3e264a3cdc5b50b251e5e212922e8a7b14f477a83610ac51dee17a80d48ee7363c8bb90ee8d470b2c8c286a31de11dc690f89448edb273455547678002083a3b1c06318bd1d463a88d110136340a3a8c08d011e38fa0f3c1e719e11d3e00082168e8700cc3a18e8c897312e42088348888f111c236474ba1c644923a1c03302e6163c0cf473f8c121146228844f003d1ce666d89b119ba0f746d347338e4603742b1472f87f2381a389cdad082639ca37ec039033d1bd626888988daf19143248b268227044c92c46a78a9207642cf46978586076c10942b180ca1faa131c13f056248b2023c263008e23f2198c65d1f1235b4198466b8a6e06442ab46258c2e1e5a2f9d0410adb261c0c7819113e5153e26989128a2f24dc269892a87fb076c8cc4295880203141fd425584aa2dd42d58a3a84ab16a42d38a2482d7173c8cc40b788261d1200bc3c71be5000e1268f8080030b0c32b8003002e000437e80b7213e25240b58937128223ec2458843029e0954389874d1f46144c14a895684ab053c7719109059244644ab416b816e0b0c00088fb0c92005c001909f0d2e05ac12a894f24a6227a12ac16b016e0b0c00088fb0c92005c001909f0d2e09540c381f484ab1a5c30880b70002005c16188fb0c92000c84f816b0d7e1ccc2b6416b816e000434b82c311f61bf40b58517129e0ff40c382010a7646648cb825487fb02dc0008517129e0ff439b854e8adb000405b854f80061b5c4a0451787fa1d0439b8003016e00044a0843702d6254c16188fb002e252434b85370b4e415c495891d0a9e227c1a7851687fb000c05b8001128210dc34b82c311f60904324816b12a618441fe894f0a6e17cc312856d11cd0ff637a87130f3a1bac34b80b70586000447d82410dfa05ac4a9889f22fe095c473818722ca02dc0008017129218dc37e8003128210dc3ed87dd058623ec84f8657069e116c39887490cd6255c77483fd23ce16fc33b456d8fb61f7429b85f30c42255c774911907fb0bcc1fe454f800602dc0008941002e252432e8657085a1014709820b0772177466585b712ad13ce31083db89ca3b7207acee1061101e641a807911d902de24b80b707b6000c00b86570586122482686290dfa1a5c39780f511e220e427986e51e363ae40c8858d1aed13ce0a7870f0a9e1a9a07ac2c30d2e1bf424483db016e1cbc279856d029e015486e80bd01e91cbe446882900f22252279c72f0e7236c412084f28e731644489472f8b2220d205bc6fd07b6000c00b84890d2e0b1424b80b68e23163449e40b7925e0584063883b029e02f405b43db8006005c16186971276122447a893107b6125c62d46fd80060b1448282c500021bf4486848912051bf600082c5121a0b14161869711d6125c65f83da8de7191c3248a5c8d2f1a5c00b800305860b142c888c1091222fc46588c91186231c21b858d119a415c39787390e6239ec38a87490cd6234c24b91191cf220b2350c58d119902d6098812f1a9602d400d80830716120a34bc00111a114160a0812e82d7000c0b580010b0e25020b5c001002e1a5c2c4816a894f081410685631f52168a0b5c5870586000416284a70a0a1a843df88fb0fba210c48e848b126e10dc379870f0e921e64335816b12ad19ae264865709ca0b347a4866b1ff61442379c73120ae16044a746a1829e1a8418482c901e6161c47d910912ad1a9e478910912711a8626487130e9a3e8c28984e30ffe161c4ab46978b0e2522282c0010a0a161c46845058002161c47382c50586000425388fb0596227c2c0894f03223a643718ebd22ad129e2c3890c873b18bc19d85050715012e1ce87768003129c00087e5009516f646d85a711c50f0e2c489168097005c16188f500060b0c00b921b094e000402582c3188623c2025c2c3058a23ac00182c3002e129c000865711e6486c02583c3091620c2025c04b059216f47f682590c32186c375871111f916f62f2823f0c7623543bf86370e9a144c7d184e30cf223f22d6c98b1611161630e8aa6894f000c464801711960b0c45f82c51182426405088d30c5e)) (q (ReplayFast.packedGroup 6 0x1772594c22d0b9e2ca41834ea1836e46b411390ee94eb06a453a4e9592be26ac0c789e09d2716ac26983531bdd3a3680a88c289e313542784e878c2246024e8c9f513a11a8e30e86a295d3177c5744ccf8472333a393c6010e4d1f6e09f87da955710bc74a454585862aaa27cc68309f1111622285449bfb37f42cf42098516082273cc60d24711d5e30591da856b19143ab42ab85560ad2370c5a90dc138c6267908e988301846204ae98c962ba20f4c22d03d1210626c8840987b38c461e4e718c22405a0fac64903e930a68618c289cb304d459d4e55921220fc0a7894498a331444654e538d1a3a72393c6070e4e46ba725c35706aa2c2a71fc657041d38e605c880a926b24d426789469a6f34dc49a4e35918e134c4624669827e19a23c4c5070f1135860938b7d0982181c8a74b7d824e130a5b8c2c51ac23e2a5b6cb7116da13345be40d585e20352527c61f149d38ce49c84d3125938ae48184d31201387681b88dc8deb1bd44494e199266134c49344f182aa13c257cc2c115f1384e46d84d111c1374646e84d311b536466c888949383374491989c09c170d3c6f7472789de098c3934dff89160a5a6f8c44109ae12f42618cdd09fe48b26f7c5e924bd37ae4ca8ec9130d17a62f4845a9ba3133c44c4dcd9312199a6e3c4cf129536e61618db19ac2083a24ece770f021c5424e809721f136be30f823f017a3fb26d5d19901fe17241e74da7a00e231a670c4fd09ae3382179c2f30b8243b26c9c4fd1b9936462698892937f26fc4b744f189e214ca6c7c6150a764452598c1470a11284659885ab142136167ef8f449b0306cc88d87ba81bf0a2417080df04f935fe45585ab122135b62d589e29acf22dc2d589289ac33d741094d5b86da351e03e8c189a77109404344f98c620bd427c86789a6f134c4944d338b4e4632694c2491a5134b626a865e9a5342fc8694d1b9fbe3f641074d19870634f2688d0c71999060e0c185a09a1f202c8e0856899eb180c25e4cf1889213fc8834ce7858a34a266fc2f505e6109a66ec61708861822213c427010d336e17482eb010d1bf610786fd042532de21480869967186c26484e521a910ae221842a86570b5c1954b57899624f2215c61708552d461708086965f0b0c8be4b179ad2418487c451f8896147a2f1c5e312251ffe66d89148a9f1ffc2a78b5095f30b646144af3923a2b664c5891911da230c8fa8890959b45d4565cfa30592052c8554a1b886e2b324c5c079123d21ce1e6859c8ed30b4473d8f1f0ed2138c8df811f0ad1208e0e587fc8b5b17142e38086897312e456584b9165e2be225cc5ad0596262c56c43119c7a0b94173861709be0c4457942e38d0216dc25c8e3c80f301e424482e29007088c41142e3923a1acc48c82e30b52169c4558ab912210b8e35982e3123201e440188c31f3e22aa401d0eb12290b8e40186b305c632ca401c803196e246444088d91156245c46184c91f4d200e35980790c2e3adc263888124aa2362359c91d19ba339c40182c3162e01e4359848b10e5200e34080790c4a477450d85a51005286e340807923ba18945ab85ab1436169631785a499bb1a0403c891919ce337466f880299bb1a042d38cdd1221339e48c88c323d2224266fc2c70c49337600086248b4b1a042d246b3996e247447f86b3122d12e625c882299b713344884c2d922e1344488478389fa1e0a33ec62d0b8619f24bbc977102b20541ea83d31a15205672b83dd1a1d1ed63da881507a60f7461649779a22398c1ec8e5892c325dc0c9896099b30f1c2114cb98286120a65bc48500f132ce07985928d9f1a1436747739dd21dca367cb2b0b7e43c2223c18f0f5a08bc3ae86cf1ce105be0b78446856305bc158476382de1d8a228c16f08a11d2e0b7874a866305bc198424782de091a639c16f23ad01de0b78076882b05bc20a42b582de0ad262fc16f2489147e0b7851e80b305bc02c477382de1dca62cc16f1e29312e0b78cd8989305bc8d04c4382de35b2579c16f15e531060b79224987b05bc90c4c3982de3be2619c16f245d30a60b790c8983705bc8bb4c0582de3c4a2dfc16f0b7d2e860b7913c970b05bc8a342d982de0b6203ec16f00f910860b7842096f305bc8604b6382de43125aec16f18792d660b78f6c968305bc7e449af82de26ba59fc16f1d412cee0b78e1883a305bc0e84b2b82de3b3a043c16f010d007e0b7801e80f305bc03c862f20ba3ba40f58e3d05e2021a2d2c5b703b61692594c2c921dd169641186748a0705bc2db81eb078e40e4593850303aa1692593c5b7078e40e481781830bfa285e1118e3c900716a450b47838c5e1e0a3ffc4d3122101e653380788fa316dc277899713ea3e3c2ff8631232e3efc8d745e3899e245a015c4d306b21f442f085e3100600aa03cc9130ffe2454461849700f12c861648e3c957305bc14f82390b6e2b8428c8eb7084a0fa48bb8ab90b392c5e2d488aa962b154469a4b078002197a570c16f03d616dc34085f50bee003471e8675232e46940a38fc695a347442c947ff82de1ffc2c940fb8b6e03ea566d24d0a9a1e82561c16f0d0245e47ba8d668973088c0c184b92385208e6448823232d2af60b787ff8ffe03cc0a3915723c63f2255cc5fd1c791e5e7608d18897317fc1a484b919651cfe29d8615205e1e5c2ff85cb0e7d) (q (ReplayFast.packedGroup 6 0x3a3e7fe849122e530966c8863c88ef06148b2868d1fb6173c31c82930b1e0d0457a863b0eee1cc43728c55092211da1ebc3d70fcf16ac44344778c9e0d3c8b98ffd07ae16ac4ac88470fce25921ebc9b70f4226e21a0c5b70d02461c7ed41858c721854909853b22ca0d841b69011202612142218c550526163c0c2860116f20b1c17c91dd08d6172c2eb91992392060474783411f2a02bc08e8ffd1052011c6124185a42614ec8b2836106da404c24284d719ba0f5c0c2801f08ee3bda1ebd16506da1bdc62a86390526163c16391dd0916175c02e816107ad18f631e9015987e191c4a15013890a45941b683610916459437b8c550c720a4c2c7805d02c2404c1e7821f07ad404e0b091650dee315431c82931e5a173c1ebcffd24620f5a808d16506c216dc34091a91e5917a62f4872ca003138c2589000a00f172c2eb8f2d1f52085a800c16d0b5e3cb27fdcfa91e5926563c087150eee1bec4ca89a523e226b20c2cc5503093fde86883409fe714ec30a90d11cd205ac68b913a9fe30f9c2e68f2c9fb73cb47e985dd043e1d127eccfdf1ff93f4e2e68e8b1e593f3649685ab11753f263488d2c9337266c3d0899c93f7169c2d489fa9f8f169c2d48962961f2c3c2d58a0a9377186c3228f33211e1ddc4b4905b0b4e258a4c4c9890ed61e542d784e32332459429d91390b1e31147df8ec501020214224812b20b212fc219865522c105ae8a2816a92d325a42d589ba9f8b45a47004fbfa3323cb40f180850e893ede0ec8dfc900b1ae44024fad967e3eb2402c65d1d8620127d9c5470b6e11946444107820e120a7a9c3791ea616827d6c5b70d021774213c4270b253e9e1e080869f371fc409646f18e5a1bc48bf48038b6e1a0431791191e02200c33a4f818b6e14627bfc89b11322254015889287ef08d41118db104260fdc2ee4ead888627d475647c9831e39b2173c3590f910b9688c85b705ca0b9c7bac42718b9285e2db8c890b3a17f450b4c998d0216dc29d91991e5a31141e58c989ee735fc2d5841d116532668b0858f08653116406913903c52826323864914112b4e5698c4519313dbe2248dbc9edb0dac2b14a17942e3c02521cb75148504be041812e8d5b18343564f018d0216dc7808e3c869b0d3400f4f678c8e192457d4dab9b560cf407f42a58882121c152422988f204220dcc1b924ae08a27b1c5b70d0217748cd859c9ec3167c2d08547079d19e6097813f028219e27a3c5c90b393d1690880371d093c065d986748cf70f3c8e2867a972b14d47804a2780b2167a1a6c451069921ce5138b9490cb007c1e68c5e80cb219403289cd10e6007a232c681234e0f3c7c6808308c93cee0a788b29e6b14d47344f199e3239a2797cdc7127139d682889388af715ec7908e7484c7098c33e478389ae121c3c142e38d0216dc3178a6705c619d257ec8af099622c2562c34f10810b2e1658ac515f9288e2d385a914453c860e5811f24953c76486814f12912e565bb85ab14792dfe32286471729219e35f8def16fd207e30692009027204c3dac81f072a219a39cc2b7183e0bfa017c02f0f6a03b439c4c1f856e04fc15e428586f20a142ce406980d203b460f4f19803232ea78ac5ab124d39ae1bc8e6b1df7007477d4ea9815a11e42b44dd98bbe179a5a4cc6b1d523772591c0851bb12bbe2a391231b490b2e5918b4905962bba77dc5471cd12e0e78384b88ccb19143324b7f8c8a191c5bf434d879a0d325bacefb16ea2e0a789cf13126d2dd61a9835716e93bee1aa835716dd3b9e26788389d530e446ef4e6d8c1a3aa2735c38b1ea60de40428182990b32146354e69a23a16721a0cba1223a0d02721c01b09ae0f3465d467b8b9219ea718c3ed0cbd1d2e8fe874a9b4b0f142d14d6b88221682698c3cb1bad2d4e2728b5297032e041a98b7296d70d541ab8b6a9a5f15842c94d1f8c3e38c2663c147060132c650e81a913f132be6578cb107220e547364caf9cd632bc1c98e68813b027428a4c378a82147a04ecc37102603ac04e451f998e147c00f4cb586f23d4c7964c3781da30dc65a4c45872a0e4c721409da0263112017c02f013a35aa68ec83d108620ec6598844996b34bc1c88d30986f03c40778d1d0722347a61ac5411cdd06ee61a81bb186d32c6658838f196931560bd8d83233121d643a8c828a2b31546d2851498af3bec7ee83288a2b145462b4e2f99160c9a43cc4db1a2921de8ab91990b2521d671083931c4921962cf85a100ce273242ec52102b5212e425887510ee219442e91e510f12d3e1f48b4e9c530fcc1b74c9b9c0a0e4c7044c859dce378a1adc35b1909322e040815a990f30fc4e24c85991632141c78c8686b70d6c1ca83931c510d6e1ad8e2e993332641c78c9a9b4b0e541c88da49e0f4074783903f19513c4e26589409e0f40441c78ca29df3021478e4ee7872a3772772d13105053b8e0de8e249dc31b2c0e44c399872351a76cc4d1099a24ea769c8c90996231a4cbc631132d2d5e5ab89329d9f01e45434ec798de2c02760cf9f114908a611486769cf31ddc3bc87551cf1286e3988a1a9d7b192492a44618bda118206ac00101aa08560328061042903563178ee901aa41740434eb9945a42c44e24eb7918a13344644ead8c5a1c9e3938608993f0d7c64f4cbf83223f52437ccbf216621ba753c7ab235a) (ReplayFast.packedGroup 6 0x1bdc3ce8341090a003c30a864112f21ddc2d586e513191e763ce88868ff716dc8cc479d801e12142c0879d0c761fec3bf874d0efa1c8434786f521361194323864922ca0d3c4c3898f137221d44cc498f883a2c040488398930f192432389c7133e21d616091dc8ff716ac44946f78ff6278c4ee86f705c6003c30a85810a76459462a828510ea27ba3fdc8bd090a0b8c3fd9073001e261c23288c5083a426c30a91650bb2119c1918c0a930f0b8c37b800f0c2a16ac2c0853b22ca31541428a7b152221d61d785d90352212e43a846706451fee839800f0ff62a342d58c3f0ee62ac237bc485001e25c430f86f68f9f18ec3bb86e5216242dc70985eb211d0b8e24282e30f9e119445687cf132a134420e86410efa1c84007848510961a3c17187cf130e266c7274987a0e6278c4f589dd13ca187c20e8ec71f5e052c4ef82c123ba0cb44f482dd196627ca3e7c2e3109612143e789798c823bb44c347cf85c6121423288c50c161854007848505c619043bb87790f9e1df4390907310961074396897913362fa23e7d073151a3fd43ee8a5f1546135c78442e3801e212c32087770dca0b8c4c787750dde193c2c084850c2a269450c89f9196228748b2861f219e119c1648f09140a479450f8f810b6e1f3c7c649a5801e212c32087770dca0b8c4c788ad10961904171800f0eee1b944c788a50c82212c3be872105c6003c3bb86e5131e265420e84851faa266e8b28c5512f20d3c1cc81bd1c35265624288b2931f18542d590b1131b44ac560898d22c90b8e425800f1146459430a85ab148a0b8c4c6c4671e110b8e2c08a910c2a29648f282e31529261e0c690b11c26393a425c4850b021e7437a884b211e122c31c829700be2fec0498bac9097122c42549798d1e14ec8d2843290971214448800f0d1e14ec8d2884b08661462425c5af0c720a5c2c0879d0c761dfc3a6800f0d1e121430a91650b6e119c4df8d270ed60b24193814b1096263c580898c90970c5444646f78dea259461f8faf130e25cc30cc2dd223115f661f88d289731a4429d91a524263e047e98c1b09de3e3a23bcc3f213619244d2436585921e4a059cc2f211d01a642288d3201e24e2007c069001e02cc000916506ca0d9c30a9007132502ce31c8069001e0a4c059916500020ebc62a853b18d20d9c1a792130c2a081c6fe8fb705f2072c25c8c37047a19043bb84770df61cc47e282a1133512e662a8639052645941b283670c2a2bd4803863b0cbe0fb44bc8f2c81674594000835f0a7631a49098615016618bc1038dfd03aa3c0223bc53b22ca01a402382078586076c6fe40b3878e40bc6b981d9003e11447068f29016615f2007c47722ca01a440182f90a76484c30a86390dee212c2248001001e434476282530c1218643198207052618ec80388330efe197c3a689791e5a01941e58fa9096212dc01a8217045a2cfc89081490296327448084b91942022468444b989722c0416549798eea39ec2d785cf042e1fe47fe8dcd1329212e31c80690dee11dc8b288030a7618540008fb7001e3b1412985811fa6401c142865f09c20a4c17c91210a4e12448b9886310b2212c7268e5107263282007d16500d214ec000861518ce003c2eb806f042d11de8b2806910061bdc23b4803a42200ec74246f78756459223bc4772022459429d861521a23b141298f6e88ef01a48b28dab03b6200a1ebc5b707ae0cf47964465910230b484d43d78b6e119479640698b0214ec909861500d20f5c81784d90b6e172c32f873f058d0f5e23b916500d21bdc1b3904d069e43ec3bb86e50e620f5c4bc8989918e22bc85888dc92f3116c3d085f1119242dc45846f78a7618548cb85b71e5a0fb40ce82c7054e446223bc0690a7645947f8868d22c2315431c82930b1e11dc11d8e8e88ef45941a7806906ce03ec57a863b0eee1cc41ebc8970f4222521a0c18d1d9106162db86811fb501a631c858f22ca0d3c0c291391d8a0d0457a863b0eee1cc41eb80690dee11dc31ecf6b1bde30fc49c4477852645949098615106613541638477006a18f237bcd911bde321a034c3d70c72459414981852272163c1a08ec518aa1bdc3f38069233201940ef803504763ff2034d165069e18e40c282930b1e0d0457a863b0eee1cc43f380690c9e1e0438a87751cf61df43af872118aa16bc2e685cf0b963ff4026897908b617b46b38d7f0ad60e647b988da92f324e45088b1713fa16ac56d47e78fce224a4b2c9790b56256237bd1650b1e3b1489c8c550c720a4c29d8ff702d600d47fe8989137d01a61eb863922ca0a4c0c291390b1e3b149098615106613541638477006a01a431ec615106631547fe85cf0c7901a68b29213030a44e42c78ec507ae185441984d5058e11dc01a834115ea18ec3bb87310dee1244034486592ca16ac4db406989aa01a48a185d902b244ca31ed199055a4162034c61510660b1c3279165069e416415680ad112a20a4443806908c511de4328ba108a20ab426143d78c724594149818506822bd431d87810e2a1dd473d877d0e421ddc3988c55069e3f4c23b8f6b0c7a0f5c77b8ffd006a309277bc5d70b9e3f6a612c63922ca163c762913918aa0a4c1a78ba11e5a173c2e58ffd009a35fc7e683991ee6240458b88da88ef459431c8293030a163c1a08c550d1a3f6c2e78477184a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc3aa888921ea212e24c88c2909327942d3851f12b11ac62ca800f0d611e0e548835915391ac63c186b1215e147c2d388ac8d631a6c79987770c8a416c4514595801e254400788b50d623ccc3bb86450c163c5424285948d63003c35847e79f3e234a3cec64520e6416a17dc2fb203d1e0e6c889ba8e8f3e7c550471798f60e4470246f786b2156a358ce191e2a30fa34dd2211c6919ee37a89ba8c7b30fc8f4909c8bd330fc8f490728b2b41e43964533801e254228fd1e9114513ae2d489fb0b4e32fc4f244b996d62e0225acfc712d11206250859288c718e4007846288ef018c03384c088c712342c9443b9faa23a21ebcc3f12a10b8e2d385ab1169061626983530309003e2c0800e8503038c14042dd8b5e4622134c4d70f0613f46c990890b2a355a034d21322ca363c1b0400f801e14ec034921304d2459205bc53b0b4602dc8cc42a78c8e28c20c2c60b030a1ddc31d85df1f49061639885e881bf18dc26a8a0f05c501a615381850002061406f86150c72459429d88030b1e0b741a79007236e20cc2638fd31bfa45840e583d70c821ddc398843b120601a44788d51118d10ee23187a11f0620ea153c00f22ca061429d80010b1e401c14290350922138453384491ef6138c80086410efe1d344968ab5123d061631c82a7030a0b762c784a2830b0a9c8b280df001e0b7421d82ed1932061221dc58f05ba0a9c8b2834f0a76037c0078285059214ec90986150c6e038421d860704923de48e181d1233110ee31b8d170c1210d47b5860b0c821ddc3c087790e621c54433845b0fce284486688ae85bb0b7400784398c6238f216ec2a722ca14ec2c79139050a361421c91650b1e037c1a7800f01c2434c303823d1ef2138c16e86410eee1dfc37287310e9a18f47e68d7f087642dc4548849114d10ee25c88c4887314ec89c8d85001e092486942a78b1e0a9a174c0851de50a9e06f84390876003c17482eb22ca14ec90980df0d1a0a9c8d2808688774594868843a854f18542e78ef723320a9c419443981be003c31c843922ca434429d829b1b0a42e421d4439a2ca434406f843908770b1c29d861502d61a347348833227510e629d800f049245948688d8521a50cbe301832e86c30db41b08c3887c711bc29943998a3e007c303838709050d0624091f885c7135427540df801e484c8b2853b01be09a61b08d5a84cb185468b40df8b1e09a42c0916504ca434429d9213001e185431c8d850d1e0d04784816b234a128c06f868f08660b8a1a0d16521a2099429d800f09c20d042e7816b0b3a12dc7d843418c72003c29d916521a20a141a082651f120b5c7348f93096a443a1a0c00f051218e413284a285c701642ee4265a2ca0994007853b06da484c1b08d4684cb0994134c2e322c909968b2853b001e160491f858f22723b146c2826904ca0b040b58ff7006a3ff416e42698b0214ec89c8d85001e1a448b282650cba0b0418d826885bb36443f3847684d3459489c853b1cd244ec2c785811fe6180413784ea84cb1854348853b1f9209940b5913b1cd1099612481c785ae3ec46a586ba831316ac61f40bf96321e8458940bb95322a34540835322c5003e0e380bb11ba16040e380bb15c618ec3bb86e5001e459417188c7017e062413289891b2109961a7853b0e2e1b943478c3f1d7216dc3fd859d07720f8c20d91610c3231120c4c9b70682288205fc581038e02ec571863b0eee1b94007916505c6262443240bb817e071c05d8dd10b02003c8b2834f05c606243bb863b0317187447241898dca1cc422d888b21c2229205fc8bd0177071c00786390c3e02ec05f863b0eee1df43ba877f0e621d7c3a682dd0dde38d42c09139036a459429d858f069e3b14171846308b61e844b2818b073217b42f88439087606a42b582690b5e16748cc8ba10396008401a818901d203b414b8c8283131bbc13291ab0d621d1c27484b913ca1a6c0c48170897316ac92189ea85bb187c05f863b0eee1cc40e380bb1c6a003c8b2834f05c6118c16e83e58b5623121ccc9ef0b562a4216ec49101b1062e6b68a7a817f071c05d8e350c3e18ec3bb87311c16459205dc61f0b02003c11f82dd0c9e412c7f6863b017e02ec3bb87750dca1cc43778fd522ca0d3c22d843905c6359c3f381a903161a6a171ce070fc10b760e3800f0d1e0b747b591650a76163c17185b70b3a0cf48d442e3987e252c48f82e312590b760e391390b02003c30a916505ba0e6471984c709a6364469b91e51e1223ba1ccc00f038e44e48b282dd0b1e160461f839885bb14ec34785b70ff612e42ce8239228a0d2c4e882dd0cf50e6630f863b0eee1dd43778731123e22844aa892d06a606a41a08069219e22ec0ab82c921550b8e1a982e286473fd452d41238c3e423c61f8122838f163c0e342e389a219043bb87171d8e107404583e4838f0b8c00781c70c721f847c582390ff205ec6ff8ffc85c7224c00781c70fc243ac11c82e31122107444b853b19663d8c45042e3890a22620e3c875114a21d43ce86f705c612140e38465064626520e3c6f710ea1e741718485001e16043d581c71afe0c8e45685810f56003c30f863b0eee1b947ea877d0e42107430a9165069e119c2ec839906463b8a0e3c5810c3e18ec3be8f37045a185450c8a350352071c29d9165050a01342ec884a90eb) (ReplayFast.packedGroup 6 0x1f9227cc24909d9115679987751cf6186c326860b11de24841208c210f06115434e437f80461f4400784cd06fe092427684ef90ce2312276ce8524223cf4720831d1882001c09f812d23b21c4c27683cb19e90dfe277837f11dd13be27788490d1a18c427c85b703d61f7a277c0fb10e5133601187d10c3630fc2d4843904921332269ce411dd60c72266c463120222b4720831d0592418a21cc02308c63ccc3c08715120223bc153cf49019b025c8844023819a1f44011823385da10e2011c7d1019a09242d38233099a0a9c2698f9f09de008c12485bd116222dc31a854119b913be7cf84d106aa16f445984991155134e2d388d320e63adc79987770eaa134c0118553119e14d431a8cdc89a70d5442542a78d363642119c0cd0466134c2d385bd0bbe0d3c67780b910163e7c61f82a72135134e2d3857c84671e742d38c3f23d2177c1ac89c4819b169c3e880cd23d208cc26984cd1b221bd431888970c2e110c4fa872689a7169c06691e90bbe0d6444a837f0bbe0d3c67780b9101647a484d8647133908ce06685a70bc2150c8f4823309a613bc44686b30b4e47a4446800f0c821ddc3ba87551cf6154c85287839aa20b3441146b3869e121483a8ed91c723082277ce33081a23c2191c2cd1e7e025c34f42338b4e47a42ef8cef069e02e4119880b163e426a119c5a70bbe0d6464340cd8bc21f44007888904660c8c066869a8647178444482330b4e118c00786390bbe0d641aa86b3090e177c30583230eee3bc42c48782846722fc4698f330f021c541198f48819b41cc75b84f909de1264066479d8b4e38d461f879d0bbd178623185e10b4e47a446047df85e62b0c33a47d18fa21f7c46d861f0c761ddc3728cbf11891f463ef84630b4e47a44ae896320e61f4475b496392ba169c3ef896323d21a6c75b88bd11a63ccc16787750f021da438a88bf219a16f4451495d8b4e1f7c2ef835506b23f940c78c3f23d2118c007863905263b3c4b2925511a619242c48ea117e206a43c1895d13dd259600791cd148e16f451f8649211e162452749638fbe118c4b192211181258e2d387df23d2258c30f87df0b4e118c7f285df211e063c1ac864913c229b42de8a5492c7169c3ef846323d22902445c1cb22191f7e44987df1b22121437a47df9112169c2ef8cef069e0d6405c88951116202c92a8647112d179e7d991968bc3118c44745df8c16179c2f085df0fbd25762de8a628adb30fc2b68fe492ab2dcc2d58a3290f3192473640298b4e00a243ac8c700562312014c02906aa3762433cf9f115921962d485a713c91f3e45784d311591f2e7cf8afc8e7f484c39f46838d063a6a278c69109e11b062a38da4895b132c25643318caa0cc21f0c4d507c1129e29d84a68aeb08e45b8451f8c5e3382188c1eb062113ae15786c08557018c15540cd8ad2033468744db81b216a46bb410b83b6042c3e5446389b6118c25ac29f0ee51206240829688c7136c91f84630a3e136c00786190aea13ac25a86f50f9d13ae27591e88aeb136c00784630c3241cc2ba84b512e63af44b8457588c6136c839800f0a3e18642758575031e3f922bac9dd0c3e15d23e7cf9f12ba3af44ad4575a11e3f94324818f23a913ae275857513f514ce7f2908f031e191c4f4451f89b648fc007846320f2136c30c851f096a268475e89908a3f003c83c88650a3e187c56e89ff239a2b1c2d581f48a3f003c83c88650a3e41e484787cf0a65147e83c851f10cb27b45478a4d14c216ac75e446389b643dc23145338c92282a28fcb0f0c7609043bb86e5216e22d226dc4db0a66147c49688a10b4e47a2424c5a7125914ce26d85328c7b134c43345bd83b648444018f45000e002c405856f0c0a3e6c79e456f9b5a1c4c1e744db9092147c26d800f0c723e2c3f081cb0ade21d414b85bd10ca21e4875863d0b4e258c449487990f22592432cf330efe1d343bb86fb10ca43ac4a288f7127a2b2c3c945bd83a616f243ac8191b663acc5ae45bd85ae3ec48558eb31cb115be26d88490a3e16f42b7887521d618f661f863d0de915be2de895509b61f846f28f330eee1b942d388930b4e147c26d91f50ade32fc1448ac092cb3dfc4b1d1f511dd16f64aa88491e661ddc37d800f20f230fc007851f09b61f846f28f8b0396258c14485bc92c73e2c0e58db30ade0b243c989a08b7b23dc8e985bc92ab136c11c831c90cf169c83348498a3e136c7c587e10922212443389550bd2186c41b8963017a1efc71d81911331258e58591f5136d255643384db0a3e17a443cc5a710eb47a46c88c3e90cf136c28f8f8b0fc21244424800f0bd221966bb8c2111ed212611c86910c72074c424829705ae3ec4855806f026a2cec0038ded1e4604b472984ed0bf212f2424c8191b66055459d82c90852468c3b5479d86b22a8228fc51f11a50cae144832a8bd3185c43c451f89b617a428f46b1a0623fe4659467b859216bc59745e98cf641cc2f4467b858a2e4471a85e9a15223122cac5af062915be7c582390d1e36cc40c8ffd16ba3f7c2b791a48a3f003c46644db801e165426d851f10e63e7c8f4896e8a3f234c26dc595001e1ac43ce84db215e19ec45685a70bd1136e26d90af0c2e147c4b191f51d763c3a28fd0af110e169c857851e8f3b165442488651e661e743bb48658b2a1ac442488c51e66)) (q (ReplayFast.packedGroup 6 0x42bc82d909900ea110c1b18325236214441b481291399128627683ab030a150c216850309423b341a788bb0b521d1c6e385de8a07150c18884ed0756061428185ff0c5b229445488b311620b3c65345ff885a16f626c83c70529150e27683ab0c761ddc2a188bb0b521d1c48f8dc70f99150e27683ab0c761ddc39885030a8622bc45590e71161150e0c2854b09b20f1c2a18ecd080200ec1ba8547089e14422a1c3110a8606122b6c4e30f6d150e1e385d50b9a150c81785a1058e180c15691b08a0719142d490af016513b630d861f0a0630ba1d5c3ab09320eac2a5818506221a3431282c70d1a18943f99157055230d21d5c1850c72152c2b684ed0756128673a863b0eee22ec7cf905b0c8e2aa21d5cf330eee0c44322854b0c72061427684f920b630fc149819b09420eac06380d91aba154469e44ed8b1213b22b6c185085e1a3418886190b6a15042ee84f1a2c208ea059cda701650c562b688d286230c5430b8311030a137c82143158622061455c8185053e08e418a81db0d2e1b040358af90b72109462e4315830a13c4162868f053e13dc58f8315209a23a430f9255062a154e31d87770c1a23f449c88e91436250a27bc4d9078e264c2fc85f7097a3834817814100b113c655c829f058a137421791b718ba17ec2fb84cd0b7613bc8558cc70d6d0efe84c85bc86c7137c22183c7108232ec1a780191e6a154a188c3bf09e2061484b86390a9613dc18885b70bfe17f4316859f0f4e078c004801906c6164a30cc6390a96164a27bc3150a06410476444f1830a0efc278862f062113c618a88d2877f0c541df84f109ee0c5430c856d9f3e22ea27bcda70c3219043bb856d13e6192c82d44f189e20614412831509ee22ec0c2882509ee0c5492787771cee23a2278c185104a0c5427b88d2877f0c541df84f08a073e7c50044f18c7e3b04278904d0c3e18347cf863b1412229c45788b10eee286c92a44f1830a13c4281893911d2371c091463f914622fc45e88c7119616a43248d1e89ef10bc27b8f8102aa0c5c36744f78d6e10bc26e8f810d0613dc59543bf8a9618e40c28315077e18fc2d480fb117518fe27c854b07063f922dec60d0e5a3f8c379819314110efe1df85b509d913c62d4850311750efe21784f1104a137428c8295077e2caa2b5d03105ba1eca159c3c71b5a151430182b28a9b23cc87388f089df390438982d888ab424c44c43158d1e11540c2854d0a8216d48ab91d10b1240bc0bd84ef058a08e45c58c5d0c4a106c5a780f7233617d43f0857f030e0dec18a8ec90ad50c562a58ad91e661dd473d877d0e4216f418a839706ae296a2a6c68f08aa061479987770c8a183427782c50c4a150c2a6904d0e5915360c2868f09de0b142a1823908aa3ccc3bb86fb0dca15342b58ec9197e061c7c5831d0396474c446456b84721a3c46f8f330eea39ec35888e08a9b061434782c50a86189411c8f330eea39ec3be875f0b7a18fc3588a991e661ddc39890e704721a3c3ba8e7b0efa1d7c35887a115022ab44bf854d085a468c2b5463f8a962a9c4be853723ca15ac52e85af03b6178635386fc8b7b292c3588a488a87264c2fc85f70a2113be22a8f330eee19140c2860d0a9613bc39685bd0706150a2decf330eee1d5484c8da70903110c2889097172a210222ac18508aa120421785b518b912060c284550a9618e4217848108c911560c2869109ba3ccc3bb87550c8a18342a584ef0e5a10bc22a854122ae16f48b081e3001201b4202834f0706156a276c42f1d9a0eac2c9445589de152c2768383215e11522dec69109ba0b0492086250bf213e4288d02f1e5216bc88943159e661ddc37d831523a613f62d789a689f31f2c76944ef8a9616a4276c8a511460e0c76444cd82aa0162232c29f18ba36cc40c85b91885061623281850046061c76488da88cb06144624455a04e233a1dec46d007a1aa40614185830a0dfe0118187241906160c288d3117a187c2d3837f0046061c57483bd20e6423a1dec6170046061c8138fe5119e3ab475b437f90ea03ec46541858046061c2d38f330eee1d542ad83550cc2150c7f1879d118612648394023801e008c0c2892685c71a047f342638f3e35a20c2c1850046003c1de907905c60dfc61f895104c624f41ebc64721350dfe1bf8023001e41e41eb8023001e118c47184550916395222ac63f18d90ef62428185877a0b8c22a8023001e24cc0c2849508c9115624883bc85c7003c1bf845505c6000400784630046233432087770f021bec38a84cd11ee090422c895122320bcc53382c9145e179a266c24909a511666a88cf31e9111561bf8023001e0b8c00088e30c821ddc3c086fb0e2a47c447b831d03b6134c116860521f2465c4a84439863a10e40068832877b008c0078e19077910e627692110c0a002c2b743bd919a20fc825893286ff118c0078023121109a600082c68097012c799402386fe09a401183bc84d310e4011845506fe11643e8426384d213f48568263186911662318901124a24b43188e3d059237d4245883688ab12141bf43bd8b7a13ba1bfc45506fe008c3e884631ed62404492892d0c621a042db8e3d0c8219d4164877f09c60ef43a6809b0a2111561bf8f6b09990dfe01187d108c60dfc71a8e2b1f3e1f3c27c84551c66193c47789210db6265c2e1892908b2) (ReplayFast.packedGroup 6 0x181c3008ce50fe6146414987fd9ffa227a3f9c5d7206a12442704525810a195c1608524826702145b18c73209104be2c6858f0c2a352c098800f0a7645943a2833d016e0214041812f02660ebc430812d055a3b145c8848b08ce3acc14b865f1af6175c7fe884e8263157c3ef812f003604c43f2cf5d07fb0b0c1fe81db0b9e084a097c3cf0ade04ba3efcef51c2a41a41e747d1a2d629a23e7c197032a007a3e6c6450a1a2f1a15fcb79057d12ee26a84bb0ec632023e5ce091952389472f8e67037a27623e4c58f00b60ebc2b147a78b02163c1bc44598eda053c22c89ab14e60634509479d9a260172249c49300bd08a6313867f08f208a440347959452411c54d47838b96197a256c4ad12c1018603080670801186630c8fbe8ebf288c4aa47479e7a18146d647278bde222c3fe47198bb21012114c14304511c5e3bb87750e7a39ec2b546f396ee2b741678b368db70fa432f46cf827204ec40346b39e2246b43f746a99a1a309c1c88d0a8d3f1c5c701469b9d7e19547f446839e2e3d34109467b8896440424184110a11193659d82168a8f3f7c8d98db0856f3f7c89882b6850318dc03e8281003d01de071854700ee06ca29fc53f032a158a325c4d918e1151e31b85468c7f38547a0462d901a289a30cc5970b32442a2ffcf991e59178629d90888bbf14ec68b45ad8a7640ba0b9c1731b0915ee7a7855a8aa7183469944ad8322063c4f141a7895a22ca0b8c1a702e1153631586131a2209f2170c2e101ca09f2275c4eb108e06444284547849a45b22a1c0e50276431c7bc420984920b5c16082088a670cdc222451186ae2a2227cc5a909f1140e1248e4089f3064c73644f79a76021c63f829485db09241768e4089db289c02c81df1f4e1672275c19321d1134e1e387c11cd20024036430983260c22256c4cf115d12861e081828613183418444598a963a5221fc5ad0b3d100e2ed8400866b1c6419a43c585ea34ea1d5c0591ee90d768fb85a30b8a0d22192c4df0d820d741e2820308050c7634085b71fce38f433a81471a750c661e38a8486230f1400f43098d7e33fc73642cb8776167c0f0801e8557143c3b64263803a324a0fbc19b08c506162d487c8829b1a3c16284f6824718342d4819303ed042e2bd902f0e0216bc13140f38782168205fc2c303b60c7474286c100c201ac5bc8c2916463102055c1850c72152c07980ab03d61a0405f82c303b6042c5c58c8905e20bbc1e08fac817f0c4405580f315c202ce34085b7000244643c4819d07ee0bda055c0f3062206142a58325075602ac30b84df016602fc5c58af50c761dd473d814d0592048c155869f045a0c740c38ec911be23a427988e4855703cc19283ab0156152c0c28311016602fc091861709be05341648b8b15ea18ec3bb86e505562b5465f89ac85571e54272890482470614188861709be05341648b8b15ea18ec3bb86e502461a7c116831d030e3b24470414d83b61b041618b2f1c820aec2e982aa82472b3c65f89a8817f0c4419283ab015602fc4a5890f0622011c6fa848b108902fe18880bf0246011c3ca8df509ca122c41d41239e661dd473d8311008e24148ba88d6817f3ccc3c0871506220b2c18c8906816730bc31d87750f0239ec0598c2f0c761dd473d88cb087e234a055c3ab06220c9407981850a9602ac16181db17161f8c3608af50c761dd43c08e7b0e2a02fc09188e91d92243c0c38e8509a601ac5bc412386222bd431d87751cf60b0c091814d0eea39ec184892f21462372184c7751cf61ddc39e830909ca10dc25686050ad50c2624e88de829b413461f86450c761ddc82688e11276251c4988ec90a6e10dc2a88d9e8247241448384e5206219ec3ca40bf8622152c059c8d30e2a076c16188c1016622f485188c88167292c6b490f90b5e08b42f040ab864a0eac82680f3016602ac474861f0aa6048a055c0010622413431c8c3f029a02fc0238df50612347424a80aa86133ccc3c087150f2a143c184414d8622241448384e5029902ce46983ab064a30bc188863b0eee1dd473d8b1f016610fc3068aa31532292c50d8a5e887f011c45e9175119102ae2a58ad91e661ddc398843f1e661ddc398904d187e000405f8cb311be02ac2a640bf9e661e0438a87770e621b948418257162a061c22c80be887f0c4448290e719662cf21d5c325030a03cc1b1c3c709b201d422481151f223ca40a08c3300b210fa192c18501e60c542468618862b10bc34685b522ae177400681fd1725081629b8e70824b2094217868d09ba0f1c27b8ecd080200ec10582050bba492c62f812500b103ce0c283110c72152c18a8681064a189416380f3090e164a079c6811a4203cc2758c34864b19041888185062a477c2db83250b120d8c340842d0bba1e0438a83ab165227dc4af8ec887571e0438a8311030a0c548ef85b7064a16241b18681085a177459489e086c73e7c5278362864b0eac0c2831523be152c03c83250c821ddc39884a1114a3b242a583828943279c87389e8864b41342d48fc306490eae07d831486c716a431d84f91f3e1ddc82d85330c8e25f2192c5a90c7613e47cf877720b6177c3238357152d0c5618a818509420c4427683ab0c761ddc2a58363064a0c44316432589be01d422184871e52144427185470f2a21ac1b9832486c7191426f87550b52))) (q (q (ReplayFast.packedGroup 6 0x35cc0ec8f7106d611421e1d0af0ee107e691089c08393369c14684d3039224d44e0822f031a07e43b885370f5a1b8426d875c83f3072449a81f90eee0f0a0fcc1c9126a2704269818d045e193c36e81f909b61e041e1cef10785136e38a808b1e95134e0e48011058a0b046d39229138209040d38935216e1ba437687590f021eb477887710787163491141c98392004416282c11b4e0f0c7308f2e878748a40d383c30ee2160c91184cf99c606344e043c3a452069c7b5904d0c9e064c74c86e90eb2270402b8555069e14d426941c983920a3600081a6839327040f28303058e13a43b884db099e369c32791e9244606341178635249e1b2c38781c9225a0c1c0d282c90f860a3441e80550785136e0f2830309b60b1a274c1e506060b1c124865b209a14e468b44db9b4e063412481e51262369c181865b209a193c68b85390ee2066c8f48937092e162c0b08ee70bc601540a78fcf18c512ce746891288c30f047c38f2c881f19cc89b85a087db074c10943e98a7613641e384490e7e3c6212dc25b1e9e1bac2ac832b8e6e118216ec5ab0c221afa16bc4e519960b7433242d58c8a41b215bc58d00f109962b0836e83c716341b741c796f62c445498d531671048e7d88da903be07841248c8d0e360b5c16083030d1e48fc012819b038e16640f182d5056e2cac3b181270656048c23186250d6e41341c180c703360fa41328d3f0a1a136c61f43e997da372432f808b07e233da091c68f03c636a40ef8fb105820b5c0e38599056e1d8c195824905aa166c38d8025033607840e582090606146c09182651832031c0518d44824708b43478be31c022f9432f84c7096e352c19083ed17260fa409143ed869214c47bc42b78d1e1464602832c84cb0a7412f82b704c90b5664682c1229e021a15bc2d50cc616ca132c29d04be2fac32f84b71a960b4c384870b049216c42b282b70d75078e0e38fb10106103c20883cb03c5048e6e28e111c1e143c5578a3702462e5a0e3c2c11b52078412491d1056e1c6c012819b0d1e3ec416b8209053a097c0e385f70bfa165c6b7865f050e0a246a584a523ba264c25980c708c6146c0518d3f1a8a350c16a870709d1071e6d4824903be32347d8859d0b72071c0938086838f0b046d481e10492474415b81c6804b1a3c1248fb105ae0b0430a853b004a16742e7832d026a099488a812c804b36a438d868f058240d47d884b703c2092464682d709da050434782c1206a3ec425b871b069636a42cc81e10492323416b84ed01060f3c2c783ed07d216048b28cb50bba3ec425b8d4b05ae333c012910689db14ec1248c1109da39fc15b812e8a3725b428d91cf214227c228dc9d5239e28ea284c1471681081e29d81db22ca081c6b9880289df058469543c9a16208bc79c435b85a23a0219ec2c103b608e47c586fd02f2093c27743058c1a184454141318b1a163c098800f123904c62c788c30b1e163448e83050abe15840c3858f2232160419e87770dca0d6c098825d02e602e4097880b0a9e19ba098c68d0ac2160430a82c30a8e34b40988fb9008d0d6e88c85810b1e0c142b08067185a19bc0cb82c31c82151c5bc83cd01750c162c788ed060a061c88c858d0b1e160474c86ed0f020cf448e43058b1e230a13eca871d322c2205dc047025e44642c6858f02623ee40c3861506b602ec2e691990396080407b8529215608f4182827c867b18ec799833c860b19043bb86e50df6095c46088d3221a22fa13ec8d112ae23ec6a9890c828b146c8b340bb825e0d6c3de8067008e065c03e824d047a44642c6858f026215840c3858106f215d429284e30f96177432a868d0a12016c0a2827d1ebe0a6c8ac80bb123a0c1448640bb8c821ddc3bf86e50e621d3412b88c3079202ea3e5c599000236c22bacb710b323172292c60706f214947bd8fbb053615d2182ccaf15a6046418288128a4b3ee411e860706f2061c7bd8fbb05363c1c20986410eee1b9412b87d1150d0f2692188c486b7019c023812f032e0f2403e433d8c3a2d9a099c6010c0e3c1c1378482825f011c033834b079e14ec0428083144e04cc3ef812f101904ce023834b234e0f3c041858f0b020de4099812f03c7352c6088f7882670d2c1e780470a76019c0418a27010a078c1258c19227104be292880e808f44642c7858106f2019c09781330ac2157c1ad80471dea385491e91a7079e0214041805b144e203429282b90c0e180419e83791e0e1ffc337433d8c2a0cf2337cd7f187e247a19ec66f0905011e2c68047067a0a4a023c1332232163c6d9805b1eba0ff402387bd8b9e07ec8cc46df8586076c3c54047808e104e65080931c6d0d6e09985610b1a163c2c0837900b6104c77a923d123a0d6c34bc8e712a606a444f45759e0e2472209c1330b1e016c2b091190b020de42c6833d0526104c7838ad716d226d459687bd16c9104e2c78f5d0c2a17642e6840708661a5c8cc87bb1b9e057a19ec58f0d1e15d411c82c52156166479185190fd610ca099d1190b1a163c2c08379001e45943a28e8b08260ebc703813310061f841498af70f96023c6844133a2ca16341d780b70396003c09986192272122c14b889f1ffa08b44a0875711a222e4495818d0dbd04ce8b2858d0b1e1d141d7841301063a2c19e91c5001e04bc2c083790266001c1b685250572) (ReplayFast.packedGroup 6 0x158c0b980470c6e037c06891991e5a20441bc91a523c20b6c3048b41017503462c780fb0b1a160402380df016e14ec2b18187242618542e685cf01a232d4735853121c600042d181cb1eae04ac8ae8977038e24b446288ef1aa22402095c68d099a0cb4135846481a302dc2dd85b9008e363c90980d123c20b6c04340d18a76158c9098e4522021f3a023c53b016e158c2c0817301f616342c7861501a209a414982f91066011c2d18f2d1c8a20442e68197026204ac248805c826316e42c08615196a48ac1fd412b85f22e0c20940d18a7602dc2b1858102e6185406885cd23323cb40958047061e057a095c61509aa20cc82c83a71b9e385462740d18a7602dc2b1868d01a213541f083a71c29034629d868d22c202dc2b1858d01a2020c0aa8491052e20647228ef5079d034629d80b70ac616040b980fb24260c0402380591e5902de242812b016e158489c8619000214ec2c783af01f616340b185811fa6003c14282b10b9e034411c8f2d0e8a020c34181310922028c14d8de88563185409580b70ac244e430c8001236e1cbc10b412b8ac216342c785810c2a037c242883320b244e47628269000236d4095816b092204fc43e4295830e008a03ac6372291012602485d500ea16f2094c6151cf9012602491df0e7d0126024812883af47344b8895b032626420e9c5f313ae28f40c68ab681a713ac069412989b20f1c7f7924b0b42049c02c4049878e1364024865f055a3e42024c5f909b212f45be8129085a109402482b10bee184c2c984751ab104a603a84d9052901d626c82c300ea40d43f182b280eb136416183c71ac2194c340868d00ea0f1403581d70252074c08a8b3f041e0f343e780f7193d0f3626c82c30d1a1a040e98653078e01d41e28d61079a045459f820f00d6449c0cf427b84f633320e9c3c709b21a043468075058635840e98dd7010d075e1618e0d0c0e075c22843cd89b211dc15943c589b20b0c6b08c4708060fb469d415182a2462c8a541cd839a003a1d3c6151a290e9629d8dad032a065c90a83cd003d0df621b8716867300dc6c4433585e61a042ee83c50e5107be0d4807e830b13743444159994a32b208bc2cd0ed5044630886e681fb14dc0c240d390a6215c0c6884c80ff01fc64180d3012a3892069c15900ff01fc19a83a51b9501fe0698e25066a372c03f811101fa136a088c0d30a523892069c3351b9614b419a8dcb00fe04dc080815a80ff04446a481ef1b16027c08b8e231c420ce403f80d30e4a1aaa0f7c1111a92362c08b8e231c4201fc1e883a71c3e0f6467c8de503de0df438e8eaf19210e9e19a8dcb074e33e404486d919050ece291840a874f0ecc1e881171c460f541e98cf91c0e387a19ac335074d0ece9018e24866b176404b8e16822f045c6e583350a490e9e04c8e24866b0cd41f58e25022e02646e54335866a38946f28528866b045c19a8dca822f0ecc67c8117080e0fac1d341179c4a02546418117099e0ece27483b3022e3c92269c00704a23cf40364159990617640ac43b3811e38921d3c3b1074d0cd619a8407076610cc27684d28a4b022c67c44ed8a5a022c6e543a5874a117e08b805e82230444248845e89a7379467c4417882e021a088c111092a13b40634111822213b4676411189da0442227c0ab12390f762c985d9089d04462518e970222134a19ac0911905009e5e5802707ba0cd2276c487091613b47128d050a5113b67e88c83091613b4044852519f113b67e884d3990602446e5407f89da01fc71284d31b9603a46608d23190601fc71284d31b9603a409b8d8b01da3524292cd9902b3024c70b407f81d213b403f8ec3190501fe03f84d31b9603a40ac852702b5056603f84ed09a6372c0748139026e151c6c5816101da3e246c68d4880ff03a42698dcb0a4a151c03f81588a8f13b40748ec309a6372c09b8d8b01d2320c076845f1a9101fe29284ed09a6372c0748bef02aa01fc294c095190501fe03f8f0c8a4b13b40748ec309a6372c074815b026e362c09c816109da320c0768d491b663bfa276cbc51906022467c44e98112320a269c091190603a42698e2509b70edc7b4808f19f1134e0488c8301d23c92267cec319f1113e2b08ffc87f70e8c23d84710e550f0e252874485a319fc3138fff176619da146d0550f5907e60c68df6824304843d641c9845a1be415041a785e6021a085c62b21fd004626381c900221dc40559223192e0a346d389c1039200443b880ab2446387465f86e90eb21eb42c389348023072470e81f91e5e188c8268f6b098e1854008810b24461a2c693922905a2069c33387990df6474c790876e834f3dac82685af0b59042e00884c70d1e40d416281a71b4e1854784922903f2133c797401183f23cbc0e48e1d1ed64134008853b02161cfc91441f99ed6477c82641c9898e072464b922303f2069c1e18f2f217a134a1e1c1f9034e131c0e48c9724463ccc30d87751cf60fec2718edd089e15e43478da7206a0f0a227c4c70392325c91181f9034e113c269c7711f3e369a227d04d1ed6198439f43fba09a3dac26381c9192e488c1e38f290f6e17e4301844f0b5e197c78785a314e21dac2e8857908020fec0f0803b187907e62698771098e072464b922303f2369a269d04d1ed6131c0e48c9724461f1485e8f2f1e661dd473d8da10a76)) (q (ReplayFast.packedGroup 6 0x401780051be2202c8ee907118963972002c00502aa1814220802f171214c42ce800b1eb100160aa802f0c0a319c2208b890016122404e8063000a07ec020846d090e195456891a5079d00160aa8605005e002c2208b89013a018c0ea84890916001424280010046010c6f2803b08da121c32a891d03fe02ec2ce911f0c6e3c1c137826b0906105c409832d007d02ee8d3923d0265018e2cf860f0b45010e017848b00c6119c243805f0085018e24584850002185c7878161005e11042368035090a122c5c481550046122404e8487123a18140058001007e018c8d3923d1b2a09bc410409d82aa09240178005049a092c30286370002135c6f88cf1101634c48388c4b167e085a031c09d0b3900be0aa824b049a00bc0318ba1090e01a42448ad0813b185c233878280c70554125824d000200bc10a801f090e111403484850c0a110430b880b08da122c32a848900462474031805d013a02ec1cc85928177039413a826f186102760b0829b007e164c1c38b4880c7008c48e8001241e09341258215003e181423a847922021664011863700ba018c33b82730b25018e88084110cf6051409d809d108500be0aa860523fa121c0aa86050496093424282490c6e000430b801f064a00bc1e98063091611d423c9101082205047dd81a70cf60514598813b029209b405d41499e0e35ec41a41418496067a031c15504960934031402f82aa092c126802f00c70d840cf402f82aa00bc13b82750496093400f832500c615a4302847d220202ec0cf40b584ae2332017c02f02aa092c126801f0c0a18dc220848306861052017c0630ad2122c0aa824b049a007c1928187090a0924302823d08820394883805d1eba122419d8343068a195401782f523cd00be2ce85af21ca02d40a08843005e24aa0a0c6410eee1b942268149028205b20a4c6e504ae234a0a0c6410efe1d343b582c90292052c2728b010281113612b88ca82832a2c6718b0c816b20d448e802f089a2d6c5a98b5480c70554126824b0492181431b84410c2e018c00f84f1028203948838399090e0cec40580b489e305541268cd0889b19040b687770dca09f20aac489090e30d460c853b0b2504a662888c08227028c69540e381c6093400c863702aa48ea01fcf1d1085004e92c8113049a0064009801b089a001c24a803f0c2a04a41404407880e232a0d3d213034d13b62378dbc89d7034c6bb80d9031e0fb220bc13b082d0e5e65e8e2d037e391a17dc2fb1fc10dee1bd839686eb0dd401d821689d320bc46e80bd1179136e11c819a84b7169c1ac825a899f004473644cd9d863c9c10b4175842e00cc0ba44bb865207ba23bc6131a2a149c40c43299e221eac19444659e3623d2230c5bf010e19dc10e85dc837721b40dd81c1037e34e2228cd41195110a64158f3b11510b462e787ef043a0b4219bc3370715104e3218ffc8817194435686ed240d101e74c88f4880714dc27c41a79dd21dec0d344018a6e32fc0c886b4824308bc0c78120851b0a34866432b8322097488b832b0dd50ff63088b8d03ea194411681870e02392410743f7858a18921f6c895017a22221f5c0d31d3107f690981fc804f0e3c01343e183d61dca082c10509250f5609c8542829b0a7c0a6432f8bfa0cba1e9c4431c850f360248b26878b132c6aa40a981521c8a1b8c4cb06e10e9e2e28cd4873318cc1cc4107820e128a173c60d05cd0e9611583f6816b141405a432f8bee0cba1cdc2cd0e4d04b63d4812c86f308e43f08f8b0ff23f6203dc07b15d90dae2b0872f0fc10d9608c90aa86973e14498434799b6140a19ccee900021a042db8e3d0f120fdc59f831c861f0bd459f42db9c7a3bac18e42bf8b9a1012158cc9b18f50ab684790730092426211ac53b1c8a0d2c1e78085010618b210fc7fb03960d9488c420b858608d41f641fd874a081a0e3c6431ac5058e0c8822f249e3b820aac29b1dc904c643788c0825f3d6c007412b8f82110c40583392361034626e8e9c818b048c05540a582323c1a036cd7907360d1c2b140478d1a011c21780a50bba137406886150cbe01b409580c50802166429d835f06d6484c2669161234a484c6218763057e09a2095c615008e1374346865f0a76158c3618aaa81a31a34023861509ba2c1a052c0a500da011c26e8615063e14ec346842f09e101b6095853b0d1a011c30a84dd0cbe03441058f030ac60dac03640d1808e1adc217868d0a76458426e921308c20342052c615008e1374346865f0a7607f4052412b808e1adc217868d0a76458490991a501a313d404340718b561afa023c071228214ec0388219008e484c06884d520b2049c6988cb70975034603880d10c2a011c2c6853b24261a34298812b010610a43898a270b023a9c097821f090a163c3e48317055e0c4c06f91210e6612446bd8843001e15847838834825714ec1e7874506961ef42b14071808e14ec34691a500e204ac1e7800b069601bc1fe412b8a76484c30a883320b2049c1568a2680e33cb42e6868d008e14ec6d680710b0203442d186bd234a163c2c68491052e017c095800f0ff904ae2c785611dea25dc1c58f071221037e003801b1c2a3eaa068c615008e163429d92130d1a048c12486370c12438c68b856f0b0202dc8f085a31fbe336c8a440b7843e4692023c53b0c2a1a342c0858f016e) (q (ReplayFast.packedGroup 6 0x147fd9164879b001468b84e084d7163404e8293008e16042c783d304d63e541e643d39fbe360c0db87ab1c7e44fa1e6c58f008e003c2c6858104d601fc03d889f00fe254c0d483dd15ae2b7c20e845084d7160429f81b50b1a0274149800f0d2e01fa0fece9911f90276135809d03fa0b1402386151e1e0014270426b8d1e027414f858f07ee0f34023803504d50f3611c83cd0b7214621e6c2390d1e17341e983cd1e463cb21e9c5cd0d1e0b1430a86db1e590f362c7836b808e10ca198c3311b6502763478615058a197c04e8c5d0b1e011c1e643659bd6276a112c48b052e1a6a04ec2c50c2a3c3c1b5858d044a0a5c08d858f0b1a089414b8365013a173430a83d309ce076c23d925a87a708e456980a518e9089625a809d0b3208940fe8db310321f6c09c874706010efe3fc87e086cb16bc04e85811fbe16342c784b5112223641b28db300fe0b240d489530ed62d9a1b2c58d0b5e0cc4164858f096a23642c682c50c2a14ec787836b0ac6061c48e876b1d922a1a198c365052d0276162809d058a08e4109868f0c2a197c1f880fe84d736cc75290aa83fb163c3478615058a264c04e83d303fa1a3c30a82c50cbe08e414f85b9066107f630a83bf03fa09ac2ef41fd87a6112425a83bf1c4e1a3c30a82c50cbe0e944c981fd0b3213120fec14703fa0c021e9c68f058a18540238c5d0cbe0f365a78f2c877f011c8758db32156163c75243a98d1e0b1430a80230fc2197c1fc9164873316ac08843878c8e31f214ac19305290dfe2838cb923cd0dc611f8afe855f29d452042238b6e1fec29d86810c2a18bc88c81a70cea088c1f08f01055e13b21b0cf6d001d0d1641683eb10610d0e02482ac867719043bb860b202a1cb218cc88104923a7416184c724a6169c48881db13261fc484086de824b35ec08e88428097230c02581911121012e24280e90a9601e419d8a8714fa1e5c53d842f0966012c53f8125078e012477d8318867703a419d8f330eee12cc6cb433b8a9601e45af80bd19a509f64f1827d19c62812192c0470b250c76214813b1ca90c4646586d311e90bfe40c823918862d7462e842d1b610b7e4d982a586aa144214ac5a90ec109d67748627167e0c7459f867f0c4e184c2e084610fde088c00087e904250726321847682eb1fe40ba4133928604cc48a8591128104ce48a81c90b1e04cc49e41c9854a09d40e48a7f00f22c140078241030e095c3718f1f043d07260e482950b1e2a9214ac1c9052a163c58d4295852a44420e4c1c91666169c7b38afb05fe2d0c2c4908f0c3a2d120e4c1c914ba0dfc58641c98c920b7c12080ab0c620bcc0f58e3d0bce0b2466f81cb03920b8a17fc64905be2d8431d87770dca0a5474c42df9516169c16f8b611d6e423a16fca8b0b4e427484785890b0909d615282df00f209d43fb8a6f14ba162417f8aa70c620bcc77887810e2a0b6a13ac3111636162458e861d04ea09da188c241127a225c2c481911afa24fa17fc0ab15d616245c786a313910a9616f80790c7216241198ea101560a4c15242df8b1e2452156c19b00450a965758b8f03de272213bc63b0eee1b9474c88f284eb06444ce41ed8b320ffa0f4c0cf03d207b46fd42739e5a12c432f426f829e24c2136cbcd1af1085620483fa83ff0d3c1b841138536044a0ecc6110c92090474388270d4a1b8c2a88e988227031c0b0803f0225067e06a80be830306048a24179892e20b20aac1db0a8a1d1c33485a08293232c8f48966828b1a042db8ee914ce44643c48b411ec104ee0a0813b0fcd05060a2814108c607942a5819a8283051479987770eaa05042d48481028a42bc7998777028216a40f29097077d05160a285a9215e230429788ca828b186c32285a9215e0ab20a0c011027616a47cf857c82773e7c09985a903ca04ec0a08fe5030e0f34011414183ca131c00890730c2e0124163819c827742641eb88c8826748fc055408f85be38ba01ac2df16a100be23288ca804f009c242802e804f00141498027000a12142458132804f04ec674808f004e000430b846901ed009e0008005090e02cc242848b05320584099813b19d205046ef80351bc2051430b8453004e3774233808f053205848728c610752176c07382ff1af6084c6ed81db10b1009e0138ce8828b04cc14c816108a646ec6ee802787b2009c6f190e518c20bfc6ed86f3015624aa01ac005090a122c0998161053204ec0a08ddf19d2121c2298145006a006c8dd923d1bba009c6f14035800a121c0598485028a122c0998161053204ec0a08ddf19d21104229803508da37740138b4f1bc500d636a8ba10e8a3a2c01a808501061b7c4108af2828b0ee4242848b02660a640b084d71d52202c152834f0daa2e846248035004635ec48e8885110621ec2d38f7c828312142458161090e1e140a0408f811e378a0a0cde3011e33a209dc0050276122c14c413b890a121c002848b1bca058470381330276113c48c413b990a1e145a440b38c2e001406184b5016504ce01f80ab1ca9030e00086170186137c0ce40c39362121c00285a509163aa428f409d847236c200ec01d0a92027205dc19f02f202760ec8062808741bc0cf402f89160582002c48b02aa0934002802f018500ee0338310805f001401e80370002085c30b85d708d2197a002c155049a092c12486050c6e) (ReplayFast.packedGroup 6 0x4860ab812111fd055e448856501fa055c47f802b0b1a31c416282391f1605d47ef841282af00ac2c6891901fa01e444088c31122055c92980010b4e0614488415791860c0c015858d123206442448497106a058406384b314063492090c8910056055c090830304be15943d281a900fe125c1484157800203f2090c8d90056163448c85370c4203f409080790056163448c8187110239b42d387a9060a1a1c18188910c26230c4888319030a18944c988ed1226245411082cd048210dc15a40f5832218840d4823f059e1e3c04b80f482670b3c336809705a903f644881331232055c4f18079110203f20abc02b0b1a01e44408919080622aa099c58d005501e603c8129923e048615b802a82171b9411e90b680f3230c03c88ed0056163448c82411122193c76d8191201901e603c84c70056184c3438e9d115501e603c88c30056163448c88910f5a1d74376912b11da00ac2c689190f5a1d7437690b7047a063c12e84c72006236447f828d02c6413c09082c901e20694085883480f3224401580790b1a246203cc4c70c9e00ac3d68401088e1d4c377835b14d2400c52b404b8912123c008402b8056246448e80ab0056246448e860b110219043bc8129009604cc0ab86bf0b4e01e44558911062a0c9203cc9190b4e01e4455891d122223fc20688ed0092140c1108cc282af247448c88c324422242099c02b1315012e48e802b0252246403c868f009604cc0da8157123d06d626380110c2e3ad20abc91d005601e448c81290096245c0158919123a182c320877911021afc2d38133047200ac347800502ae0a242c98db3103247448ab8f2316b9055e0998239123a00ac48c868f0c821dd473d84b30d6222442c9908b0b6a150453d902f14fd04ce48e802b00f2246409480c50c821ddc37281328097031432087770dca012c41a828902ae2064099c4ad04f904a632087771232493c461402b923a00ac0f28223008e230c0948c2d0cdd04a6111891d0c821ddc37288912256011c094804911d904a648e86410eee1b9444890b70be214ec48f89150e2e245a015c065115500a67a883628007088c1f0802b000618e401481290526238c4a6890911361a8c0d483c903de23dc45a8f11036a05f472041298056088c11988f70c821e0438a87770dca088c1f0802b000618bc74c81870faa24241bd8022805702ac32087770dca03ec09d8003005200ac44e88b720420bb447c402b8156000c31c8223005218bc71e81eb05e600ac17a84268057187405586410f021c541f08e3d04660b8c164822d060e223c74188ea80070f8431c8223005203ec317866111961a042db8e3d03d619d4164859309c6051c467861d0c761ddc3c087310e2a233409d80ab04660bcc66f82e3045a0c1c48189e10056374c1398a6b025214041e08f470cf2180c1c684210266077c24f806b0172000c4e641df87fe311c1a787a1026505a616480748053088c07d858900f200440ef86410eee1d5439883c502d200a41ab90e708b617b42ab81870322008c66c8896805303ec32087810e2a170c63c801107c218bc481802905e60b6c490416981f618bc46588c70c821e0438a87770df61d542e18c7907c20d5c0b485ed0be247cc2ab82f31c7a08cc0e581870592008c15082db14a90f1649988cd03be19043bb873d0df61b942e18c790a82162403c83cd116a0bb42cf842311ee072c1dc8e990f26061c16480230cfa336427183c512790f361f089090c821e0438a87770e6218bc749892706f70bcc16d41df8156238c0f4837b07c2170c63c862f0c3e3b2431d81870f02008c38a91f303be0b6c055890886f702ac46680ab0c821ddc37d862f11ee47cc0e58b210f250dd612787a2869b061c20343358b92128215ccafd1da63e7c5ab41e9815623320f3c5fd0c0239043388e72819f033c0f481e71a050abe1f688288317187c0c5426b9d96190210fcc6f0a2508363b68406834f414c1ba41978d0a306c33b41958046061c83f40ff824e0ae2050c2cd00020ff2032c0ff04d61f9407f826b0b1e027402380650ff644640fd81d505c643940d382f680cb163404e826b030e163c2c0806512a6028447d890d12ae18846a68d530b5e072c43b40a18b1a2344032c09d0b1a08342c0826b032a360407f85610abe065c0c3858f210e1e0438a821f117e0194149807f055e0a9c4694065a10e1df439092130c2a01945358a6914f210746598a6f000a4454481834d06a60dea032c8d3022e02842d788c9222a019210fd0870eee1b9430a8ec91d32095c11e874b11a908362c6809d04d6157c0c38581008e232c47a84070dc61bb478f8781043e421c1208953168e2e6c886862109fa353207fc0ff058608342dd87ba81ff09ac2b0861501fe07ec10181ed1e5a0afc2ea89ca857f1b6c2ee41ed8b9a07b207fc26b0abe18542cf80ff0b9e1e0c1f88212841b09ac2b0855f0cba373c10682bf0b3d0c3e2ec85cd06690abe1578974850b29440d4898484d70a14135861500021d3c8b285cf0bae38c4796428584d6163c30a853b22ca3d6c1fc83ef094e1e0c79642738d021ca418785dc84d700042c0826b000a163c02381a7013a003c2c6811301c20f4c30a853b22ca200c32f8285079a138411e8d950962138c13980ff0b5e072c4ab890d220a23ea1e9c26b0b1e195c2e585d7042e))))) (q (q (q (ReplayFast.packedGroup 6 0x3040c391111281030612080c11a6a2502060c9410046068c0688003018103468f7810c816700340684095a42603c2049c0f91192024c09180b312820f844a1861b012a09da07cc8c90126048c059894107c2250c30d8277030e0ea40d140f19b1e14ec22084df153e091a059c4970912031c4648093051616342c8801d107602cc0788c3b00aa225a078c7f91f761f8468c40b3817a24ba049c093128202cc077c0ab127902ce04989411192027446f8ec9012b22c40c688968127123c24b8489002220ec4648591003a237c497823f208a0d5c3884091804609242818f3d011b0bac0964089846600ac030c0ab11c5013e2a4801903c2093c1ba8d731da901362a4801900121a9c16582c68057097c05589090c3e00ac001804d09be18ec3c08715001a18bc0f5819d22320b6c1778268809b00ac00180b3055900ae12f80ab093a254200ac3590d59003600a802b076a3a4400a805f0ff2046c006865b042e185407c402b8056003432985dc8057013400a802b023602240158015001a185432d86130c2e3eec7b482170146013c030408980560054026811b002a19647dd88690045013e00a8617021e031a026c3b7002900ae2e6800d17f2026c6044015822a00545d5801500562ec400e804d175e0e3c04a8bb4809b005402786150c2e0dbc1fa804c809f00545cf800d011a2ea2015c475011100560448475003a022427186150c26185c00a802b072a0e445ba8c170a3a004413584b88057007430a861706de0224006804f17fa0ecc04b8bd6802b007400a8121072a0e4460b8c07005602445ec4015802a00340498bfe802b005400e8393001a2f9a00ac3f50029022608a80ef011203c40158091001a024c5e94121801a024c5fe411587620222078c0ef001a024c5fc40ef81de022422b8bab073e02560068ba900560252077c0890c26185c75880ef0762128a077c00d175214b404ac09717490226044804d809a2ed2044c00d1801013e6098c1507262eba026c00d1802026c5d4402b8c26185c2968ea2802b00340498089176d003601585f7002a003423e85cf1ab1003600a800d009e00ac2fa85fb05060c4c8fc4015801a013c01585fb0aee0054074804d025204540778bc901da2efc07883b1012a2f6a078c6150c2e00740f885d90f6903be074861701e203bc0638bbc822b03a47e7861717462e940638870809b0034027861504e2013426d8be0809b0034027802b0ae61ebc0c3823902ad005600681a5009e08b430a8613009a038400a8140809b00340278615009a04840b181151755058e32c86150c260ebc1db82390ff2146c38c81f6824300340d2804f045a184c0a08289092a2f8402d8baa809b17ec027800d025206941168613009a04840a08289023a3d0c5f04141908620a43668640824317ec027800d02520244090412986420c5c7bb4121801a013c30a8bd5022b0a2400ac23901a50036027822d0c2a00340cd8015064248145e7809917bd00560158589003a17642e7804f002a1dcc30a800d033617dc2fa861317c2303c604851b03a63ccc3bb86e5022a15fc6038b4d07262eaa08ac04f0c2a00340cd861317c2146c231877303a600ac1c48475181a198c601831705b22f5435b850f041903f60de807e81f30e0c5f0402b8056185430983b70b25018628d8bc2805700ac027c00d0bee086411d402b8bee00ac8fe87728057184c07c8615001a066c11b86170056210c28d8ba717c23f5c5e780f1200900ae0068615033608b40158ba7012a2f7a015c00d005603e407e86150c2e074c027806120ca25ea030c04f01f2097c01585f50bf60454090827f00fe0b8418b80608243003430a825f046e00ac2fa85fb0c263f5c189828701ca01845e885d90b2611e42468bf505562fda030c00d0c2a034c30d81f7060606f4030816d0ed6138c0d586b70d8a050438289590f7e0b4a030c1bd03561b1c38f86590c2a184c2ec859300c20e345958381012a0e1460b4115801a08dc08a404f801a08dc027811597563f5c2ec8bbb1749013e006861501f2034c30b87950c3600ac2fa85fb02420c4c14380e5009e185400681f70fda26045958d71022a2722090c6150bea17ec13f828300fe0b2423e81bd0ed6301c2b389d281fb184c30a819b0c2e0a5c5d58be100fe146c0eb80d3037a02ac4e18daf130103e630a8613019312542c9402b801a00ac7ee821b0c2a185c0db81b31fbe002400c80f9092a032407e8ba71756034c1388fd7174621c45d240fd891a125410d800d0c2e03f400186410eee1b942e7812902ae0e8c09041578c2a09c413c847917c2303c6018c0d0cc6074a090c45709c60482094c617000618542fd865b1b52307c1a1878a8243185c0088615041a0d1410f80ef01e22ef207ec00d0c2a184c28d884303622f845e180f101da0c841388bc881f31854309859280572e7407c401d8056161c00e40bb8c1a16a4835401d803a246a03cc565097500760948079005622042c689190a6e055c0c38e6d005604842c689190b4e007448a802b01fa192c488401d894a230c015858d1232169c0ab812104c603f414f833d04720b1444881870a6e1834310888102c62c0c00e80bb04823a6437e80210dd21b8c0e587590d3a19ac0b8843c82c700ac2c680fd02420a7c638833d1232137c48985370c4201e421b81d911d9) (ReplayFast.packedGroup 6 0x3c1404d90d8854f0a0c32087770a9604ec140860b1cf21cb47f2834f030e191c048831d02c2008c3e08eff101603645e042838a96022424282830502152c14582b90b5222bc415904b114504ae299848708860dcc095428d86aa126400e428b85720cea140c4910502122c09d88ae8507152c1a1428188a6182c32087770502008c0c38ae905062194143ce350e590a0e01181871f3e4834456428184fe19043bb873100920244873848d003909fe09d82710c821e0438a877f0e9a0544454427d8b4e1bda13dc003012219043bc860b0fba0cec5b69009099648844db427992a215ac4a24277827226bc32640c98c720322138c13b116504862c4812084d715b40484265a4122342129c3530039036e18880db1195093e0248090830b13740c242478002053a11bce5b1cae12a46dd400d801a0afa10ac00d04290886006925a843f003413d421b801a0a0210cc00d199907ce0068f0e83e30034419419d801a06720f4c00d1a590796006912083c3003442e41df801a394a0ecc00d1725075e006924083a300343f441cf801a46da0e2c00d0ba506f600681ce836b00348e141b3801a4722058c00d016106c6006919e808b003402241ab801a438a0d1c00d1a2d06560068b84831f003474e418b801a3c220afc00d02bd06160068d1482ff00346934177801a05fa0b8c00d063d03de00680f682db00340bb4163801a14820a7c00d0cbd05060068608826723c405e88be822b1ddc372820c820f336c34940ff8c0e01f401b849a81bf308c28181db068e07446b540a589b20242045c12100ca03fc090858101be459477a8cb50c7204cc00180a51b4202440c3801d008e062c31d877d1e6e1ddc372877918aa182c083838701160d9421d8abb13e6294c0d481c503860e440f986af19f5022e09080a501be36840488581031618ec29d837d0115041e4658fd511c1022e07f81210b02037c8b28ef5196a18e409980a51b42024400e8047031618ec3bf874d0eea39ec498903119663e8c2d7838f072a21dc7aa8f570066022c61540ff8242160406f9165026602946d08091030e0074023818b0c761ddc39886e50f4224c408a800302c5037e00e8121008e04cc2c08003031618ec3bb87310dca0d3c06f80910f4224c407f8141020e053c0b1caa11faa2b9a0a7c12102660074023853b0b02062c31d834f01be1ddc39880910f4224c407f8141020e1c5c2f88d35118d050600181151459041e0c688c681ff024400181152251037e09080a50266000c1f440a5824204cc0078265001a0484007853b242618e40998047003a16040328ef5196a029403184e1046a055c7aa8f09006603fa052c00d02421604007853b0266019477a8cb50c723fac06f8047003a112405290b5094605dc30482530282120c08381010d52022c5a44141801a484c00e84ff00b221dc79682a909623c3c07b80ff85263c1a052c1210b02003c09980651dea32d431c8feb003a011c0a08f550066128c07f85cd0b9e029207fc121003a011c007806502823d5401985811dea32d479683cb01fe10cc78340ff82423cb41e58639001e01940a086010a760a4c347814f22c217744068b5906260c6c07f414f86d604820a0c1210266011c31c84a3024246642e785cd0b02003c0328ef5196a3fac00e80a5164a04840078065233217342e78feb0ea10296052880915a504ce0908639003a04cc2c0853b025e3bd470a8cb5029e05046fc8d9c8283158477a853b1016018c7aa80330282055e2e6923d1e59053e09081330a7604bc2b08639008e122c31f8764828337fc783413380ca0482094c37d11290486055806082372a249278a20821b16dc295406180c200ac471406183d2018408680ab07c204843bb86e51aee0984471410d890a0074055810d012225141f080ab12a2045620f8cb2821b018408681150092046a090cf331771046e05583e112a2046c3ba8f32823723dc471876912a1045622184d700461c0c1de4061822a02ac08d83e100c2048402488f7183a2542090c4e300c20454055811b07c201243db88f70b2a254208ac3e10156122c2488951022a0244272863902da16bc07883b91be6164a08dc1f7021b07a408680ab032904560558944821b0434055894507c202ac4a88f330efe1d343ba8e7b058a238c08a8acd0121045600684d91e1d04360068691058a02ac1f0801d0bd2197c7e484dd0122254430d893321ae249a07cc94501e32544664893281df3c1c00e40c18c8a18440994091812203bc4a0409386ae0072048c00d01f203043208777012603c400189430c8a0244285881d127a24bc857863d1162248c26e8e53064623ca049c091021a03c4769809314de000c4a180910c820cec3ba87810b52169c73d871513d22a2c346842f09ba02cc52e91091f7a40aa087c7810e2a0a9a086c047154903e6023809081e3121404840ef891e024649d80c101de20ec0a78091112e024c0b08591003a015402f8cea81df125c04840c181262412048c093120a24ec4a080c10126232407880ef11e6022412480f9002218dc086892f1162412c16181db1716140c0488f3d10763b5c20786c11a96304424184951ea5043609d893c81f303bc49e813b000a22c2078c0c111e614ec46480f1025e061c764908911bd03c6497822312863ccc3bf874d0f021c540a840c19192)) (q (ReplayFast.packedGroup 6 0x455c2da91d10d1a01dc05a401b801a006c1258249002f0c548ab85b50d1a4514798400d81560e9c2a091fd0b6a0314006830f04e500362c086410eee1b9400d8249015616d400b8091018a0264126824b23a200ec1dc823d0c0e1dd473d802f001a08e40408259156e29cc53084e52055020601780b9171203c2006c0ab0036093412591d10076031403585b5047a19043bb86e50b020204000800c8103195c0408216818b02ac2da80170122006c126824b23a200ec1dc83bb22ae15048fe8249047a181c32087751cf61ddc37286350b02022410681b5228a43b407c86b10caa195c06240f9805e28f485b8ab6818b00bc07b80c506d203e2062c02f080a03fc07c40b58046098c0fd923d0bb902ae00d823d0c821ddc3728581004602060178187016901de0f882010045006e00d8541034602447378635028210d4320858100061dd473d87770e7a00bc13c401b80ee0c5403b85410b0239bc0d18635028210d40558099016e0e9c2a091fd0c6a050404081dd035e006c21f8107068102de26e85b50d1a10bc79883e302e208ea055c5410122000c3208581005e1c5c4a840778a82068c7378635028210d403b80ab0b02000c04886410a8209ec3af871710e502ae03b8541034602447378003035618d40a084350c821dd473d87770e7a1b942c0802f0ade2544011856b069901de2a081a3035618d40a080770ade0d74011881123a21a34791834880ef15040d18635028216042a081f723a21a3405b8348803715042e381af1ab1001e00c8007003601da04cc02f1289022604c8089018a14ec055808b2112045a04cc58f018902260628065015604cc12780891e6632cc3bf874d01323e8a099c0890a161bd44438189112502ae017889b111204cc32087770dca223474c8187015504ce2c788890112223408b8ce31e66061c007808b112a1ec429d916506c20df41af81950121045e00188a081bf138c068cfc10121022604480c5805e226a055c0d1001d02362c7808a8113011c44c402f8156037c055808d027619043bb8133030e1b9401780c515123a640448b0a818b2ba43208777005e182c2d3920d050d023609d86410eee1d540998187000600bc13e808d029a2a52046c6410eee031409981870eaa04ec13e81490d1a1dd473d86fb005e05340448a590736045c2ab843105bd0226044854b05860924046414d8c821ddc3aa818704fa0224372802f0a963a6412b88ef047a0b0c046c5031e7a07c40464149805e240209dc6410eee1d540998187018a00bc09d827d120200bc09981870c821ddc3aa813b04fa1e0438a877f0e9a0544492413b8c821ddc099818715d200bc4988553124104ce0178022818b00bc231868f01120b1432087770dca00bc2a58187026603142d3813b03d209ea09dc6410eee1b940c38133018a2ba42a98930818b00bc54480c51d322c2a099c187005e19043bb8133003a04ec1ac80c5118a19043bb86e5005e3a64477413b8eaa40942ab855b0a6e169c2c48a908267022416286410eee1cc43728755005e118c0c381f3018a131c09d85571f3a04ca09dc2a51d32392a099c755204a156c2d38a888253137c8b8816e81bf0014044402f811202ac002802e8137308c5c581db068e037c3608f53078216e42128418805f00bc044854b0c7204ec008802f003a000c04d86410eee1cf439886e50112152c31c859323a215041dc83c70122439c498893902660644094413b862a164a017c495005d04ce49882570be208f425787b3023e3cf40fe402f890e000c04d86410eea39ec3bb86e5011210b409d8133018a053411c8519012216bc0a48d97005e064481888a08293000c32087751cf6143481881848267000c04d80ab01120524437850d030a046c16482cd0a0604cc418418598b624c20a4c09b015619043bb80890c72365c0c3814903b609247428f3d17161b0414d806b18460b0c02782b3183e304410d41498c821ddc3728f1b11ea4644478413b811204ae26e81cf03be061413441178c821e0438a8f4920c2045a04dc0890136477c014409b815604ac09d80910112001400188cb11a619043c087150c361394659809b0132374c1868902827704ac04484dd03b2077c134412b8112061446582c50c821dd473d82390d1e053431280910d620f8432087770e622a84873849f003a125428640f380b203ca08dc6410eea39ec3b58eef194e16bc135408981120f842a5811b0b5204ec0fb84851ea20a2a08dc54b0706228c04480c50c821ddc3728e99114d045625e8090821f15a40484089822a043c3208777025619242a9811b01120b1c26f819d0a1604ec454840d117504ae04481150a1604ec453410f822a142c09d8089114e0454285813b000622ec32081150a1604ec08788a8822b04540958089058e0762095c6410eee1b943aa8023030e2ba408d85a70aaa156c2f7835904ae0a3471a905b13cd046e0558023030e2ba432087770dca1d54044854b023615547da85ef04ae2794548905b0c6a3adc2158e34823716a45038864822b152c04481150c8102262a58283050204ec044811b0c9e052208dc01109a21324048828f025622b2044c54b05020a0c055813b054e09c404480910b4e19043bb8049004609fc08d86370855022618e86410f021c543bf874d01123e8c50a82a910a909c614182708553) (q (ReplayFast.packedGroup 6 0x314038802501ea03a204ec09d01aa081c0b4814503120374059803503b6455c0a480d5040e0b0c107822d18ca027400882c9017e05a400882e7001d035604e814501a903ce20e801c81ab02740ed80b300ca03740b4818901a90376322802881ab05a48ab81490a6e061c26740bf9d12031204ec0dd03b60b0c01a858f0fc6027406a80bf05d603cc1a3409d858603742c787e303b61b0404e8035025a181c300860504920944054859f0e2601141158d01027f0a4c092412d8586163c0248c1f025a0af206ec0dd00ca05a206ec01d009202440ed803522ae052429b80dd001e04bc0c385570eb61cdc873412f81aa026c05f40dd86ae003a059c0dd0d1a02cc0ed8db881bb0b0c0f8809117221a340598047013a00d40a7808305d6050c09f81470526054c097823706ee03741d68124825f12340974153858607c434680b3008e0f3c1318438829f054c161868d03be0e940a74153808e0b0c17881530fc62cfa0a9c62f22f1053e01a82c303e21a3405980470dbe1ea421c411985f20bdc34085c10bb9027604e8139006a057204ec09d0002058a04ec0350272027434682fd0a4e00040de409d8d1a149c0c7403584721a3c08c85dd013a00d43cd4119858a057c01a809d04721a3c0a78119006a3184872809d0b2631648e84119823200e401a82c50472027434781a70016339c901814f8f36177208cc03507a2016c00e809d02d20b1408c835702e5016e02d83be823300d404e82c50d1e053c08c83f115a1046634782c50472084c0ce809d04720b14109868f029e13640a98169053e10943b98175023202d20bacdb316ba206208cc1cb01220a2408c817b065a0b2416c850901b60e5c272802882a700e401a84a2807300141628b91006a0b1411c809d0d1e00e42ee85930ae2053c16281750916010600e829708ce3c1a01cc239006a0b143478331096a00e4112818a80733be43128432806b010401c81d5030a16241628239006a42ac0a98d1b099a121c06380a3037602d201ac03903aa0614041829f058a0bfc01a8495052d0106020829f05c9061614f83aa808302742c482c503e6131c0c381850d1e08e401c82030082068c0a481db032a05a20d1c42d033b07b42ee4195822e14dc73681898b4e02aa0c2c039040602746734039858a07cc14f8239013a084c1078db100720fc43d48c5e82e707cc05584df001d05be02381688007000c13240db8006036a0b4c003129d055e001869682a3000c14241138006044a092c00302490536001884280f7000c03d403f800600fa0a4c00312a50506001851a8277000c55f413380064282097c003148504860018b7e8237000c789411780061b5a085c0030a2d041e00182548147000c05140ff8006427a07cc00320f903c60018b6e81d3000c56f40e180062892064c003152503160018b38816b000c44f40ab800624aa04cc0031291025600188b8811b000c53b408b80062992044c00314a102060018ae480fb000c4e74077800628aa038c00316f5018e0018b8680c3000c506403b80062b22019c003121900be00188fa8057000c4d140298006255a012c0031379008e00188d08043000c473400f800624da006c2490281000e010802f001e008c030848711c600ac0018951001a00043f18089129a0cf401d4023801e00cc0178641000a1ddc37280250052008c0c3825d092a35da014c00f000a00bc03b8d770c821ddc3988005000600bc0148091093e24ca019c02f119a0086032800f805e008446680210066003c8b2853b001a0d3c0978223210e1ddc398807115421e840314071804200cc0e6808b2426003c8b2835f0a760d8403e8047001a088c84388cb044614ec1f486370122050421a8716806700844518021008e232c046853b001a05cc1118639006601c4091824911a605a408d40718b1e0084111800d008e421c3ba8e7b1196234c72283c70122003429d8639206232cc2d7841b23323d5c4068d2f13964582019c0210446011c83988d307ca30fa010c089004200cc038818d010200bc6bb8cd28103008403bc00d019101c6010802f116900ce0108487004b18e40068592804300940448021031a14ec1118047006619043bb86e504ae101c2f883e901221c5c0fe40338046484c01282350112008429d808d0c82068c0858776804b0224010818d0a76003431c860b004a023432082490eee1e043bc86e50e2a095c2f585f10446011c03b802302e600cc0088071034601d404882c9219a24b438b8b3480ef011c1118021011a0924012853b0092024484486410f021c543bf874d00ee243c49c8151129501de044818d0c821ddc37282570be209743c087150efa3cdc38b8907030a08bc866863701c2402c89640338bc20232012c025011900860108033011a048c577809500660f8432080470a7622ec45988af06fa018e1f480908067011c010853b04460234019812f1dea0252019c8af001a421c3c087150efe1d3445481511165008601181870a76003477a8223210e1ddc372873104ae097411e8245048601dc06c80e90b1e007419f8cb50102024403181571eaa008401981e50a2a1e3445783510f41020629d81a3011501de0c3800d0446421c3bb86e504ae08f429d858f1832022a01dc02f11c6479447b401b89ba075a006c00d0b020482006c58100360ab400d800d0b02) (ReplayFast.packedGroup 6 0x3e5c2c0803d0ac200c405682970aba079423f8479015e02c408780e700fe020c872807b0786032c07980aa806345cc14b8115024a119c6458171036e00c201ec58100ca121c24480371f2e12140028441091611b414b865d007a01a4035807100da0102038cf2500e101ae0028489090e00dc2428f9700ca1604245844108da00f4034865d052e009423a847b0f4e06c403f807b00d6029c038c1e1024901ae06a8297029a01ac036cfbb22c901ae6b28f6500e6139440a807080d3020c8728fcf008214f41c5403d806e1104236848b1f2e12142438489000a11f401e90e51f9e010201ec06501ce38548b24037891600dc01e8065239500de235916480633ff405a40138532058401f8de280130504755400580d61634004806b0c6e0014220806902da0662004c06b06da459403580050012004c34781230016110483780d509be14ec734880101123c8a009c06b00261214245814d01c600c401e803702c200fc07a806d083602cc14d813b00aa31aa036c03f02c20db42c0829b1bba378c635806d0242377a071c0e300d5004e035801301c73e5c242848b01ea0014024803f004a038c04a80ab013200a42d587571bcd038e05580f30131004e03580051b3a004c07185391c2a158a071cd9d0916038a07ac58f00d7122403584df000a041c0b48023012a02ac0c980d50c8e131c07a810880d7122407c8005088201ac04a40f980460014220800d0a6a03e405c809502d216a46d140f9888212242368169189a0d3c01280f90b520124035800d0a6a008c0c985590eb21f5c014406b8092008c012811700d503e62448005012903d624380668123030c04880f501f230ca065c12d1cc5006600480190195031606281d6828f16a40b74143892212140a1414584c620020a1c48f014504be17d802081d7366c0758de2825b39942548dbe825300e4013411582c20a6423581248213183420540e182d2064401140c9819203840388645052901de08180a51cd2042408a80192379018e061858d029214ec012800d00ca163c094818b01aa029405a8c55025a45940c38023009204bc055825300c6020403b8645073104be024802103523f545f98ed1012a0b74055412d8ac204b404a818d004504b6024802103522f7404a8023216202ac76882dc825331542c6814902520a4c0f780208253163405a400d8c6e0032093c6450f0e1cec16b8ccb0c420ee48e8814882170294081810a803b107c00e41218722007208dc393003904661ca801c80a3014400e405380a6007202ac0550039043625284e0812312fc048410b89820242084c4c30121040e1e3809081ff049c04840fb896e024207cc4fb012103d627f809081ab135c04840c589aa0242061c449012102fe0e48034811b0234788408b8cba022a059c4df22b5029e1d0826c813b31c401a409b818e1f32046c227043d022e32a83a4811301940b5407d84c20322035cf2b02d101260358485009101ae08580491ea2046a024c04901fe03e400883671b41012607c80ff009205a407c801101fe193c01780b5004606445628d7480870094014402b892e3c92012ca67004a2af407d802b0b1a01ac03e806b157a233c55e802507c201ac48588b701f62af4012804307c24464164802b0b1a01ac044924f0e1e08bc1858497237102265788a3916960dc4559407d8122191c22a896b13a60a544c1406b8b6e00ac2c6802507061a0401586270cea11d401580250b1a066c55e80430d66190c3dc402ba2322af402183e11e2200aa033c3550039010e01282f30c6216dc0f582331c7a04340c181470822021a01dc5a9012900963408247004a07ac19c8144804b18c40f3802480570a4c0154025808600943138abd0d02164477480890452022c01d846f0cea0424367806b003a163432185cd1f9e019c783406b804a189c021868101122af42c88ee9011600ec23786750896007403e858d00020a4402f806b0b9a069c783408b84420e2a01dc0250c4e1634340837f007600043f18275028900ee012862700860224114848301161a0455e803b0b2200742c680fb0c8601ac171819b19fa3c945a48ffd0d3e1164414408b804a164403e80430c4e163455e868106de0e741bf8e3d142e01ac1f381188113125c012407d89120092035c04305a20092033c19b003a335c35c8d7b01a60ac2027c0c7055e3572021c1030ee500ee0bb81b8804b2af43408025235a3c446e04025804a00d41498abd0057055c03f40258c5e07ac2db8223004a2af40868e3d028e164c21682e3043a3f2c19a8196804b2af40a4802b01920094074803b03de0a4c01a80e121621ba43ac87ad044605a201dcabd1d4100ae1118abd029205a462685a70056050401a8043016a0644044808b011a1924378402b82d2169c55e8149214e05a42d38abd029214dc07d802b1196022c2688878805705a40158cbf007500ae0b485a7157a052429b85550eb203ec03e802b09a21f4a01dce990075010e07d80f8803f02740ed80b3006a030c00f804300ca009a021c0350186455c0a48049090e0484097818700ca05a429b80ff1cd9007e04e81db058600d405f8625090e137c360812f01360554032804f003e082c39c86070085007e161804f00ce01ac1f7801f0252029c26940bf813a00140ed9157029200d41498f1100fe054403281690b4e)))) (q (q (ReplayFast.packedGroup 6 0x15340db4019800a0094001858d0b0e2064014802b03361764193802f1ffa44c440b817d0032218c10a811d01a6009a017c0050b1a20640cd8003092e031c1578d18805700ac0024029800a00ac00280030b1a206478581a1070643f200cc0030031009e7028e03024231ea011c0551875008600285870b1a1a2c7dd819b18ae328c11c903a802b125c0024009800a123c4658591001203cc46280150042008c05281f28047009444488d30006231c0028591091e232c04987a10e6a1cc43ac874900ae3e8c451814b1d3d008600280150b1a00940048179091e000c00884970b220004402801d0b0e026c0108055023225644c185a9103d00860cd8003018e30ec2758c7a802b1a8400240139876046c6af4009911200142c6802502f2164402a800908f211f423986430b0e005400d8ca91956004c2e68ab7156632b43318159011a328200dc005092e124a009c00500120394321858d092e164424780031952176400d8ca319ae004c3c88c3b07e60fd43f08267011e13da00dc005092e1644247800305be024c21287f5011e021a00ac0050b0e190c2c681790b220154004847d092e18a40018105016232a42ec85cd1ffa05643c88ab3153a024c6514009800a05e424788cb0042190c00284970006031c0048d7b1e4a001407581c68013001424b8003018e16442478c8b1d66206c7b28433004a16346db87630012066c6b2801b00290086002849702f2164400e82c50006031c02d8db310323d9409c81e0803f1644002401d8c86001200dc4e503a5005e6508e01038238da009c1e30009003e481826f107100160018004801302940484005804602d40048035000a063404a4005801e002401a80050022004c0fa802e801f02d402380e1001e008c009804702d2050c12e86e90eb23b6c0a485890092024c2bd4009806600240118095004a00a4002802080130094004811700460124009802f014200a2009c017002616ac04a4013802602aa00bc01300ca06240b44013804a00a400f80230482005c14e801b02d2193c009801d0292455c8e881cb0772040c06d82a109ca1bfc38087410f3e37542554013803e004c01a82cd006500763108013006a005c00f801d004e3b743cf8715006603341834027823e138c08584e501310076310801f0046090400b82a30e021e7c04c84f301be3b7200bc01f053a007409583250c66455c00b81dd016e06ca00fc01b02d216a400f800500c1007e01a8009005d007600e80350027006c009401d803605a42d480950002076424a811280370194002801b008600142c78047001e026400e801e804300bc0fc80b4803714ec00d401f8a76193c272843717323b7c1dc834f1c8a158a00dc0c300ed005663d8d8701da34f2004c01f18ee019416181db0a0615145978e41057616e4303860104a20054004801b026a04f407f81450d82011409f401b965e31dc02c40098b72076c161820f033e3a140e2800901f5005600f85031c8200540cf8f44802b000c054400980de002c400400580460024013804702d2001400d80210076009400a4005804e011c01280090046041c0028021002b012401980c1005100160138047020e05a400480230006050c0628647002a03a4078807d086e1ba43718759040a00140a44015808e0254323810702d201240018193006217bc11f8015010100c60b4819302860124001825b001d009e0188027000600dc083818b021a1604031403780460094004802101ba00da018c0230012009c0108031058207cc0528647006f012404a8111016900c60118009004202542d481690b0202d40a4818d216206a43748f370462070a013c00900420094011823f012a00cc01482cf15fe02d2004c123004600240138003006209743758737001e00dc2c0916503fe018a01bc00300460024013800f009200c412e86eb0e6e157c006843508b900c60118095031a02d2013c611009205a40a0825d0dd23b443ac9019002700ec0b440098046012404a802500521914004829502d100260118003008e02641248095006602d4012802900120b2403a81a5045e06340518611009214ec909800d0186139400781270b5602ac2c081c30292361469486c90c423e8402640098c8a18440248aff20d6433405d85e50b56051c38681690156026473d83db01a2040c27185fe800b16242c081690282024c2ad40038912002401a8489091612140048001000600c4243800505320584013803f09be3c9c07b8c6b0026046c08c8ddf1bba11f408a40098062066c001c48b000600dc20d8009091200c42438593006a1b4461a85b503021462004d0970011000e2448005053212140b0803f1b861224018800302d100de244803d00d2137c01c803102d20014217848b02c20a6401f8dc301ee000401b403d80d200f40d680b9091200c40248169004a00d484b8095022e16a41848022807b00c4244804900d200e40b4834f07ce009401a9097022e47440a4803b103d00262448031025200940208169090e0124004806701910026024868f004a05a40048647022e03540bf4039891612240028297091201ac7048039007901ae2448005090a004a034c489006201a40b48487000a02ac04a8067025e008a034c031091204a2020c031091204a4083403d891200c40a040378266008a018c48b000a12242438037090a) (ReplayFast.packedGroup 4 0xba2002c54d000900c60048e54804f00249184021992e001200cc00902c1004e0028009091e13ba004c0050c8600140048021002a000c063859100be30ec00980551129004e002868b0b22002401080150006031c017882910fe004c0e380190582082403c885e801300140018015055e00842c8802502860044017885b013600240198027080622bc162881900b600c46d98eb30f22098c09c838b03c203ba019c58d000900860028591000a012c010402380be008a010c005006600540018025013600bc0048035017a216c2c680270126100c41582c500621e440104035800a1a2c00a8003018e00bc02f8c3b0026071c00c82c104120ca403f81bf1a9d004e0028003002a031c017805f187618a408c80131aba11c468383df010a34f410c80fc806700142c880050b1a00cc00a8003055e031c0cd8d18806700142c680150006031c15782c51032016c11c8db30fb231c405f8c3b0272022c75981e104ee358c3c88119009d00c61bc802f8b0e0012015c093065500a62478004804f001400184971aed006600280190006009c22f8497018e0abc41480511875009e00280190a5a009401382c50b9a161c6d9809d0272022c5a781e106020404197859c804f00142c680050032066c24b80050a5a056c645805f0b0e176409b81391ffa)) (q (ReplayFast.packedGroup 3 0x31ec34c85d91ffa3f7c3b383828003001c0088015003e017c019801f01de31ec2ec8383000207443a740078012001c0198011002a007c00186b91dfa1e4461d8c7b09d6005435c8c3b000600cc00f879118f633141a58001004238a400c886308f21f1a008c011003e014a008c0150006009a007c01500120f5466040058012021401a80048013000c0198015003e00bc0148027004a002442d84e9001e06a403f80371e221eac3d280168013009c06380110026008c0188009005620b2013c0c700320abc0138d2a806f3da435e8743169a033c10880d8801f143427482cf006d0026004800e806f002409840358012) (q (ReplayFast.packedGroup 2 0x5400f80090066001c000847d08e20cbc0068003001e0014004825f066e0e2c005833300ba328c6298c3b005a027c06b86ab0d2a05940b3807f1fbe323a007cc7b000a1e72001c263000a0e2a000c0070022005400f80011f7603bc2ec800f192a025c6354001800e00cc008801f0006000400d8ca301de) (ReplayFast.packedGroup 0 0x3a0094014802f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31668 : (runProg 6 (evenMask 217) (s31668,get4 s31668 0) p31668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h8 h14 h28 h30 h64 h78 h84 h90 h107 h108 h116 h117 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31668 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4306 u90 90),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1107,Z5221,Z1107,Z1107⟩,⟨(R Z1974 u118 118),Z6514,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2957 121),(R Z7522 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4867,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,(R Z5356 u90 90),Z1390,Z1390⟩,⟨(R u107 Z2230 107),Z6807,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u108 Z579 108),(R (R Z4980 u14 14) u78 78),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1605,Z5519,Z1605,Z1605⟩,⟨Z2441,Z6976,Z2441,Z2441⟩,Z3596⟩,⟨⟨(R u65 Z854 65),(R (R Z5082 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),Z5768,(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7197,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3864⟩⟩,⟨⟨⟨Z35,Z4666,Z35,Z35⟩,⟨(R u71 Z1167 71),Z5258,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,Z6718,Z2057,Z2057⟩,⟨(R u57 Z3029 57),(R Z7590 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1469 u30 30),(R Z5381 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2286 108),(R Z6839 u28 28),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3337⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R (R Z5002 u14 14) u78 78),(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨Z1649,Z5566,Z1649,Z1649⟩,⟨Z2488,Z7054,Z2488,Z2488⟩,Z3656⟩,⟨⟨(R Z915 u90 90),(R Z5109 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1851,Z5958,Z1851,Z1851⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7266,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4746 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1242 57),(R Z5314 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6741,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7699,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4939 u14 14) u78 78) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u126 Z1530 126),Z5420,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2345 u125 125),Z6863,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3500⟩,⟨⟨(R u71 Z746 71),(R (R Z5034 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5616,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7090,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3739⟩,⟨⟨Z982,(R Z5150 u84 84),Z982,Z982⟩,⟨(R u117 Z1900 117),Z6111,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2860 120),Z7364,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4076 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4812,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,(R Z5334 u90 90),Z1358,Z1358⟩,⟨Z2161,Z6773,Z2161,Z2161⟩,⟨Z3211,(R Z7753 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4959 u14 14) u78 78),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1585,Z5463,Z1585,Z1585⟩,⟨(R Z2396 u78 78),Z6918,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3534⟩,⟨⟨(R (R Z810 u72 72) u78 78),(R Z5061 u84 84),(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1746,Z5686,Z1746,Z1746⟩,⟨(R u116 Z2602 116),(R Z7131 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3813⟩,⟨⟨(R u117 Z1067 117),(R Z5195 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1943,(R Z6362 u28 28),Z1943,Z1943⟩,⟨(R u57 Z2939 57),(R Z7447 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z5227,Z1114,Z1114⟩,⟨(R u71 Z2010 71),(R Z6550 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7526 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u8 (R u7 Z335 7) 8),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1426,(R Z5363 u90 90),Z1426,Z1426⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6812,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,(R u126 Z3302 126)⟩,⟨⟨Z583,(R (R Z4985 u14 14) u78 78),Z583,Z583⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5531,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z6992 u28 28),Z2451,Z2451⟩,Z3612⟩,⟨⟨Z865,(R Z5088 u84 84),Z865,Z865⟩,⟨(R u107 Z1808 107),Z5817,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7209,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1174 71),Z5271,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2064 120),Z6723,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7605,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4924 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1478,(R Z5396 u90 90),Z1478,Z1478⟩,⟨Z2310,(R Z6843 u28 28),Z2310,Z2310⟩,Z3422⟩,⟨⟨Z644,(R (R Z5007 u14 14) u78 78),Z644,Z644⟩,⟨Z1654,Z5588,Z1654,Z1654⟩,⟨Z2495,Z7071,Z2495,Z2495⟩,Z3668⟩,⟨⟨Z926,(R Z5120 u84 84),Z926,Z926⟩,⟨Z1857,Z5986,Z1857,Z1857⟩,⟨(R u62 Z2790 62),Z7293,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4752 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5319 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6748,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7713,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z4944 u14 14) u78 78) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1553,Z5429,Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6890,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3508⟩,⟨⟨Z754,(R (R Z5040 u14 14) u78 78),Z754,Z754⟩,⟨(R u65 Z1703 65),Z5637,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7097 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3759⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5166 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u117 Z1909 117),Z6174,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2865 117),Z7410,(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R (R Z4084 u14 14) u78 78)⟩⟩,⟨⟨⟨Z247,Z4818,Z247,Z247⟩,⟨(R Z1365 u28 28),(R Z5340 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2175 108),Z6782,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3234 u64 64),Z7769,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z546,(R (R Z4965 u14 14) u78 78),Z546,Z546⟩,⟨Z1590,Z5481,Z1590,Z1590⟩,⟨(R (R (R Z2427 u15 15) u39 39) u43 43),(R Z6936 u28 28),(R (R (R Z2427 u15 15) u39 39) u43 43),(R (R (R Z2427 u15 15) u39 39) u43 43)⟩,Z3568⟩,⟨⟨(R u1 Z821 1),(R Z5067 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1756,Z5707,Z1756,Z1756⟩,⟨Z2633,Z7145,Z2633,Z2633⟩,Z3830⟩,⟨⟨Z1079,(R Z5200 u90 90),Z1079,Z1079⟩,⟨Z1952,Z6383,Z1952,Z1952⟩,⟨(R u57 Z2943 57),Z7463,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4530,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1125 u118 118),Z5237,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),Z6578,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7536,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5368 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6822,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u108 Z587 108),(R (R Z4991 u14 14) u78 78),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1634,Z5540,Z1634,Z1634⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6996 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3616⟩,⟨⟨Z879,(R Z5096 u84 84),Z879,Z879⟩,⟨Z1822,Z5827,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7242,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4737 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1194 8),Z5291,(R u8 Z1194 8),(R u8 Z1194 8)⟩,⟨(R u120 Z2073 120),Z6731,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3057 121),(R Z7633 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4929 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,(R Z5402 u90 90),Z1485,Z1485⟩,⟨Z2323,Z6849,Z2323,Z2323⟩,Z3430⟩,⟨⟨(R Z650 u78 78),(R (R Z5014 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1658,Z5598,Z1658,Z1658⟩,⟨Z2500,Z7075,Z2500,Z2500⟩,Z3708⟩,⟨⟨(R Z964 u84 84),(R Z5128 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6002,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R (R (R (R Z2848 u23 23) u39 39) u53 53) u56 56),Z7309,(R (R (R (R Z2848 u23 23) u39 39) u53 53) u56 56),(R (R (R (R Z2848 u23 23) u39 39) u53 53) u56 56)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4768 u90 90),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u121 Z1280 121),(R Z5325 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6753,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7736 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R (R Z4950 u14 14) u78 78) u90 90),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1566,Z5437,Z1566,Z1566⟩,⟨(R u62 Z2362 62),Z6896,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3517⟩,⟨⟨(R u8 Z778 8),(R (R Z5046 u14 14) u78 78),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1714,Z5653,Z1714,Z1714⟩,⟨Z2579,Z7120,Z2579,Z2579⟩,Z3764⟩,⟨⟨(R (R (R Z1049 u5 5) u23 23) u53 53),(R Z5177 u84 84),(R (R (R Z1049 u5 5) u23 23) u53 53),(R (R (R Z1049 u5 5) u23 23) u53 53)⟩,⟨Z1924,Z6298,Z1924,Z1924⟩,⟨(R u120 Z2912 120),(R Z7434 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩,(R (R Z4096 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4837,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1375,(R Z5345 u90 90),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6786,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3255⟩,⟨⟨Z557,(R (R Z4969 u14 14) u78 78),Z557,Z557⟩,⟨Z1595,Z5494,Z1595,Z1595⟩,⟨Z2431,(R Z6949 u28 28),Z2431,Z2431⟩,Z3574⟩,⟨⟨Z833,(R (R Z5073 u84 84) u90 90),Z833,Z833⟩,⟨Z1760,Z5726,Z1760,Z1760⟩,⟨(R u116 Z2645 116),Z7155,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3840⟩,⟨⟨Z1088,(R Z5206 u90 90),Z1088,Z1088⟩,⟨Z1959,(R Z6411 u28 28),Z1959,Z1959⟩,⟨(R u57 Z2947 57),(R Z7491 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4256 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1158 71),Z5251,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2024,Z6713,Z2024,Z2024⟩,⟨Z3018,Z7582,Z3018,Z3018⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R Z1445 u84 84),(R Z5375 u90 90),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 Z2279 108),Z6831,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3322⟩,⟨⟨(R u108 Z591 108),(R (R Z4996 u14 14) u78 78),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1641,Z5559,Z1641,Z1641⟩,⟨(R u108 Z2481 108),Z7041,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3632⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5104 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5845,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u117 Z2761 117),(R Z7251 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4741 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1223 120),Z5298,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2091 57),Z6737,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,(R Z7689 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z440,(R (R Z4935 u14 14) u78 78),Z440,Z440⟩,⟨(R Z1496 u125 125),(R Z5410 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,Z6857,Z2332,Z2332⟩,Z3445⟩,⟨⟨(R u71 Z739 71),(R (R Z5020 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z5606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z7082,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3715⟩,⟨⟨Z969,(R Z5140 u84 84),Z969,Z969⟩,⟨Z1871,(R Z6062 u28 28),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7347,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R (R Z4064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4799,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5329 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2154,Z6758,Z2154,Z2154⟩,⟨(R u126 Z3205 126),(R Z7743 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z520,(R (R Z4954 u14 14) u78 78),Z520,Z520⟩,⟨Z1581,Z5453,Z1581,Z1581⟩,⟨(R u126 Z2382 126),Z6906,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3524⟩,⟨⟨(R (R Z805 u72 72) u78 78),(R (R Z5057 u84 84) u90 90),(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨Z1729,Z5661,Z1729,Z1729⟩,⟨Z2585,Z7127,Z2585,Z2585⟩,Z3780⟩,⟨⟨(R u117 Z1056 117),(R Z5185 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6322,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7439,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4848,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,(R Z5351 u90 90),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6795,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,(R Z3260 u125 125)⟩,⟨⟨Z574,(R (R Z4974 u14 14) u78 78),Z574,Z574⟩,⟨Z1601,Z5509,Z1601,Z1601⟩,⟨Z2437,(R Z6961 u28 28),Z2437,Z2437⟩,Z3589⟩,⟨⟨(R u65 Z847 65),(R (R Z5077 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1764,Z5746,Z1764,Z1764⟩,⟨Z2651,Z7182,Z2651,Z2651⟩,Z3860⟩,⟨⟨(R Z1102 u30 30),Z5210,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1968,(R Z6494 u28 28),Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z7503,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4348,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z5222,Z1108,Z1108⟩,⟨(R Z1975 u118 118),(R Z6534 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2961 121),(R Z7523 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4887,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R Z5357 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2241 107),(R Z6808 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3293 126)⟩,⟨⟨Z580,(R (R Z4981 u14 14) u78 78),Z580,Z580⟩,⟨Z1606,Z5521,Z1606,Z1606⟩,⟨Z2443,(R Z6982 u28 28),Z2443,Z2443⟩,Z3608⟩,⟨⟨(R u65 Z856 65),(R (R Z5083 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z5777,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u116 Z2694 116),Z7203,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1169 71),Z5261,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,Z6719,Z2058,Z2058⟩,⟨(R u57 Z3031 57),(R Z7591 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u30 30),(R Z5390 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2294 108),(R Z6840 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3339⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R (R Z5004 u14 14) u78 78),(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨Z1650,Z5571,Z1650,Z1650⟩,⟨Z2489,Z7062,Z2489,Z2489⟩,Z3658⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5113 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5962,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7267,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z4749 u14 14) u78 78),Z87,Z87⟩,⟨(R u57 Z1244 57),(R Z5315 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2115 121),Z6742,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7705,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4940 u14 14) u78 78) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u126 Z1535 126),Z5421,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2346 u125 125),Z6864,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3501⟩,⟨⟨(R u71 Z748 71),(R (R Z5035 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5625,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z7092,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3755⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5151 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1902,Z6114,Z1902,Z1902⟩,⟨(R u117 Z2862 117),(R Z7401 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R (R Z4078 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4813,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1360,(R Z5335 u90 90),Z1360,Z1360⟩,⟨(R Z2162 u44 44),Z6779,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3231,(R Z7754 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4960 u14 14) u78 78),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1586,Z5468,Z1586,Z1586⟩,⟨Z2401,Z6921,Z2401,Z2401⟩,Z3563⟩,⟨⟨Z811,(R Z5062 u84 84),Z811,Z811⟩,⟨Z1749,Z5696,Z1749,Z1749⟩,⟨(R Z2611 u118 118),(R Z7132 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3823⟩,⟨⟨Z1070,(R Z5196 u90 90),Z1070,Z1070⟩,⟨Z1945,Z6366,Z1945,Z1945⟩,⟨(R u57 Z2940 57),(R Z7448 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4474,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1116,Z5229,Z1116,Z1116⟩,⟨(R u71 Z2012 71),(R Z6551 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7530 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u8 (R u7 Z336 7) 8),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1427,(R Z5365 u90 90),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6813,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,(R u126 Z3303 126)⟩,⟨⟨Z584,(R (R Z4986 u14 14) u78 78),Z584,Z584⟩,⟨(R (R Z1631 u28 28) u64 64),Z5532,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,(R Z6993 u28 28),Z2454,Z2454⟩,Z3613⟩,⟨⟨Z866,(R Z5089 u84 84),Z866,Z866⟩,⟨Z1814,Z5818,Z1814,Z1814⟩,⟨(R u116 Z2700 116),(R Z7217 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4734 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),Z5275,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,Z6724,Z2067,Z2067⟩,⟨(R u121 Z3048 121),Z7607,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4925 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1479,(R Z5397 u90 90),Z1479,Z1479⟩,⟨Z2316,(R Z6845 u28 28),Z2316,Z2316⟩,Z3424⟩,⟨⟨(R Z646 u78 78),(R (R Z5010 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1655,Z5592,Z1655,Z1655⟩,⟨(R u108 Z2497 108),(R Z7072 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3670⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5121 u84 84),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5990 u28 28),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u62 Z2792 62),(R Z7297 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4756 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5320 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6749,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),(R Z7733 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4945 u14 14) u78 78) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1554,Z5431,Z1554,Z1554⟩,⟨(R u62 Z2354 62),(R Z6891 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3509⟩,⟨⟨Z758,(R (R Z5041 u14 14) u78 78),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5638,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z7100,Z2560,Z2560⟩,Z3760⟩,⟨⟨Z1023,(R Z5171 u84 84),Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R Z6194 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7413 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R (R Z4090 u14 14) u78 78)⟩⟩,⟨⟨⟨Z292,Z4825,Z292,Z292⟩,⟨Z1368,(R Z5341 u90 90),Z1368,Z1368⟩,⟨(R u108 Z2177 108),(R Z6783 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3235 u64 64),Z7771,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z547,(R (R Z4966 u14 14) u78 78),Z547,Z547⟩,⟨Z1591,Z5482,Z1591,Z1591⟩,⟨(R u107 Z2428 107),Z6939,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3569⟩,⟨⟨(R u1 Z823 1),(R Z5068 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z5710,Z1757,Z1757⟩,⟨(R Z2635 u52 52),Z7146,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3833⟩,⟨⟨Z1080,(R Z5201 u90 90),Z1080,Z1080⟩,⟨Z1954,Z6390,Z1954,Z1954⟩,⟨(R u57 Z2944 57),Z7469,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4562,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u118 118),Z5241,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),Z6602,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7552,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5371 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6823,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3317⟩,⟨⟨(R u108 Z588 108),(R (R Z4992 u14 14) u78 78),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1637,Z5544,Z1637,Z1637⟩,⟨(R (R Z2477 u44 44) u64 64),Z7003,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3618⟩,⟨⟨Z882,(R Z5097 u84 84),Z882,Z882⟩,⟨Z1825,Z5831,Z1825,Z1825⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7248 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4738 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1199 8),Z5292,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨(R Z2078 u72 72),Z6733,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7637,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4930 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,(R Z5403 u90 90),Z1487,Z1487⟩,⟨Z2325,Z6850,Z2325,Z2325⟩,Z3434⟩,⟨⟨Z651,(R (R Z5015 u14 14) u78 78),Z651,Z651⟩,⟨Z1659,Z5600,Z1659,Z1659⟩,⟨Z2504,Z7076,Z2504,Z2504⟩,Z3710⟩,⟨⟨(R Z966 u84 84),(R Z5132 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1862 108),Z6006,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R (R (R Z2849 u23 23) u39 39) u53 53) u56 56),Z7314,(R (R (R (R Z2849 u23 23) u39 39) u53 53) u56 56),(R (R (R (R Z2849 u23 23) u39 39) u53 53) u56 56)⟩,(R (R Z4056 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4778,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1282 u90 90),(R Z5326 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2136,(R Z6754 u28 28),Z2136,Z2136⟩,⟨(R u126 Z3200 126),(R Z7738 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z4951 u14 14) u78 78) u90 90),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5441,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u62 Z2365 62),Z6902,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3519⟩,⟨⟨Z790,(R (R Z5049 u14 14) u78 78),Z790,Z790⟩,⟨Z1723,Z5655,Z1723,Z1723⟩,⟨(R Z2581 u52 52),Z7121,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3775⟩,⟨⟨Z1051,(R Z5178 u84 84),Z1051,Z1051⟩,⟨Z1925,Z6306,Z1925,Z1925⟩,⟨(R u120 Z2913 120),Z7436,(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R (R Z4098 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z4843,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1378,(R Z5346 u90 90),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6787,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3257⟩,⟨⟨(R Z567 u28 28),(R (R Z4971 u14 14) u78 78),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨Z1597,Z5498,Z1597,Z1597⟩,⟨(R u107 Z2433 107),Z6950,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3575⟩,⟨⟨(R u65 Z840 65),(R (R Z5074 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z5732,Z1761,Z1761⟩,⟨(R u116 Z2646 116),Z7158,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3854⟩,⟨⟨Z1092,(R Z5207 u90 90),Z1092,Z1092⟩,⟨Z1961,Z6419,Z1961,Z1961⟩,⟨(R u57 Z2948 57),Z7495,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4622,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1161 71),Z5252,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6714,Z2030,Z2030⟩,⟨(R u57 Z3019 57),Z7583,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5376 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2281 108),Z6832,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3323⟩,⟨⟨(R u108 Z592 108),(R (R Z4997 u14 14) u78 78),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1643,Z5560,Z1643,Z1643⟩,⟨Z2482,(R Z7043 u28 28),Z2482,Z2482⟩,Z3642⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5105 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,Z5852,Z1845,Z1845⟩,⟨(R u117 Z2764 117),(R Z7252 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4743 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1229 u72 72) u84 84),Z5301,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u57 Z2093 57),(R Z6738 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7690 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4936 u14 14) u78 78),Z450,Z450⟩,⟨(R Z1497 u125 125),(R Z5411 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2336,Z6858,Z2336,Z2336⟩,Z3446⟩,⟨⟨(R u71 Z740 71),(R (R Z5029 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z5609,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7084,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3733⟩,⟨⟨Z971,(R Z5142 u84 84),Z971,Z971⟩,⟨(R (R Z1893 u5 5) u39 39),Z6082,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7354 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R (R Z4068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4800,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1312 u28 28),(R Z5330 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2157 u44 44),Z6759,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3206 126),(R Z7745 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z522,(R (R Z4955 u14 14) u78 78),Z522,Z522⟩,⟨Z1582,Z5454,Z1582,Z1582⟩,⟨(R u126 Z2386 126),Z6909,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3525⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R Z5058 u84 84),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1734,Z5662,Z1734,Z1734⟩,⟨(R Z2586 u52 52),(R Z7128 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3782⟩,⟨⟨(R u117 Z1058 117),(R Z5192 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1936,Z6330,Z1936,Z1936⟩,⟨(R u120 Z2924 120),(R Z7444 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R (R Z4114 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4857,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1385,(R Z5352 u90 90),Z1385,Z1385⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6796 u28 28),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,(R Z3261 u125 125)⟩,⟨⟨Z575,(R (R Z4977 u14 14) u78 78),Z575,Z575⟩,⟨Z1602,Z5513,Z1602,Z1602⟩,⟨(R u107 Z2438 107),Z6964,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3591⟩,⟨⟨(R u65 Z849 65),(R (R Z5078 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨Z2655,(R Z7192 u28 28),Z2655,Z2655⟩,Z3861⟩,⟨⟨Z1103,Z5211,Z1103,Z1103⟩,⟨(R Z1971 u118 118),(R Z6495 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2953 121),(R Z7512 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4288 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4378,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1110,Z5223,Z1110,Z1110⟩,⟨(R Z1976 u118 118),(R Z6538 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2962 121),(R Z7524 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4892,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,(R Z5361 u90 90),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6810,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u108 Z581 108),(R (R Z4983 u14 14) u78 78),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1614,Z5524,Z1614,Z1614⟩,⟨(R u107 Z2444 107),Z6983,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3610⟩,⟨⟨Z859,(R (R Z5086 u84 84) u90 90),Z859,Z859⟩,⟨(R u107 Z1796 107),Z5778,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2695 116),Z7204,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4676,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),Z5266,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2059 120),Z6720,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3033 57),(R Z7592 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4922 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u30 30),(R Z5391 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z6841 u28 28),Z2295,Z2295⟩,Z3341⟩,⟨⟨Z638,(R (R Z5005 u14 14) u78 78),Z638,Z638⟩,⟨Z1652,Z5576,Z1652,Z1652⟩,⟨(R u108 Z2491 108),Z7068,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3663⟩,⟨⟨Z917,(R Z5114 u84 84),Z917,Z917⟩,⟨(R u108 Z1853 108),Z5970,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7273,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4750 u14 14) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5316 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2117 121),Z6743,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7707,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4941 u14 14) u78 78) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u126 Z1541 126),Z5424,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2347 u125 125),Z6869,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3503⟩,⟨⟨(R u71 Z749 71),(R (R Z5036 u14 14) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5627,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7094,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5156 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u117 Z1903 117),(R Z6130 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2863 117),Z7402,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z4080 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4814,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5338 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2164 108),Z6780,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3232 u64 64),(R Z7760 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4961 u14 14) u78 78),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1588,Z5471,Z1588,Z1588⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,Z3564⟩,⟨⟨(R u1 Z814 1),(R Z5063 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1750,Z5700,Z1750,Z1750⟩,⟨Z2613,(R Z7134 u28 28),Z2613,Z2613⟩,Z3824⟩,⟨⟨Z1076,(R Z5197 u90 90),Z1076,Z1076⟩,⟨Z1950,Z6367,Z1950,Z1950⟩,⟨(R u57 Z2941 57),Z7455,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4490,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,Z5233,Z1119,Z1119⟩,⟨(R u71 Z2013 71),(R Z6558 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7533,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u8 (R u7 Z337 7) 8),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1430,(R Z5366 u90 90),Z1430,Z1430⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6818,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u108 Z585 108),(R (R Z4989 u14 14) u78 78),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5534,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2458,(R Z6994 u28 28),Z2458,Z2458⟩,Z3614⟩,⟨⟨Z875,(R Z5091 u84 84),Z875,Z875⟩,⟨Z1818,Z5822,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7221,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z5276,Z1182,Z1182⟩,⟨(R u120 Z2068 120),Z6725,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3055 121),Z7609,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4926 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1481,(R Z5398 u90 90),Z1481,Z1481⟩,⟨Z2318,(R Z6847 u28 28),Z2318,Z2318⟩,Z3425⟩,⟨⟨(R Z647 u78 78),(R (R Z5011 u14 14) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1656,Z5596,Z1656,Z1656⟩,⟨(R u108 Z2498 108),Z7073,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3672⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5126 u84 84),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u108 Z1859 108),(R Z5991 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2795 u53 53) u56 56),Z7301,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩,Z4030⟩⟩,⟨⟨⟨Z141,(R Z4762 u84 84),Z141,Z141⟩,⟨(R u121 Z1277 121),(R Z5321 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6750,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3182 62),(R Z7734 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z4946 u14 14) u78 78) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1557,Z5433,Z1557,Z1557⟩,⟨(R u62 Z2356 62),Z6893,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3512⟩,⟨⟨(R u8 Z775 8),(R (R Z5042 u14 14) u78 78),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨Z1706,Z5642,Z1706,Z1706⟩,⟨Z2566,Z7102,Z2566,Z2566⟩,Z3762⟩,⟨⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R Z5172 u84 84),(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨(R u117 Z1914 117),(R Z6254 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7417,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4092 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z4827,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1369,(R Z5342 u90 90),Z1369,Z1369⟩,⟨Z2187,Z6784,Z2187,Z2187⟩,⟨Z3246,Z7777,Z3246,Z3246⟩⟩,⟨⟨Z548,(R (R Z4967 u14 14) u78 78),Z548,Z548⟩,⟨Z1592,Z5492,Z1592,Z1592⟩,⟨Z2429,Z6940,Z2429,Z2429⟩,Z3570⟩,⟨⟨(R u1 Z825 1),(R Z5071 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,Z5711,Z1758,Z1758⟩,⟨(R u116 Z2642 116),Z7147,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3835⟩,⟨⟨Z1082,(R Z5202 u90 90),Z1082,Z1082⟩,⟨Z1955,Z6398,Z1955,Z1955⟩,⟨(R u57 Z2945 57),Z7474,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4566,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u118 118),Z5246,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2022 71),Z6610,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7572,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R Z1443 u90 90),(R Z5372 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6829 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3319⟩,⟨⟨Z589,(R (R Z4994 u14 14) u78 78),Z589,Z589⟩,⟨Z1638,Z5545,Z1638,Z1638⟩,⟨(R (R Z2479 u44 44) u64 64),Z7037,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3619⟩,⟨⟨Z897,(R Z5101 u84 84),Z897,Z897⟩,⟨Z1831,Z5837,Z1831,Z1831⟩,⟨(R u117 Z2757 117),(R Z7249 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4739 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 Z1212 120),Z5293,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2083,Z6734,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z7646 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4931 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R Z5406 u90 90),Z1490,Z1490⟩,⟨Z2326,Z6851,Z2326,Z2326⟩,Z3437⟩,⟨⟨(R u71 Z733 71),(R (R Z5016 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5601,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7077,Z2507,Z2507⟩,Z3712⟩,⟨⟨(R Z967 u84 84),(R Z5136 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1863 116),Z6010,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7326,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨Z161,Z4783,Z161,Z161⟩,⟨Z1296,(R Z5327 u90 90),Z1296,Z1296⟩,⟨Z2143,Z6756,Z2143,Z2143⟩,⟨(R u126 Z3202 126),(R Z7741 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z4952 u14 14) u78 78),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5442,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u126 Z2377 126),Z6903,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3521⟩,⟨⟨Z794,(R (R Z5050 u14 14) u78 78),Z794,Z794⟩,⟨Z1724,Z5656,Z1724,Z1724⟩,⟨(R Z2582 u52 52),Z7122,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3776⟩,⟨⟨(R u117 Z1053 117),(R Z5181 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1928,(R Z6310 u28 28),Z1928,Z1928⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7437,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R (R Z4100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4844,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,(R Z5347 u90 90),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6788,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,(R Z3258 u125 125)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4972 u14 14) u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1598,Z5502,Z1598,Z1598⟩,⟨(R u107 Z2434 107),Z6953,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3578⟩,⟨⟨(R u65 Z843 65),(R (R Z5075 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,Z5741,Z1762,Z1762⟩,⟨(R u116 Z2647 116),Z7164,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3858⟩,⟨⟨Z1095,Z5208,Z1095,Z1095⟩,⟨Z1963,Z6430,Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z7501,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4624,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1163 71),Z5253,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,Z6716,Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z7588 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R (R (R Z4916 u14 14) u78 78) u84 84),Z387,Z387⟩,⟨Z1447,(R Z5377 u90 90),Z1447,Z1447⟩,⟨(R u108 Z2283 108),Z6833,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3327⟩,⟨⟨Z593,(R (R Z5000 u14 14) u78 78),Z593,Z593⟩,⟨Z1644,Z5561,Z1644,Z1644⟩,⟨(R u108 Z2485 108),Z7045,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3647⟩,⟨⟨(R Z913 u84 84),(R Z5107 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1847 116),Z5862,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7254 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4744 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,Z5302,Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z6739,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7691 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z456,(R (R (R Z4937 u14 14) u78 78) u90 90),Z456,Z456⟩,⟨(R Z1498 u125 125),(R Z5417 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2342 u125 125),Z6860,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3447⟩,⟨⟨(R u71 Z742 71),(R (R Z5030 u14 14) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z5610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z7085 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3735⟩,⟨⟨Z973,(R Z5146 u84 84),Z973,Z973⟩,⟨(R (R (R Z1894 u5 5) u39 39) u53 53),Z6102,(R (R (R Z1894 u5 5) u39 39) u53 53),(R (R (R Z1894 u5 5) u39 39) u53 53)⟩,⟨(R u120 Z2856 120),(R Z7356 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4072 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4801,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5332 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2159 u44 44),Z6761,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3209 126),(R Z7747 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4956 u14 14) u78 78),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1583,Z5458,Z1583,Z1583⟩,⟨(R u126 Z2388 126),Z6911,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3528⟩,⟨⟨(R (R Z808 u72 72) u78 78),(R Z5059 u84 84),(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨Z1743,Z5670,Z1743,Z1743⟩,⟨(R u116 Z2589 116),(R Z7129 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3783⟩,⟨⟨(R u117 Z1062 117),(R Z5193 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,Z6351,Z1937,Z1937⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7445 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R (R Z4116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4858,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,(R Z5353 u90 90),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6800,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R Z3263 u125 125)⟩,⟨⟨Z577,(R (R Z4978 u14 14) u78 78),Z577,Z577⟩,⟨Z1603,Z5514,Z1603,Z1603⟩,⟨(R u107 Z2439 107),Z6965,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3593⟩,⟨⟨(R u65 Z851 65),(R (R Z5080 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z5762,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨Z2659,Z7194,Z2659,Z2659⟩,Z3862⟩,⟨⟨Z1104,Z5212,Z1104,Z1104⟩,⟨Z1972,Z6502,Z1972,Z1972⟩,⟨(R u121 Z2955 121),Z7513,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4292 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,Z5224,Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R Z6542 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R Z7525 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1393,(R Z5362 u90 90),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6811,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u108 Z582 108),(R (R Z4984 u14 14) u78 78),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5526,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),Z6986,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3611⟩,⟨⟨Z864,(R (R Z5087 u84 84) u90 90),Z864,Z864⟩,⟨(R u107 Z1805 107),Z5788,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7205 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),Z5267,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2062 120),(R Z6721 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3045 121),Z7599,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4923 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1475,(R Z5392 u90 90),Z1475,Z1475⟩,⟨Z2308,(R Z6842 u28 28),Z2308,Z2308⟩,Z3412⟩,⟨⟨Z641,(R (R Z5006 u14 14) u78 78),Z641,Z641⟩,⟨Z1653,Z5586,Z1653,Z1653⟩,⟨(R u108 Z2493 108),Z7069,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3666⟩,⟨⟨Z921,(R Z5117 u84 84),Z921,Z921⟩,⟨(R u116 Z1854 116),Z5974,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2789 62),Z7278,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4751 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5317 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),Z6745,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7709,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z4942 u14 14) u78 78) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5425,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2348,Z6877,Z2348,Z2348⟩,Z3506⟩,⟨⟨(R u71 Z751 71),(R (R Z5037 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5636,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7096,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3757⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5165 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u117 Z1905 117),(R Z6131 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2864 117),Z7405,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R Z4082 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4815,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5339 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2173 108),Z6781,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3233 u64 64),(R Z7762 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z540,(R (R Z4964 u14 14) u78 78),Z540,Z540⟩,⟨Z1589,Z5472,Z1589,Z1589⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),Z6935,(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,Z3566⟩,⟨⟨(R u1 Z817 1),(R Z5066 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1755,Z5701,Z1755,Z1755⟩,⟨Z2632,(R Z7136 u28 28),Z2632,Z2632⟩,Z3825⟩,⟨⟨Z1077,(R Z5198 u90 90),Z1077,Z1077⟩,⟨Z1951,Z6382,Z1951,Z1951⟩,⟨(R u57 Z2942 57),Z7461,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4514,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1124 u118 118),Z5234,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),(R Z6566 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7534,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u8 (R u7 Z338 7) 8),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1439,(R Z5367 u90 90),Z1439,Z1439⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6819 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z586,(R (R Z4990 u14 14) u78 78),Z586,Z586⟩,⟨Z1633,Z5536,Z1633,Z1633⟩,⟨Z2463,(R Z6995 u28 28),Z2463,Z2463⟩,Z3615⟩,⟨⟨Z877,(R Z5095 u84 84),Z877,Z877⟩,⟨Z1819,Z5823,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7227,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4736 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5285,Z1193,Z1193⟩,⟨(R u120 Z2070 120),Z6726,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7613,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4927 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,(R Z5401 u90 90),Z1484,Z1484⟩,⟨Z2320,Z6848,Z2320,Z2320⟩,Z3427⟩,⟨⟨(R Z649 u78 78),(R (R Z5013 u14 14) u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1657,Z5597,Z1657,Z1657⟩,⟨(R u108 Z2499 108),Z7074,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3707⟩,⟨⟨Z961,(R Z5127 u84 84),Z961,Z961⟩,⟨(R u116 Z1860 116),Z5998,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2825,Z7308,Z2825,Z2825⟩,Z4042⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4766 u84 84),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u121 Z1279 121),(R Z5322 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6751,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),(R Z7735 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z493,(R (R (R Z4947 u14 14) u78 78) u90 90),Z493,Z493⟩,⟨Z1560,Z5436,Z1560,Z1560⟩,⟨(R u62 Z2360 62),Z6895,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3515⟩,⟨⟨Z777,(R (R Z5045 u14 14) u78 78),Z777,Z777⟩,⟨Z1712,Z5652,Z1712,Z1712⟩,⟨Z2567,(R Z7118 u28 28),Z2567,Z2567⟩,Z3763⟩,⟨⟨(R (R (R Z1047 u5 5) u23 23) u53 53),(R Z5176 u84 84),(R (R (R Z1047 u5 5) u23 23) u53 53),(R (R (R Z1047 u5 5) u23 23) u53 53)⟩,⟨Z1919,Z6294,Z1919,Z1919⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7428,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4094 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z4828,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1370,(R Z5344 u90 90),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6785,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3254,Z7809,Z3254,Z3254⟩⟩,⟨⟨Z551,(R (R Z4968 u14 14) u78 78),Z551,Z551⟩,⟨Z1594,Z5493,Z1594,Z1594⟩,⟨Z2430,Z6941,Z2430,Z2430⟩,Z3572⟩,⟨⟨(R u1 Z827 1),(R Z5072 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1759,Z5715,Z1759,Z1759⟩,⟨(R u116 Z2643 116),Z7153,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3837⟩,⟨⟨Z1083,(R Z5203 u90 90),Z1083,Z1083⟩,⟨Z1957,(R Z6410 u28 28),Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z7489,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u118 118),Z5247,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2023 71),Z6634,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5374 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6830,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3321⟩,⟨⟨(R u108 Z590 108),(R (R Z4995 u14 14) u78 78),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1640,Z5550,Z1640,Z1640⟩,⟨(R (R Z2480 u44 44) u64 64),Z7038,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3620⟩,⟨⟨Z909,(R Z5102 u84 84),Z909,Z909⟩,⟨(R (R Z1839 u44 44) u52 52),Z5841,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u117 Z2758 117),(R Z7250 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4740 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1217 120),Z5296,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2089 57),Z6735,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7688 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z436,(R (R Z4932 u14 14) u78 78),Z436,Z436⟩,⟨(R Z1495 u125 125),(R Z5407 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2330,Z6856,Z2330,Z2330⟩,Z3439⟩,⟨⟨(R u71 Z736 71),(R (R Z5019 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5602,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),Z7079,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨(R Z968 u84 84),(R Z5138 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6058,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7337,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4793 u90 90),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5328 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2145,Z6757,Z2145,Z2145⟩,⟨(R u126 Z3203 126),(R Z7742 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z4953 u14 14) u78 78),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1580,Z5452,Z1580,Z1580⟩,⟨(R u126 Z2380 126),Z6905,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3522⟩,⟨⟨Z803,(R (R Z5056 u14 14) u78 78),Z803,Z803⟩,⟨Z1726,Z5657,Z1726,Z1726⟩,⟨(R Z2584 u52 52),Z7123,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3778⟩,⟨⟨Z1054,(R Z5182 u84 84),Z1054,Z1054⟩,⟨Z1930,Z6318,Z1930,Z1930⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7438,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R Z4102 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4847,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1381,(R Z5350 u90 90),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6794,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,(R Z3259 u125 125)⟩,⟨⟨Z573,(R (R Z4973 u14 14) u78 78),Z573,Z573⟩,⟨Z1600,Z5508,Z1600,Z1600⟩,⟨Z2435,Z6958,Z2435,Z2435⟩,Z3579⟩,⟨⟨(R u65 Z845 65),(R (R Z5076 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5742,Z1763,Z1763⟩,⟨(R u116 Z2649 116),Z7174,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3859⟩,⟨⟨(R Z1098 u30 30),Z5209,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1965,Z6438,Z1965,Z1965⟩,⟨(R u121 Z2951 121),(R Z7502 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4654,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1165 71),Z5257,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u8 Z2048 8),Z6717,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u57 Z3022 57),(R Z7589 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,(R Z5380 u90 90),Z1461,Z1461⟩,⟨(R u108 Z2285 108),Z6834,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3333⟩,⟨⟨Z599,(R (R Z5001 u14 14) u78 78),Z599,Z599⟩,⟨Z1646,Z5565,Z1646,Z1646⟩,⟨(R u108 Z2487 108),Z7046,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3651⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5108 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u108 Z1849 108),Z5954,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7265,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4745 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),(R Z5313 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),Z6740,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7692 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z460,(R (R (R Z4938 u14 14) u78 78) u90 90),Z460,Z460⟩,⟨(R Z1499 u125 125),Z5419,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2344 u125 125),Z6862,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3477⟩,⟨⟨(R u71 Z745 71),(R (R Z5031 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),Z5612,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z7086,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3737⟩,⟨⟨Z976,(R Z5147 u84 84),Z976,Z976⟩,⟨Z1899,Z6110,Z1899,Z1899⟩,⟨(R u120 Z2859 120),(R Z7357 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4074 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4803,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1341,(R Z5333 u90 90),Z1341,Z1341⟩,⟨(R Z2160 u44 44),Z6764,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7749 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z525,(R (R Z4958 u14 14) u78 78),Z525,Z525⟩,⟨Z1584,Z5462,Z1584,Z1584⟩,⟨(R u126 Z2391 126),Z6912,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3531⟩,⟨⟨(R Z809 u72 72),(R Z5060 u84 84),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1744,Z5671,Z1744,Z1744⟩,⟨(R u116 Z2590 116),(R Z7130 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3789⟩,⟨⟨(R u117 Z1064 117),(R Z5194 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1940,Z6358,Z1940,Z1940⟩,⟨(R u57 Z2938 57),(R Z7446 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4120 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4863,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,(R Z5355 u90 90),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6801,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,(R u126 Z3291 126)⟩,⟨⟨Z578,(R (R Z4979 u14 14) u78 78),Z578,Z578⟩,⟨Z1604,Z5515,Z1604,Z1604⟩,⟨(R u107 Z2440 107),(R Z6972 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3595⟩,⟨⟨(R u65 Z853 65),(R (R Z5081 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5767,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2665,Z7196,Z2665,Z2665⟩,Z3863⟩,⟨⟨Z1105,Z5216,Z1105,Z1105⟩,⟨(R Z1973 u118 118),Z6506,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2956 121),Z7516,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4294 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31668 ok31668)
