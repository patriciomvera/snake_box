import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s10324 : Store4 := (node (node (node (node (node (lf 1204357) (lf 6107619411) (lf 116553870311464) (lf 1204357)) (node (lf 14161240211) (lf 123709958062240) (lf 6711361588) (lf 14161240211)) (node (lf 56628540153895) (lf 17114783975) (lf 7969660047360073564168) (lf 56628540153895)) (node (lf 1564735) (lf 3506559) (lf 7969786154746709934100) (lf 1564735))) (node (node (lf 581639) (lf 48934106488855) (lf 3892740140) (lf 581639)) (node (lf 2214780949) (lf 62129454243941) (lf 7516815412) (lf 2214780949)) (node (lf 10994466657705893576714) (lf 140204310257855) (lf 828752500516749320) (lf 10994466657705893576714)) (node (lf 5033746499) (lf 85765799706652) (lf 7969759134248457289750) (lf 5033746499))) (node (node (lf 1663115) (lf 8120901717) (lf 105557411708972) (lf 1663115)) (node (lf 1286173) (lf 66528037642281) (lf 981890277923356730) (lf 1286173)) (node (lf 16040452263) (lf 3424567) (lf 855758702970912776) (lf 16040452263)) (node (lf 1630279) (lf 5100634152) (lf 765702103586127908) (lf 1630279))) (node (node (lf 3288473613) (lf 69825498701911) (lf 116555749425196) (lf 3288473613)) (node (lf 123705863954589) (lf 2023651) (lf 981901274516242516) (lf 123705863954589)) (node (lf 101717107957911) (lf 3506533) (lf 828744804740546580) (lf 101717107957911)) (node (lf 5302214727) (lf 6711312424) (lf 882806693443436586) (lf 5302214727)))) (node (node (node (lf 1597587) (lf 14698569875) (lf 1035944469373550632) (lf 1597587)) (node (lf 5704687637) (lf 1603338648727339076) (lf 981890277923356724) (lf 5704687637)) (node (lf 26940786663461) (lf 16577781943) (lf 6124994647185017716744) (lf 26940786663461)) (node (lf 140200686117023) (lf 85764860084252) (lf 101165002719252) (lf 140200686117023))) (node (node (lf 1630343) (lf 9076798002144061571270) (lf 116553870114860) (lf 1630343)) (node (lf 5972959255) (lf 66528037642343) (lf 117654455762996) (lf 5972959255)) (node (lf 24741897609229) (lf 140203706269886) (lf 6494001586253917896712) (lf 24741897609229)) (node (lf 13624729795) (lf 85768618278940) (lf 7969876227838769135638) (lf 13624729795))) (node (node (lf 79174300680324) (lf 8120901705) (lf 126450682773548) (lf 79174300680324)) (node (lf 87971467575444) (lf 1958059) (lf 119852807847994) (lf 87971467575444)) (node (lf 62126769446953) (lf 3457353) (lf 999873891047030792) (lf 62126769446953)) (node (lf 963883583311200390) (lf 126450682658856) (lf 792723701350400036) (lf 963883583311200390))) (node (node (lf 1187981) (lf 140202833862875) (lf 126450683117612) (lf 1187981)) (node (lf 123708011454609) (lf 135255098540210) (lf 1117019159478976612) (lf 123708011454609)) (node (lf 136352328261814) (lf 3482023) (lf 6493974571253223391252) (lf 136352328261814)) (node (lf 1958095) (lf 100059450884136) (lf 101166881767472) (lf 1958095)))) (node (node (node (lf 9463472261) (lf 1531272257522401300) (lf 7517012008) (lf 9463472261)) (node (lf 116558232961156) (lf 61029942616103) (lf 5100863540) (lf 116558232961156)) (node (lf 57727649128487) (lf 206716307046488) (lf 7969669054559328321544) (lf 57727649128487)) (node (lf 1581121) (lf 85768618180636) (lf 7969714098252183502870) (lf 1581121))) (node (node (lf 9195012228) (lf 1777753) (lf 126450682724396) (lf 9195012228)) (node (lf 5972860937) (lf 57731273269289) (lf 119854284357684) (lf 5972860937)) (node (lf 4228259887) (lf 3195149) (lf 747672311913824264) (lf 4228259887)) (node (lf 55530505183301) (lf 981870486714007580) (lf 101165808025632) (lf 55530505183301))) (node (node (lf 1433745) (lf 123159866687700) (lf 5100863532) (lf 1433745)) (node (lf 10805829783) (lf 17114718439) (lf 1008922871206674504) (lf 10805829783)) (node (lf 11879694480) (lf 3375445) (lf 828755799320117260) (lf 11879694480)) (node (lf 57729259987013) (lf 3892740136) (lf 882795693897973796) (lf 57729259987013))) (node (node (lf 1319057) (lf 140202833862815) (lf 963870381587218484) (lf 1319057)) (node (lf 29140078370853) (lf 8523800663) (lf 5534689829625983565832) (lf 29140078370853)) (node (lf 483381) (lf 3473785) (lf 6125057704176870785044) (lf 483381)) (node (lf 16040845519) (lf 7516667944) (lf 108864000032838) (lf 16040845519)))) (node (node (node (lf 11074117765) (lf 118761551708308) (lf 1117019159478976552) (lf 11074117765)) (node (lf 963857191810515078) (lf 1108016365720846502) (lf 7516782644) (lf 963857191810515078)) (node (lf 57727112224777) (lf 136905708208312) (lf 7969714090555602108424) (lf 57727112224777)) (node (lf 106115624272048) (lf 85767007600668) (lf 7969732112650693017622) (lf 106115624272048))) (node (node (lf 614411) (lf 8120901719) (lf 100059450884140) (lf 614411)) (node (lf 120407060603027) (lf 66527500738633) (lf 139646433263668) (lf 120407060603027)) (node (lf 16040468655) (lf 3178801) (lf 7969786148149640167432) (lf 16040468655)) (node (lf 116561454579844) (lf 3490021416) (lf 7305658340891777351716) (lf 116561454579844))) (node (node (lf 1695903) (lf 122060489244874) (lf 139646433034284) (lf 1695903)) (node (lf 14966579355) (lf 1657386792662138928) (lf 136347495727176) (lf 14966579355)) (node (lf 1387137825643986964) (lf 3359063) (lf 891813890684928012) (lf 1387137825643986964)) (node (lf 12101532535098123517960) (lf 116553870114856) (lf 792724800862027814) (lf 12101532535098123517960))) (node (node (lf 14161191059) (lf 9371950412022486253726) (lf 4832313396) (lf 14161191059)) (node (lf 11074289796) (lf 17114800375) (lf 6493920521460625080328) (lf 11074289796)) (node (lf 532525) (lf 3219847) (lf 738671709728833556) (lf 532525)) (node (lf 15034073232) (lf 6711476264) (lf 15034073232) (lf 15034073232))))) (node (node (node (node (lf 1335429) (lf 14430150867) (lf 6711509032) (lf 1335429)) (node (lf 1220629) (lf 1859683) (lf 7516667956) (lf 1220629)) (node (lf 819750800901554310) (lf 17114783959) (lf 666607518621007880) (lf 819750800901554310)) (node (lf 69823216705591) (lf 9328558124) (lf 792714905257377812) (lf 69823216705591))) (node (node (lf 1122439) (lf 52232641372183) (lf 105557411659820) (lf 1122439)) (node (lf 1543675913) (lf 66527500755045) (lf 116554944118836) (lf 1543675913)) (node (lf 95668988559498) (lf 140204243271902) (lf 7305649318299359805448) (lf 95668988559498)) (node (lf 13356277955) (lf 85766739230748) (lf 7969786155846221561878) (lf 13356277955))) (node (node (lf 1155085) (lf 66526963769417) (lf 4832313388) (lf 1155085)) (node (lf 88521223397525) (lf 62129453998121) (lf 105560632983610) (lf 88521223397525)) (node (lf 16040583343) (lf 3522871) (lf 882780300735184904) (lf 16040583343)) (node (lf 56630687899719) (lf 116553870049320) (lf 828759099465662500) (lf 56630687899719))) (node (node (lf 3288604689) (lf 69825364451415) (lf 117654455762988) (lf 3288604689)) (node (lf 106113677893777) (lf 2023635) (lf 9150593983432754987092) (lf 106113677893777)) (node (lf 105015777091751) (lf 3424615) (lf 7231799298206673846292) (lf 105015777091751)) (node (lf 1695947) (lf 126450682724392) (lf 891813892698193962) (lf 1695947)))) (node (node (node (lf 1597603) (lf 1531272257522516036) (lf 1035945568885194792) (lf 1597603)) (node (lf 117108525670533) (lf 1603338648727339044) (lf 105559827677236) (lf 117108525670533)) (node (lf 22542605918217) (lf 2039929) (lf 6493929528659879837704) (lf 22542605918217)) (node (lf 140200551833759) (lf 85765396955164) (lf 972858890352525332) (lf 140200551833759))) (node (node (lf 4899282953) (lf 9076798002144061571222) (lf 117653515960364) (lf 4899282953)) (node (lf 5972877321) (lf 62129454243913) (lf 1035945568885194804) (lf 5972877321)) (node (lf 26941055082509) (lf 3482023) (lf 828753600028393480) (lf 26941055082509)) (node (lf 14161600707) (lf 85769423585308) (lf 882787997316579350) (lf 14161600707))) (node (node (lf 85771370446980) (lf 123709622509781) (lf 136347495383084) (lf 85771370446980)) (node (lf 87971467575436) (lf 130857051963562) (lf 7516815418) (lf 87971467575436)) (node (lf 91880723694654925561987088) (lf 3490121) (lf 7969669056758351577100) (lf 91880723694654925561987088)) (node (lf 1035941177349128326) (lf 7516553256) (lf 882806693040783396) (lf 1035941177349128326))) (node (node (lf 10805715081) (lf 123710025195679) (lf 139646433263660) (lf 10805715081)) (node (lf 2885984291) (lf 8523817079) (lf 136347495825508) (lf 2885984291)) (node (lf 16644513974) (lf 3375481) (lf 828750302298767380) (lf 16644513974)) (node (lf 13893198023) (lf 4832313384) (lf 104465953521726) (lf 13893198023)))) (node (node (node (lf 10000343173) (lf 117112149942421) (lf 136347495727144) (lf 10000343173)) (node (lf 116558702747780) (lf 61029808136231) (lf 116553870278708) (lf 116558702747780)) (node (lf 57727112241161) (lf 136905775325369) (lf 675614717875765256) (lf 57727112241161)) (node (lf 106115691389105) (lf 85765396987932) (lf 720658410730946582) (lf 106115691389105))) (node (node (lf 9664798854) (lf 5973401685) (lf 7516618796) (lf 9664798854)) (node (lf 5972959241) (lf 66528037642341) (lf 1117012562409111604) (lf 5972959241)) (node (lf 11879702699) (lf 3522841) (lf 828755799051681800) (lf 11879702699)) (node (lf 55531042054213) (lf 954848889621086236) (lf 882793494874718240) (lf 55531042054213))) (node (node (lf 1695889) (lf 136354006221012) (lf 116553870278700) (lf 1695889)) (node (lf 12819112095) (lf 17114718415) (lf 1117009263874179144) (lf 12819112095)) (node (lf 12886352016) (lf 3391829) (lf 765688909446594572) (lf 12886352016)) (node (lf 40136939708425) (lf 105557411659816) (lf 828759099599880230) (lf 40136939708425))) (node (node (lf 1450129) (lf 140202699612375) (lf 981884780365135924) (lf 1450129)) (node (lf 55528357437477) (lf 8523800631) (lf 5903624711100845686792) (lf 55528357437477)) (node (lf 483373) (lf 3506553) (lf 6493992585651732906004) (lf 483373)) (node (lf 1835214) (lf 105559827677224) (lf 118759604682840) (lf 1835214)))) (node (node (node (lf 13221601413) (lf 117112082825364) (lf 1144040757645852712) (lf 13221601413)) (node (lf 963870385950048390) (lf 1071983720075411622) (lf 116553870311476) (lf 963870385950048390)) (node (lf 57727649128457) (lf 16711876792) (lf 720650714149552136) (lf 57727649128457)) (node (lf 106115624272032) (lf 954848888547016732) (lf 738672809240461334) (lf 106115624272032))) (node (node (lf 1155211) (lf 6510288981) (lf 963870381587218476) (lf 1155211)) (node (lf 711654513434574986) (lf 66527500738601) (lf 1144040757645852724) (lf 711654513434574986)) (node (lf 11745452199) (lf 3211569) (lf 792708308187611144) (lf 11745452199)) (node (lf 13222035588) (lf 3892674600) (lf 7969741127546529169444) (lf 13222035588))) (node (node (lf 1695919) (lf 122060489244826) (lf 116553870311468) (lf 1695919)) (node (lf 12819095703) (lf 202317723664432) (lf 136347495825480) (lf 12819095703)) (node (lf 34638307581975) (lf 3490145) (lf 5903633724897170210836) (lf 34638307581975)) (node (lf 12175256455500754599946) (lf 117653515960360) (lf 101166210678822) (lf 12175256455500754599946))) (node (node (lf 10403111059) (lf 193520556818520) (lf 116553870164020) (lf 10403111059)) (node (lf 1351842) (lf 16712130791) (lf 828743704423596040) (lf 1351842)) (node (lf 434221) (lf 3416479) (lf 6494001592850987663380) (lf 434221)) (node (lf 1835152) (lf 126450682888232) (lf 1835152) (lf 1835152))))) (node (node (node (node (lf 1597573) (lf 14698586323) (lf 981901273039798312) (lf 1597573)) (node (lf 3557007381) (lf 6913040483) (lf 136347495383092) (lf 3557007381)) (node (lf 1035927981061849222) (lf 17114783927) (lf 5903633718300100444168) (lf 1035927981061849222)) (node (lf 140200686117047) (lf 9328607276) (lf 882806691967041556) (lf 140200686117047))) (node (node (lf 1237127) (lf 103367511432038939215151126) (lf 4832264236) (lf 1237127)) (node (lf 5972877333) (lf 57731273498697) (lf 116555749425204) (lf 5972877333)) (node (lf 26941055131685) (lf 140204243271870) (lf 7969732104954111623176) (lf 26941055131685)) (node (lf 14161584323) (lf 85767007666204) (lf 101165136936982) (lf 14161584323))) (node (node (lf 42334217805837) (lf 6510288969) (lf 5100748844) (lf 42334217805837)) (node (lf 86322065875085) (lf 66527500509225) (lf 1116998268757737530) (lf 86322065875085)) (node (lf 1450033) (lf 3547567) (lf 891787499989942280) (lf 1450033)) (node (lf 98531217821735768159698950) (lf 123151745122344) (lf 7305703376888051138596) (lf 98531217821735768159698950))) (node (node (lf 9731940489) (lf 123710025195735) (lf 1035945568885194796) (lf 9731940489)) (node (lf 123705863938193) (lf 1859795) (lf 1035945569556414550) (lf 123705863938193)) (node (lf 105015777091735) (lf 3457383) (lf 7969669061156398088212) (lf 105015777091735)) (node (lf 1695943) (lf 7516618792) (lf 882806693846089776) (lf 1695943)))) (node (node (node (lf 1089541) (lf 1531272257522515988) (lf 123152013983784) (lf 1089541)) (node (lf 85771907383428) (lf 1603338648727093284) (lf 105560632983604) (lf 85771907383428)) (node (lf 57727112241189) (lf 1693419988264484952) (lf 828744803935240200) (lf 57727112241189)) (node (lf 864796144030826654) (lf 85765799608348) (lf 6493974572352735019030) (lf 864796144030826654))) (node (node (lf 79174032212100) (lf 9076770979996205891734) (lf 123151745187884) (lf 79174032212100)) (node (lf 2214764553) (lf 62129454243881) (lf 117655261069364) (lf 2214764553)) (node (lf 3288719403) (lf 3547567) (lf 7305658325498614562824) (lf 3288719403)) (node (lf 15235342531) (lf 85766739279900) (lf 972859989864153110) (lf 15235342531))) (node (node (lf 1187975) (lf 136904298930391) (lf 139646432919596) (lf 1187975)) (node (lf 87971467526284) (lf 1957999) (lf 981902372551442490) (lf 87971467526284)) (node (lf 105564995960976) (lf 3195211) (lf 828752500785184780) (lf 105564995960976)) (node (lf 1035945575395639430) (lf 139646432804904) (lf 891813892295540772) (lf 1035945575395639430))) (node (node (lf 11879456905) (lf 140202833862871) (lf 1144040757645852716) (lf 11879456905)) (node (lf 11208532131) (lf 8121147495) (lf 1117019159479058534) (lf 11208532131)) (node (lf 16644571321) (lf 3408249) (lf 7969714097152671875092) (lf 16644571321)) (node (lf 14966972615) (lf 117653516009512) (lf 972885284000301124) (lf 14966972615)))) (node (node (node (lf 13221568645) (lf 119311307415701) (lf 139646433263656) (lf 13221568645)) (node (lf 5838921751) (lf 108203214782563847118798886) (lf 117653516124212) (lf 5838921751)) (node (lf 26940786647049) (lf 16712122584) (lf 6493974564656153624584) (lf 26940786647049)) (node (lf 106115691389089) (lf 819740897712635932) (lf 6125057705276382412822) (lf 106115691389089))) (node (node (lf 106507) (lf 6510288983) (lf 136347495333932) (lf 106507)) (node (lf 1261056275651919880) (lf 62129454227529) (lf 123152013983796) (lf 1261056275651919880)) (node (lf 11879702695) (lf 3457321) (lf 828759097586614280) (lf 11879702695)) (node (lf 55531042086981) (lf 954848890426392604) (lf 6494001601647080685604) (lf 55531042086981))) (node (node (lf 1695879) (lf 136354476007636) (lf 117653516124204) (lf 1695879)) (node (lf 10671579287) (lf 17114718383) (lf 1117015860944044104) (lf 10671579287)) (node (lf 3691421747) (lf 3490133) (lf 792710507210866700) (lf 3691421747)) (node (lf 57729259970569) (lf 4832264232) (lf 7305703377987562766374) (lf 57729259970569))) (node (node (lf 10134659219) (lf 140202699612367) (lf 100062269456436) (lf 10134659219)) (node (lf 55528894308389) (lf 7986798647) (lf 6051198663690790535176) (lf 55528894308389)) (node (lf 483357) (lf 3539321) (lf 828752501322055700) (lf 483357)) (node (lf 1687696) (lf 5100863528) (lf 122058139566174) (lf 1687696)))) (node (node (node (lf 11074183301) (lf 118761551593620) (lf 136347495825448) (lf 11074183301)) (node (lf 963870386419851398) (lf 1108012517094375590) (lf 119852807847988) (lf 963870386419851398)) (node (lf 10920940892388331929636) (lf 1720444884563640382) (lf 6125057697579801018376) (lf 10920940892388331929636)) (node (lf 106115624206496) (lf 963856087935975452) (lf 6494001593950499291158) (lf 106115624206496))) (node (node (lf 1269899) (lf 66526426865737) (lf 100062269456428) (lf 1269899)) (node (lf 981871590655615114) (lf 57731139051561) (lf 981884780365168694) (lf 981871590655615114)) (node (lf 12819226795) (lf 3473717) (lf 972878683709308936) (lf 12819226795)) (node (lf 116561454579844) (lf 105557411594280) (lf 747687705076613156) (lf 116561454579844))) (node (node (lf 7600842271574581133446) (lf 122060489179290) (lf 139646433067052) (lf 7600842271574581133446)) (node (lf 14966579351) (lf 811091) (lf 139646433263692) (lf 14966579351)) (node (lf 11437512784544503578662) (lf 3514795) (lf 6124994653782087483412) (lf 11437512784544503578662)) (node (lf 981897982089117834) (lf 119852807651368) (lf 828759099868315690) (lf 981897982089117834))) (node (node (lf 12013723795) (lf 15101321433) (lf 117653516009524) (lf 12013723795)) (node (lf 1351812) (lf 16712130775) (lf 7231790284410349322248) (lf 1351812)) (node (lf 434205) (lf 3383707) (lf 7969741118750436147220) (lf 434205)) (node (lf 1728595) (lf 7516782632) (lf 1728595) (lf 1728595))))) (node (node (node (node (lf 1335443) (lf 14698602707) (lf 116554944118824) (lf 1335443)) (node (lf 5704491029) (lf 1892579) (lf 139646432919604) (lf 5704491029)) (node (lf 1035927981531652230) (lf 16577781975) (lf 6051207670890045292552) (lf 1035927981531652230)) (node (lf 140200686117039) (lf 9328607284) (lf 891813891221798932) (lf 140200686117039))) (node (node (lf 1368199) (lf 122610110881943) (lf 5100699692) (lf 1368199)) (node (lf 2214780937) (lf 57731273498665) (lf 981902372551442484) (lf 2214780937)) (node (lf 26941055131661) (lf 140204243140798) (lf 738665112659066888) (lf 26941055131661)) (node (lf 15235326147) (lf 981870486713958428) (lf 7969849206241004863510) (lf 15235326147))) (node (node (lf 80999653353768227677749252) (lf 8120967257) (lf 6711361580) (lf 80999653353768227677749252)) (node (lf 88521223348365) (lf 1958091) (lf 117653516124218) (lf 88521223348365)) (node (lf 62125695672361) (lf 3211591) (lf 972852293282758664) (lf 62125695672361)) (node (lf 127008023044291) (lf 6711246888) (lf 7969786163542802956324) (lf 127008023044291))) (node (node (lf 11879456909) (lf 123710025195727) (lf 123152013983788) (lf 11879456909)) (node (lf 123708011454621) (lf 1728691) (lf 126451354222692) (lf 123708011454621)) (node (lf 136902151184567) (lf 3457393) (lf 675621314945531924) (lf 136902151184567)) (node (lf 1827023) (lf 139646432870440) (lf 891813893100847152) (lf 1827023)))) (node (node (node (lf 2483134469) (lf 12544182333624451366932) (lf 126450683117608) (lf 2483134469)) (node (lf 116558702747794) (lf 1892455) (lf 1116998268757737524) (lf 116558702747794)) (node (lf 26940786663433) (lf 206716307161192) (lf 7231799291609604079624) (lf 26940786663433)) (node (lf 1144019320927797406) (lf 954848888546983964) (lf 828750302432985110) (lf 1144019320927797406))) (node (node (lf 79174032212100) (lf 9076798001593970114710) (lf 6711312428) (lf 79174032212100)) (node (lf 5972959253) (lf 66527500754985) (lf 1144031961552699444) (lf 5972959253)) (node (lf 3288719399) (lf 3178765) (lf 7969741112153366380552) (lf 3288719399)) (node (lf 46734412161093) (lf 954848888547131420) (lf 738678306798600224) (lf 46734412161093))) (node (node (lf 1302673) (lf 136904298930389) (lf 105559827677228) (lf 1302673)) (node (lf 10805829787) (lf 69826572574823) (lf 1117012562409111610) (lf 10805829787)) (node (lf 12886352046) (lf 3391821) (lf 738667311682322444) (lf 12886352046)) (node (lf 8486466157489704943750) (lf 100059182432296) (lf 101166076461092) (lf 8486466157489704943750))) (node (node (lf 1187977) (lf 140202833862863) (lf 100059450884148) (lf 1187977)) (node (lf 11476983971) (lf 8121147447) (lf 828739306377019400) (lf 11476983971)) (node (lf 532539) (lf 3449251) (lf 720657311219318804) (lf 532539)) (node (lf 16040714439) (lf 119852807700520) (lf 107764488405060) (lf 16040714439)))) (node (node (node (lf 10000375941) (lf 118761551708356) (lf 126451354222632) (lf 10000375941)) (node (lf 819742003734659206) (lf 1108016365720846534) (lf 126450682888244) (lf 819742003734659206)) (node (lf 57727649128485) (lf 16712122552) (lf 828750301493461000) (lf 57727649128485)) (node (lf 106115288670369) (lf 85765799641116) (lf 6493992586751244533782) (lf 106115288670369))) (node (node (lf 352267) (lf 5973401673) (lf 139646432870444) (lf 352267)) (node (lf 120407194837147) (lf 62129454227497) (lf 7517012020) (lf 120407194837147)) (node (lf 12819243183) (lf 3162411) (lf 7305703361494888349704) (lf 12819243183)) (node (lf 14228693186) (lf 1144000075715608604) (lf 828753601907441700) (lf 14228693186))) (node (node (lf 1433759) (lf 1794139) (lf 123151745351724) (lf 1433759)) (node (lf 12819095707) (lf 202317723713640) (lf 7517012040) (lf 12819095707)) (node (lf 3959873587) (lf 3539285) (lf 882806691430170636) (lf 3959873587)) (node (lf 12101532535098123534404) (lf 5100699688) (lf 7969786164642314584102) (lf 12101532535098123534404))) (node (node (lf 10403094675) (lf 8265145767599913156766) (lf 105557411708980) (lf 10403094675)) (node (lf 55528894341157) (lf 7986667575) (lf 6124985639985762959368) (lf 55528894341157)) (node (lf 532533) (lf 3187075) (lf 7231862348601457147924) (lf 532533)) (node (lf 15034073232) (lf 116553870278696) (lf 130854232637544) (lf 15034073232)))) (node (node (node (lf 13221666949) (lf 1761367) (lf 100059182432300) (lf 13221666949)) (node (lf 7896026205551422750854) (lf 1108016365720617126) (lf 6711509044) (lf 7896026205551422750854)) (node (lf 10920940888539839889416) (lf 1720444884563509310) (lf 6493992579054663139336) (lf 10920940888539839889416)) (node (lf 106115221553312) (lf 85768618213404) (lf 7969741119849947774998) (lf 106115221553312))) (node (node (lf 1400971) (lf 5973385289) (lf 1144014369366392876) (lf 1400971)) (node (lf 981871590588432522) (lf 66528037642313) (lf 8043735279319965663286) (lf 981871590588432522)) (node (lf 12819226791) (lf 3359031) (lf 101164197412872) (lf 12819226791)) (node (lf 14228693124) (lf 4832198696) (lf 828755800930730020) (lf 14228693124))) (node (node (lf 1187857) (lf 69825498701915) (lf 963886874261880876) (lf 1187857)) (node (lf 14966841503) (lf 811059) (lf 8043744303011894837332) (lf 14966841503)) (node (lf 11437512784544503578646) (lf 3391845) (lf 6493929535256949604372) (lf 11437512784544503578646)) (node (lf 182524098199620) (lf 123151745187880) (lf 792726999885283370) (lf 182524098199620))) (node (node (lf 14161207443) (lf 15101272225) (lf 119852807700532) (lf 14161207443)) (node (lf 1368103) (lf 16712130743) (lf 7305577260705321746440) (lf 1368103)) (node (lf 368669) (lf 3441023) (lf 747678908983590932) (lf 368669)) (node (lf 6107603027) (lf 136347495497768) (lf 6107603027) (lf 6107603027))))))
set_option maxRecDepth 524288 in
private def p10324 : Prog := (q (q (ReplayFast.packedGroup 6 0x2dc12d42458a26088c2a242418482091c268423b84760914271434d869a05bc0bb83d0869b0ef41e9423982e2132a104c20904b508a611c824908a90736116834d0451068e0d181cc84c70ae415d82b307f907ee13181fa8403130c24641fb840207ea1e6c1b1057a0dba1dec17b07790e5e1f3817b079903de07b839689ab11ac0bd84b889a70e5c0bd860c872f0e5c21b44c58146168a261c1770c251236261848c892301ac066429582020a52247c1b309210c5e00b8090848b0914269407f80fe026a188c2470582051c18842fd862e0c6c17e8250800f000c003809085e71314247423b847608fc26a42d9828e0b6216fc2f305bd184e2198179091904ce099806702a1184602d805302a1183e071819c85b30b641a941c983de0722304c0f701ea0f12247c609091d183607983e6881b03c4206460b81ee03d41de439f82fa0e7a262c177098918260bc8434872f03d41e642ed850a0bb41cb460785fa0c521d6c2f906450e7e0bd839e870b0b8c12d420b84160e121d1c3a302fa0eb205ec0bd0501130e0b884c28803039c20044c582e21312302c177098305c4260460388fe05bc24446018012001404843a782ea0e9a2ffc2bf06191756067819c870b0db41c245ab82d6066a2c7c2f9064d0ea6240817507510e8e1d1817508f1009603d8024824704ec091440785c60c52145c185080d04d615380f30515041609a810681db03b4082431185b60dec188453b84e606fa1c8c2b50721136628d85130142140a1fac39109b20b041fc439185860afc209437f836a06cc1fa434f840a096a1a0c58f021e14ea18ec31d06820e4c07a839e868303c407983a8863b0e241c880f707150b7e167831d06fe0d041a7815d05be0a5229dc10b0b890b5e1bd82d6853f029c2d54055853e075a026c055009a07d219ec2f906290cd617e824d0629047e19e8335023d0d2629d8530853f0d241b9429b853e0b8414d45b9850a0a2217fc2ff02ce0c5a108c0890421165611085948b1f16e408a85d48ad7042408585388ac3043c05885728a1b142c05284f887030284286431f863e029c0568560863f15ac051858e80c30c7c03083808a77042429d45838b0613e4089857a8aa30be418b4407860a0c92200c0cb019a01dc05f43b38802021404483b288030ea404384a287ef0c04191422f860a06141934097840e096404b822e870f06c415c8288870b0bac18643838366082a1a3c0cb0192005c024403d807a0d1c1c24375825615421b7c0f305190bde17d8316807b05cc0b88382807700ec01e82f6868f05ec1c3432d84960dba020c041007a09a412e42f781ce032a0afc2f702bd078601d803d0195068619683748037006c0244039880e10040d883f6804307840d08021068e00e22fdc07303ed1136069805c85b30b641bdc02d06e10de60e582ca827b0074048403f807e04f402e4121827e040a075c12d01d60494090409f81aa01ec04f409783d6025a0a9c0670091053e0a98051029d09b6136819e866f121c0bd844c85170a1414541bf840e096a049c0770175023e0498001011d025e0d48096836f06dc00281be85bb081410c420b866e0a7414482dd0415086e102821a86df080c10c436981ce066a1b2c20504b10396171825881c30394070805c86c7035403d80ba86bb0c0c192402581aa0092061c20704ca096205ec077019e030c05d4081817602f4040825886b705440d6c05b03e906ae0d681ab05d107b60f6802e869b0374012432b800217ea0a6c139029909b609b80df0699076e0c681430645069e1818322829701a40244037806e0494075814a834b069c0d282e8825f0c0c136832280c30d5413d4035825e0424007c061001e04ac01a414b825a052a01ac0350655071600e80f8824300dc0904047806a011a010c021038900e601c81da869f0dbc1b1434186de0d021a2c37b069d0cce1a2833286ab0d741ad434b86ba0d521a4c35d069507961b4836483bb0da41a44027804e17fa014c02903c9072e02081dc809700ec025404980760122081c027020504160138104820f009c0834123807e048a04bc029039500960128096813b009404e409f804a027a04dc025013502660128098817700f405d41cd805207320e4c0290391073e17d83148297052c090402f8052073a011c011004600ba1a6c07303ce0172036c06d0067008c01941c183820a5a1a3c34706f20d3213cc1e704f107e602d81f881f701d407d43ad82e20eb207ec0ed01f904761a9811d066a0dc22ffc13502050cd61b4833486a70bac1874339859a0a6219bc37b06a5052e19b8339029517f6073819c872f0a8c1af437d83d201721bbc171072d03ee01280db01f50d9e1bb833686b305c421b433b804601bc01940318046004c018433181ce067a195c04702960cc41bc833a81fb04fc0138163020502f601e80bc81f7059404b406581f6000c07e402d86560d9a00ac015005900be032802e868701b40a840bf807a02fa196c32d06850c6617f816706310cfe2238171085d08361be833e83ff07fc106415f812a057a1a8c071033d08961a8837d06b107ee04a822483e707cc02981fa8bf306a42fc433986ee0ce22fdc023005d17e602081eb03b900b6011806f005907960f281c8824703bc091435f861e0a2c1b6829d86f60d7a0a0c2e505c60a7414b81410205) (q (ReplayFast.packedGroup 6 0x284056832a86f713d408484f6853f16cc14f854282b7144c0ad8530826f04dc0a84121804e04840ce4289851215ac292810f0b8d0a262eb82890b750d6e1ad810f06f50d6e2be80a30b3d0c1e2f385e503a614d2174c1e705010a4e039835a82570c14095421389821222101c033004600c4248414582fa0c7206ac60b07a603cc2114075860e080c1258074813f027404f829301a9010e0a28042834b0ba40d2821303710d6605185ac859b05cc0bd84828307060c23e41c1859a070219bc077012106ee0dd839302e60e82196c17b02e612020bac175089108b6116838902f60e2a0f6c359066d071e0e3817302e2107a0e3c43902f611ba017c02f090205cc2174179882605e41c08422837705fc0ba842080eb0cb40dd81c700e900be0b8817b088d007601781ed0645006600c801d01990eee0bd846080af015c0278150841308241f243a980e605421a8c5fb06a207da1cfc46d02f612ea0c5c30503160e7a16ec001009101161db846b008a1372160c2c102e205ec1dd42c187a205cc1dc422d82ea05fc1dd41bb845a06ea143c2c1043106ee0dd828684e7037c02e41f1845e07c4145422b86160ada026c0e70076013415740bd840a0b7418682690179089e139822681a3034404e403d807a08aa1cfc271064d0e46163836484db05ac198420b87220faa070c0e100ba01a4066404d809a082a0f7c04d03dd08ae02684ce807f013401f40e1809a038202ec04d00b905060268140844f0c0c113822a81cb03940df416582ca036a0acc26d02b10e460b883d484db05cc0b8842482b3110c0bd84788247056413685f902450df616983ac825701341348041025606fe1348322812f094c18181bf004a025a16fc26905010b5e16883f6857f17fc15f82d6855b040415682de821715ec27c810b0ae50aa60a382a886f713142c043778a12042428342a182161672144c1150a5d0a1614282a105110ce61cf83a8858b0ce4206406b80d6067a15bc2b704c7098c1fa84d7058a104215bc2b709b6132c20e42b787220fd415b83fe86c70c8c0c7412b864e04ac14042cb82fa05ec1bb42a781e603d421b42a5854a0a141534299810a021c23d42878406085a050c56f0142164a115c20704e614ec18183630455089e04b822706c606fa02ac2bf00a9048e1438122825701c4095429585560df20a6c073029909b61438298845b080c1bd41fb85e207ea10ac0a507f904fe09f810680c30984030415f8302057a105c26d06d107660d8802b03b1023604681ba839b0a1414a412b83d204aa093c23d04150206040825c82470b4409182ca80eb08b403a81cc803f007c10a812686ff05c4225420982e20fc20dec22701b900e61bf80390805049e30081bc8087010c0938208876b06d4249403980720dfc0d783f886ff0dfc01c41db83b60c9a00bc0cb002e03221d5c3ab05420aac1fc43ab87f60ad4207437d854a0ac420840b784d602da046c009000a0232094c129010e02241d54129876a02142524125825215542a781250aa504ae0a1844c825304ac2ef81290b9104ae09581270b8107be039813906f900be0f7802e848306ac014423b847609241204179882605cc0bc8476816702ac05880b30ab510660b88444873710641cd80890725106604280870851104e0bb817b02e2110208cc1190b9e176c085853e82330464089810d0a4104662db81190a550fce19d81a08693160c1a48503021e15fa1a4c413022213da0d0c349085a068420c8349085a068428f43d387a6182c1f9442d8692045c08c810d0a511066088851c8017000c00544138226046c2bd41a18226046c08c85b482b30c0414381a0823f047c0ac41a784e6069a206c3df096a03cc21643398c121034233400b801606f217ac0690573078c0fa42af81ce0a0214ac2f505290a5e2ed85a502b617aa0d0c2d1052d012e00b804a81ff03fc19c415783060bbc157815703420d4a105c1af0572082a14cc30105a20a620abc10102ad0d2620983490a4d104e209810f02161722209c5bd022a17621bdc32d04960b0600f821680f301dc03c825a85770aec2e785e90212176a15dc2bb022e04342e942bb8b8604442db42a783620a22151c2a3054e104c20e82a108310aa61bd82da85470aec15184110552103a159c2b308ea03c421e42b381ea03cc20f42a385460acc20b42bb855e0aec16084e6854f0a9c27582ad09d10a9e15382b709d9132e15e84ea8657029c2b340a9815213c20aec04f00b207d2081c0010205037606e809c8277057426584f8820700240dd40ef81de04ec08140d581a2032203dc07b01a9004e009809083d7027404d804f065506a60f581a9005d144608c84f6861b09a412d429380ea026a06dc0db0139099e13381e304b1015602a830c85230a4c14885f082bb02b4053855e82af055c0ae437b86f60c3a050c0a30142146a16cc2c105b11406085856089c70be419181430b1d134614e828c8373007c0dc44cf8312061c02e44cb815a028428544c381ce03321f4c17107d10e060b78420863f0c7c28b838109f50dd61ec83d5035e0f5a104c5dd06ea16fa05cc0b90411035606a809883f301440fc44b381ae02fa1acc17306b112362598171099d115622a856d0a02029c2b2445587fa1444056859087fb02840518518877b00640a542478bc214cc0e985e2816f) (ReplayFast.packedGroup 6 0xe41e4808d079500ee01d827f025500ee01d807104d20ca419382e3061a033c020813a8077034c004801f0286063200fc26900120eb405840098012039c035400980a609a416f801f00760eb409781bf008a0ca4171818904b202ec049800904a500ee134801f0076013c02cc2c7010100ee05b8053007a067200fc269003e17f41938329027201cc01d401f80a609a4117803d00e60cc400f83ad02d5007e1638053007a0b7c020818704d2062407080730662007c07d806f017208bc1b280c304b204443008091027a06fc0e48003024205041f9803902b2047414f405384d208bc02d805300b2078c13781e900c2020205ec0bd055e09c40a5840082230be418182528137058404d40cb89a6105423580f10971005e0658017029501861b1806100770b8c01d40138046004a058c0b1022201940b685ce81630804058811902920d3208cc111029e05b42f440f387b603cc215411184c60bca084c269037e050c1934103833e04dc0cd40098012040c10d81ca810b0e3c04283d8805b0cac01681f4815f02bc14440f983ce09ca06ac14b066e033200cc01901f1015e02b85d4816712540b884c6802703340658077002502c606a83d3091603c422740af822202bc058810902a6088428440b18a46088428340af868204540878594815702c428080ab0ab902a622a80b3015208540578504815302cc05484f2803b06ac00e4111823208842cb82a10a1502b61a480ad02460294058850b02221422091c35b0a5e044429c40ad815a02940588512823b04741618295057a139a08ec2950756105a08cc1530b8904162ac84ef03a6155a07bc0f70b9503fe11281fe811b0a14046836081b7036c21a81730909036e0bd837e811b0d2c107406185c20b7405f402180ca008202ac219050e023410b404b85e20182010c0210096015414580b782720ea202ac02100d6012c0c2860f03e217f40fb40518196033403b84b280970084035804b06160b4416a80b706160b540cc815101c616aa025c04b004201ac1858051030e05ac0918054816f05ac02ac2c1027e04641a182ba80a30664192835d0652015c308827702661002025c02100d60c2c136816b009609d41a8404b809600840d380db061605ac115806b04da0b5c191813f05c6173c2ed85f70b4a17d412c82c5035217c4148822309ca102c188846480970c2c010822b034e06641928329060204140b580dd052e071a022c385064500ee01d8267016d00be0b884c8805b01440c7819c804307b40178021005a05ec20c822b02f60d4c1b6829d05d601141df82a503620e1c12483c905060c2402583ca808b05ec1a9836d053a05c407a828d0362110a016c02104560bac017802d008a0f5c15484a0808b0114160404b857e070402a404584560d4c1b6829d05d603cc09a83cd06be0a0c115849709320c240a382d901fe0472016c427077208ac1a9837103ba109412481d8804308ac0258045051e00bc016839706a60db41b88373068a07741aa812702f60f5c1ef802107a9049e1a9837306aa0dc40ee836d068a0a3c1e283c100420efa016c02f005a0a9c093817b02e6121a093c43f08ba0bbc187836d09a206c422c402d82ae0d4c1b8802d024e0b320abc1570832109a0abc045009600bc1a9836d06e60d541b881dd068a0a3c0ab81590043090c13d81b104be09840ef802103ad055e1a9836d053a0b1414681b108ad049e0a382da8097012c185816b00ea08b2025c04b061613541538126809b000c090404b808a012c185826d009a0c2c19c80f3024f05ac2e740f78a42074c2e6404d861609b4026407585260cc2026c353009a0dc40ee81bb00ea08c40ec83a280eb0c2c0b583a300ea08a40d8802b0bda005429e404d86a60dac106830b085e10f40aa833901ce01d40b5846302be066a025c35306da0a74025832d02f60dbc026848f093501361e683b480970d4c1b6833f053a01340258451047a0e0a026c42908a603d40d9828c809706d4093828d01ea1092022c30b05460b04025804506a60dc40f2830b02d601340ab80f701e6173a0abc0f50b9d03de218841f039a0b3c219404d809a05ec0ab8468809b12d42178311096d012e26a82a705da0e7a022c04d008a105420d83e701ee0bb2022c04d061605ac11d8045054e173a022c4b908d60edc022808501e215d4025854c809b05fc0ba830b02d608b4073804d06d20cc412580db00da09520bac30b02d608ec18e835306da05d416981b107450c76185816b067208ee1b4833100da046609f811882af10f40ab8446833305ac0cc417f82fe0c2c0b5823a82ff06dc185816b02fe0cc408282a3066217bc01c806d023105fe18581b702d6023c15185cf0b1217bc1d9839b01e600e20bac29d0b720a3418e817f02e90b7616e840085c3039c1a342cb84a60aba15bc15d017509b6149826c83770adc1cc406b859606ea019c06b00650b4e15b83a502f60e6215bc17f02fa109a137c1e903ce0ca20adc15b0a81054e1a0852d021214da09dc2d505a60172099c26f05c20c842fe813302a600141bc40a78b5e166c0538526814704ec2b485150146163205bc0b700b9028605084d8837b00940de834e84ab14fc2d880a70b4908ee15b823a836706c40d9845a8477095411d85f2831f013c0c7432b850201cc0f381f4815b162c1ac85468143))) (q (ReplayFast.packedGroup 6 0x94009801709fa001c00c8121006500260048003001e0eea009c003001208e2006c209001307cc00082c1004200340028335000605ec0b3800f006e00ac00480e70406027c281827d0c02001c2a480290032048412283f30876064c0ad40098042000c0be817b000a059c007808f072a0e74281809503d6159a002c00302fa003c002808f0012004c1c6802b003a13ea004c1710005001601080050526067a002c00f01ce0bf2001c00f036e008401a8167001e008c047802f001a09440008009003e0f6c1ec83e7005a0f3c00280950ac601ec04e807f0005007e010800d001e008c047802f04a20004015801f067613f200fc0210056003401a81670626003c011808f005e0944000833b0a06013c27f8241003e00c201ac021001e008c047802f001a094400080350b0a00b4015833b09f500d6010800f0046023c017800d04a2000400a84fb05ee00ac1f181a307b6012c2c34023804200bc007800d04a201d401a8023007100c6017800f007e00ac24f84a9094611d400b80308073082401f84b6806b0084017800f001a09440b3809f0406039c0508601000e06e40e28121053e00b4019c29307e5008e010802f001e00341288167013e080c07381b700ca008c14f80a7005a00ec159802b012a144a017c021001a09340f94007801e001a016c00f06e9009600781b68047011c01b83e0803700d40164011806e04a2007c021004a07ca002c23301fe07ea001c041001d000603580830022006c07380c9005e130c034805100a6008c02483bd00060004002803302ce026414981f50052048405081a103d20a6c01c840901120f8a019c0110106006c02882ca8037039c064802f098601a417a80490002010c019801a8023020c13e84c301ce032406c814b002200040548043007a01ea029c19f00ce040a028c025004100e601c8051041100ae015815880a30ac40ac404f83a20562026c1d502b1012e0e18158808f0ad40ac404384ae02fa007c25b001d0106135800e807b09940074033840e003a017c0d700ad00b627a81130ae1008601780da803709640074017835e0562004c01b0042093c17c808f04fa09fc0048077002d0026047832700120c5c028401b804209fc016801b019900b617c802104fa0c9c1d6803304fe0564126824f0aa2059419d80a1014600b411683490236045c07e84f4805b04a4161802c806707a4039803d029900860068178803709f4034837d03e9004e14c83af01120e82007c01b03e600840198041001a093404f824f01ce004c0ac800f097e101426f802b012a144c16184e0801f010c0b883ef001e05640d7804300420224006823104220d5c0b88333008200ac05a8047012a12f2023c021001a09342664043804200cc020800d049a027c12780e70026056423983dd094e00ac04a8513058612c2020c02105fe006a01fc2bd02b100e61558158804300e40108212807305bc0bb847e80430084246403785860562019c03302e20e9a019c3b102fa11fa017c02102f10096127800c80371814301400f805e1272006c1f3001e00342038054801b039c00b800f004a022c05e800f055e0364021821f0632003413c400f8066039c18c8043043e006c101800f004a18041958029002e01dc09e8091009a02ba019c043043e0c64019815d013900ce0e7831b0676023c00783190152065c01980ed015900ce18d808f067602a4074800f063200cc0d68106806b0434288401b81a20374140400f845a010c00782370415003e021821f0632027c01c831b008e064c2d180c1063206440328599003601a42a5800f006a04b42cf80ef0b41006e01c80650b32011c0c0801b03c2010c01b81f903ee0b1407c81e900820eb4065403780720c6c0328599003616440c985a300c6064415782e901be00fc01b85a0808f006c149819c8073010c04a8319008d006e18d8043063206440ca819701c6087c06880c100ca012c2cc85a70b4604c4007854b018e006c10e80390b51012e04a804787d20f3a021c0430c0e0f6c0b883ec808b05ec1cd40338152065c01982888087181c021831505f612ac0bd8464807700ec07984a8807703d401d4043880e181c021804502f6086405982b108be08fc044858a808b181c0598319008600ac158808302f610ec0aa8101023e03d423140438c0e010a012c31901ce032419d80250151010e256833d095e0c6423881830559010611a804a807703c42314033807602ac01980a506ed00ee085837b022a043c2b8403381561432018c0950a1d00b6042808701120e2a00fc07d013500760368032801b002410280e704ce00b2004c00904d20b5a004c00904d20034020801d02ba007c27180e100b1002600f803b05be09a400480310722094a018c18b00820c14084801d001a0384113400980760b7c1348009009e025c15c8364801300240b4803b003a003416f804104d200c402e809700de06f418f403185aa007a00ec26903c607a4072400d84d201e4006808f056e0d3a006c00d05f20024058400d84d206fc00682c704b1003601d81bf03d20424134832701820b7c0188079010608c4004804103fa0b941738205040e007402980d7018a07bc02e81db034a017c164815901aa04f40068045060e041407b8043008e0cbc1b380eb048d014e0df8269058e0972022c163023a0fcc09283c70786) (q (ReplayFast.packedGroup 2 0x3c000808f0012000a002c065001e00040478003000e004c00a800b000a00260228578800b00840048005001e0004047800d02ce004400d811b004e15ca009c00f0002023c006857700221742004c00f0002023c00684f50022149a003c001028a000a000c02103e600340158009000a080c0b380e70002) (ReplayFast.packedGroup 1 0x2f200040068003000a03d419c4005800a01940078001011e00340038011009a0cec27a400780ca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10324 : (runProg 5 (evenMask 217) (s10324,get4 s10324 0) p10324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h76 h84 h90 h93 h100 h104 h116 h117 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have good : Claims4 f s10324 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2095 57),(R (R Z5138 u84 84) u102 102),(R u65 Z21 65)⟩,⟨(R u65 Z431 65),(R (R Z2503 u110 110) u128 128),(R (R (R Z5334 u90 90) u93 93) u114 114),(R u65 Z431 65)⟩,⟨Z926,(R u121 Z3055 121),Z6744,Z926⟩,⟨Z1553,Z3885,Z7124,Z1553⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z2198,(R (R (R Z5194 u86 86) u90 90) u93 93),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u12 Z547 12),Z2667,(R (R (R Z5370 u90 90) u102 102) u120 120),(R u12 Z547 12)⟩,⟨(R Z1046 u53 53),Z3256,(R Z6796 u28 28),(R Z1046 u53 53)⟩,⟨(R u1 Z1672 1),(R (R Z4938 u90 90) u93 93),Z7234,(R u1 Z1672 1)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u12 Z2258 12),(R (R Z5222 u86 86) u93 93),(R u71 (R u65 Z233 65) 71)⟩,⟨Z652,Z2684,(R Z5513 u93 93),Z652⟩,⟨(R u71 Z1174 71),Z3575,(R Z6854 u116 116),(R u71 Z1174 71)⟩,⟨Z1765,(R (R (R Z5062 u84 84) u86 86) u102 102),(R Z7510 u116 116),Z1765⟩⟩,⟨⟨(R u7 Z337 7),Z2407,(R (R Z5274 u86 86) u120 120),(R u7 Z337 7)⟩,⟨Z788,(R u121 Z2955 121),(R Z5765 u120 120),Z788⟩,⟨Z1370,Z3782,(R Z7043 u28 28),Z1370⟩,⟨(R u7 Z1990 7),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z7644 u28 28),(R u7 Z1990 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2128 121),(R Z5152 u84 84),(R u65 Z32 65)⟩,⟨(R u12 Z456 12),(R (R Z2581 u54 54) u58 58),(R Z5344 u90 90),(R u12 Z456 12)⟩,⟨Z971,(R u121 Z3059 121),Z6751,Z971⟩,⟨Z1589,(R (R Z4904 u84 84) u86 86),(R (R Z7135 u28 28) u116 116),Z1589⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2236,(R (R Z5198 u86 86) u90 90),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u12 Z553 12),Z2671,(R (R Z5384 u90 90) u114 114),(R u12 Z553 12)⟩,⟨Z1082,(R (R Z3261 u125 125) u128 128),Z6807,Z1082⟩,⟨(R u65 Z1698 65),(R (R Z4946 u90 90) u114 114),Z7268,(R u65 Z1698 65)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R u12 Z2262 12),(R (R Z5230 u86 86) u93 93),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z701 u94 94) u110 110),(R u118 (R u117 Z2749 117) 118),(R (R Z5534 u93 93) u102 102),(R (R Z701 u94 94) u110 110)⟩,⟨Z1200,Z3656,(R Z6881 u116 116),Z1200⟩,⟨(R Z1813 u100 100),(R (R Z5068 u84 84) u86 86),(R Z7520 u116 116),(R Z1813 u100 100)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z2430,(R (R Z5298 u86 86) u114 114),(R u104 (R u71 Z364 71) 104)⟩,⟨Z804,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5855 u114 114),Z804⟩,⟨(R (R Z1443 u76 76) u90 90),Z3830,Z7071,(R (R Z1443 u76 76) u90 90)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5088 u84 84) u93 93),(R (R Z7695 u28 28) u116 116),(R u104 (R u71 Z2013 71) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z2162 u46 46) u58 58),(R (R (R Z5180 u84 84) u114 114) u120 120),(R u65 Z62 65)⟩,⟨(R (R Z490 u76 76) u90 90),Z2620,(R (R (R Z5352 u90 90) u100 100) u102 102),(R (R Z490 u76 76) u90 90)⟩,⟨Z977,(R (R (R Z3097 u28 28) u58 58) u64 64),Z6760,Z977⟩,⟨Z1606,(R (R Z4915 u84 84) u114 114),Z7198,Z1606⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z2242,(R (R Z5203 u86 86) u90 90),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u12 Z561 12),Z2676,(R (R Z5394 u90 90) u120 120),(R u12 Z561 12)⟩,⟨(R u7 Z1137 7),Z3373,(R Z6816 u116 116),(R u7 Z1137 7)⟩,⟨Z1724,(R Z4971 u93 93),(R (R Z7451 u28 28) u116 116),Z1724⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2290 u76 76) u100 100),(R (R (R Z5247 u86 86) u100 100) u102 102),(R u71 Z321 71)⟩,⟨(R u71 Z736 71),(R u117 Z2862 117),(R Z5665 u100 100),(R u71 Z736 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),Z3707,(R Z6972 u28 28),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z1821,(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z7544 u116 116),Z1821⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z2437,(R Z5318 u90 90),(R u104 (R u71 Z369 71) 104)⟩,⟨Z875,(R u57 Z3030 57),Z6731,Z875⟩,⟨(R u62 (R u30 Z1507 30) 62),Z3862,Z7082,(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u71 Z2023 71),(R (R (R Z5112 u84 84) u93 93) u120 120),(R (R Z7752 u28 28) u116 116),(R u71 Z2023 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2185 u110 110) u122 122),(R Z5185 u84 84),(R u65 Z67 65)⟩,⟨(R Z541 u76 76),(R Z2661 u116 116),(R (R (R Z5360 u90 90) u100 100) u120 120),(R Z541 u76 76)⟩,⟨Z986,(R (R Z3120 u122 122) u128 128),Z6789,Z986⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z4926 u86 86) u102 102),Z7211,(R (R Z1654 u94 94) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u12 Z2252 12),(R (R Z5208 u86 86) u93 93),(R u7 (R u1 Z207 1) 7)⟩,⟨Z632,Z2680,(R (R Z5407 u90 90) u114 114),Z632⟩,⟨(R u71 Z1165 71),Z3545,Z6835,(R u71 Z1165 71)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5057 u84 84) u86 86) u90 90),Z7494,(R (R Z1760 u100 100) u102 102)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z2342 u110 110) u125 125),(R (R Z5257 u86 86) u100 100),(R u71 Z331 71)⟩,⟨(R u71 Z746 71),(R (R Z2900 u54 54) u64 64),(R (R Z5696 u100 100) u114 114),(R u71 Z746 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3716,(R Z6994 u28 28),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z1844 u40 40),(R (R Z5078 u84 84) u90 90),(R Z7586 u116 116),(R Z1844 u40 40)⟩⟩,⟨⟨(R u65 Z422 65),Z2453,(R (R (R Z5328 u90 90) u93 93) u100 100),(R u65 Z422 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R u121 Z3045 121),Z6737,(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z3868,(R Z7093 u116 116),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R (R Z5132 u84 84) u100 100) u114 114),(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2112 121),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u65 Z22 65)⟩,⟨Z440,Z2507,(R (R (R Z5337 u90 90) u93 93) u120 120),Z440⟩,⟨(R Z964 u84 84),(R u121 Z3056 121),(R Z6746 u116 116),(R Z964 u84 84)⟩,⟨Z1566,(R (R Z4192 u86 86) u90 90),(R Z7126 u116 116),Z1566⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2207,(R (R Z5195 u86 86) u90 90),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u12 Z548 12),Z2668,(R (R Z5376 u90 90) u114 114),(R u12 Z548 12)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z3258 u125 125) u128 128),Z6799,(R (R Z1070 u86 86) u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z4940 u90 90) u100 100),Z7244,(R u65 Z1689 65)⟩⟩,⟨⟨Z247,Z2259,(R (R (R Z5223 u86 86) u93 93) u100 100),Z247⟩,⟨Z679,Z2685,(R (R Z5518 u93 93) u120 120),Z679⟩,⟨(R u71 Z1175 71),Z3579,(R Z6861 u116 116),(R u71 Z1175 71)⟩,⟨Z1773,(R (R Z5063 u84 84) u86 86),(R Z7512 u28 28),Z1773⟩⟩,⟨⟨(R u7 Z342 7),Z2413,(R (R Z5279 u86 86) u114 114),(R u7 Z342 7)⟩,⟨Z798,(R u121 Z2956 121),Z5772,Z798⟩,⟨Z1372,Z3787,Z7045,Z1372⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5083 u84 84) u90 90),(R Z7645 u28 28),(R u104 (R u71 Z2007 71) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2157 u46 46) u58 58),(R Z5160 u84 84),(R u65 Z33 65)⟩,⟨Z484,(R (R Z2582 u54 54) u58 58),(R (R Z5346 u90 90) u114 114),Z484⟩,⟨Z973,Z3071,Z6753,Z973⟩,⟨Z1598,(R (R Z4905 u84 84) u90 90),(R Z7168 u116 116),Z1598⟩⟩,⟨⟨(R u12 Z161 12),Z2238,(R (R Z5199 u86 86) u90 90),(R u12 Z161 12)⟩,⟨(R u12 Z555 12),Z2672,(R Z5385 u90 90),(R u12 Z555 12)⟩,⟨Z1088,Z3335,(R Z6808 u28 28),Z1088⟩,⟨(R u65 Z1700 65),(R (R Z4949 u90 90) u120 120),(R Z7270 u116 116),(R u65 Z1700 65)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z2269,(R (R Z5233 u86 86) u93 93),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R u117 Z2771 117) u125 125),(R (R (R Z5539 u93 93) u102 102) u120 120),(R (R Z702 u94 94) u110 110)⟩,⟨Z1203,Z3658,Z6913,Z1203⟩,⟨(R Z1814 u100 100),(R (R (R Z5070 u84 84) u86 86) u120 120),(R Z7523 u28 28),(R Z1814 u100 100)⟩⟩,⟨⟨(R u71 Z365 71),Z2431,(R (R Z5302 u86 86) u114 114),(R u71 Z365 71)⟩,⟨(R u1 Z817 1),(R u57 Z3019 57),(R (R Z5860 u114 114) u120 120),(R u1 Z817 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z3858,(R Z7072 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R (R (R Z5103 u84 84) u93 93) u100 100),(R (R Z7739 u28 28) u116 116),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2171,(R (R Z5181 u84 84) u114 114),(R u65 Z63 65)⟩,⟨(R (R Z492 u76 76) u90 90),Z2632,(R (R Z5353 u90 90) u100 100),(R (R Z492 u76 76) u90 90)⟩,⟨Z980,Z3107,(R Z6762 u116 116),Z980⟩,⟨Z1637,(R (R Z4921 u86 86) u90 90),(R Z7200 u116 116),Z1637⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R u12 Z2246 12),(R (R (R Z5205 u86 86) u90 90) u120 120),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u12 Z564 12),Z2677,(R Z5395 u90 90),(R u12 Z564 12)⟩,⟨(R u71 Z1158 71),Z3439,(R Z6819 u28 28),(R u71 Z1158 71)⟩,⟨Z1726,(R Z5015 u114 114),(R Z7466 u116 116),Z1726⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z2292 u76 76) u100 100),(R (R Z5248 u86 86) u100 100),(R u71 Z322 71)⟩,⟨(R u71 Z739 71),(R u117 Z2865 117),(R Z5670 u100 100),(R u71 Z739 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),Z3708,(R Z6980 u116 116),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨Z1822,(R (R Z5075 u84 84) u90 90),(R Z7578 u28 28),Z1822⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z2439,(R Z5319 u90 90),(R u104 (R u71 Z370 71) 104)⟩,⟨Z877,(R u57 Z3031 57),Z6733,Z877⟩,⟨(R u62 (R u30 Z1509 30) 62),Z3863,Z7084,(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R (R Z5121 u84 84) u114 114),(R (R Z7764 u28 28) u116 116),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2187 u110 110) u122 122),(R Z5186 u84 84),(R u65 Z68 65)⟩,⟨(R Z543 u76 76),(R Z2662 u116 116),(R (R Z5363 u90 90) u102 102),(R Z543 u76 76)⟩,⟨Z989,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6791 u116 116),Z989⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z4927 u86 86),(R Z7213 u116 116),(R (R Z1655 u94 94) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u12 Z2255 12),(R Z5213 u86 86),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z646 u93 93),Z2681,(R Z5411 u90 90),(R Z646 u93 93)⟩,⟨(R u71 Z1167 71),Z3546,(R Z6837 u116 116),(R u71 Z1167 71)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z5059 u84 84) u86 86) u93 93),Z7497,(R (R (R Z1761 u100 100) u102 102) u114 114)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z2344 u110 110) u125 125),(R (R Z5258 u86 86) u102 102),(R u71 Z332 71)⟩,⟨(R u71 Z748 71),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z5705 u100 100) u120 120),(R u71 Z748 71)⟩,⟨Z1358,Z3762,Z7038,Z1358⟩,⟨(R Z1897 u53 53),(R (R Z5079 u84 84) u90 90),(R (R Z7595 u28 28) u116 116),(R Z1897 u53 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5330 u90 90) u93 93),(R u65 Z424 65)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R u121 Z3046 121),(R Z6738 u28 28),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z3875,Z7096,(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R (R Z5133 u84 84) u100 100),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2115 121),(R Z5149 u84 84),(R u65 Z23 65)⟩,⟨(R u12 Z452 12),(R u57 Z2509 57),(R (R Z5338 u90 90) u93 93),(R u12 Z452 12)⟩,⟨(R Z967 u84 84),(R u121 Z3057 121),Z6749,(R Z967 u84 84)⟩,⟨Z1586,(R (R Z4200 u86 86) u93 93),(R Z7129 u28 28),Z1586⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2212,(R (R (R Z5196 u86 86) u90 90) u100 100),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u12 Z550 12),Z2669,(R (R Z5379 u90 90) u120 120),(R u12 Z550 12)⟩,⟨Z1077,(R (R Z3259 u125 125) u128 128),Z6802,Z1077⟩,⟨(R u65 Z1694 65),(R (R Z4941 u90 90) u102 102),(R (R Z7255 u28 28) u116 116),(R u65 Z1694 65)⟩⟩,⟨⟨Z267,(R u12 Z2260 12),(R (R (R Z5224 u86 86) u93 93) u102 102),Z267⟩,⟨Z683,Z2686,(R Z5519 u93 93),Z683⟩,⟨Z1182,Z3620,(R Z6867 u116 116),Z1182⟩,⟨Z1791,(R (R Z5066 u84 84) u86 86),Z7515,Z1791⟩⟩,⟨⟨(R u71 Z361 71),Z2428,(R Z5280 u86 86),(R u71 Z361 71)⟩,⟨Z799,(R u121 Z2961 121),(R Z5808 u120 120),Z799⟩,⟨Z1373,Z3789,Z7049,Z1373⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R (R Z5085 u84 84) u90 90) u120 120),(R Z7689 u28 28),(R u104 (R u71 Z2010 71) 104)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z2159 u46 46) u58 58),(R (R Z5172 u84 84) u114 114),Z35⟩,⟨(R (R Z487 u76 76) u90 90),(R (R Z2586 u54 54) u58 58),(R (R Z5349 u90 90) u120 120),(R (R Z487 u76 76) u90 90)⟩,⟨Z974,(R (R Z3092 u58 58) u64 64),(R Z6754 u28 28),Z974⟩,⟨(R Z1600 u93 93),(R (R Z4907 u84 84) u93 93),Z7191,(R Z1600 u93 93)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z2239,(R (R Z5201 u86 86) u90 90),(R (R Z189 u76 76) u100 100)⟩,⟨(R u12 Z557 12),Z2673,(R (R Z5387 u90 90) u120 120),(R u12 Z557 12)⟩,⟨(R u7 Z1132 7),Z3339,Z6811,(R u7 Z1132 7)⟩,⟨(R u65 Z1701 65),(R (R Z4967 u93 93) u100 100),(R Z7288 u116 116),(R u65 Z1701 65)⟩⟩,⟨⟨(R u71 Z319 71),Z2274,(R (R Z5234 u86 86) u93 93),(R u71 Z319 71)⟩,⟨(R (R Z704 u94 94) u110 110),Z2825,(R Z5551 u93 93),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1229 u84 84) u86 86),Z3663,(R Z6949 u28 28),(R (R Z1229 u84 84) u86 86)⟩,⟨(R Z1815 u100 100),(R (R Z5072 u84 84) u86 86),(R Z7524 u28 28),(R Z1815 u100 100)⟩⟩,⟨⟨(R u71 Z366 71),Z2433,(R Z5306 u86 86),(R u71 Z366 71)⟩,⟨(R u65 Z840 65),(R u57 Z3020 57),(R Z5866 u120 120),(R u65 Z840 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z3859,Z7078,(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R (R Z5106 u84 84) u93 93),(R Z7744 u28 28),(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2177,(R (R Z5182 u84 84) u114 114),(R u65 Z65 65)⟩,⟨(R u12 Z503 12),Z2635,(R (R Z5354 u90 90) u100 100),(R u12 Z503 12)⟩,⟨Z982,(R (R (R Z3118 u116 116) u122 122) u128 128),Z6782,Z982⟩,⟨Z1638,(R Z4922 u86 86),Z7202,Z1638⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u12 Z2249 12),(R (R Z5206 u86 86) u90 90),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u12 Z570 12) u28 28),Z2678,(R (R Z5397 u90 90) u114 114),(R (R u12 Z570 12) u28 28)⟩,⟨(R u71 Z1161 71),Z3512,(R Z6829 u28 28),(R u71 Z1161 71)⟩,⟨Z1729,(R Z5018 u120 120),Z7490,Z1729⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z2294 u76 76) u100 100),(R (R Z5249 u86 86) u100 100),(R u71 Z329 71)⟩,⟨(R u71 Z742 71),(R u117 Z2866 117),(R Z5691 u100 100),(R u71 Z742 71)⟩,⟨(R u57 Z1239 57),Z3713,(R Z6990 u116 116),(R u57 Z1239 57)⟩,⟨Z1834,(R (R (R Z5076 u84 84) u90 90) u100 100),Z7581,Z1834⟩⟩,⟨⟨(R u65 Z415 65),Z2441,(R (R Z5321 u90 90) u114 114),(R u65 Z415 65)⟩,⟨Z879,(R u57 Z3033 57),Z6734,Z879⟩,⟨(R u62 (R u30 Z1510 30) 62),Z3864,(R Z7085 u28 28),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R (R Z5127 u84 84) u100 100) u102 102),(R (R Z7766 u28 28) u116 116),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z2188 u110 110) u122 122),(R (R Z5190 u84 84) u120 120),(R u65 Z69 65)⟩,⟨(R Z544 u76 76),(R Z2663 u116 116),(R (R Z5365 u90 90) u102 102),(R Z544 u76 76)⟩,⟨(R Z992 u28 28),(R (R Z3233 u61 61) u64 64),Z6793,(R Z992 u28 28)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z4928 u86 86),Z7216,(R (R Z1656 u94 94) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2256,(R (R Z5216 u86 86) u114 114),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z649 u93 93),Z2682,(R Z5423 u93 93),(R Z649 u93 93)⟩,⟨(R u71 Z1169 71),Z3568,(R Z6844 u28 28),(R u71 Z1169 71)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5060 u84 84) u86 86),(R Z7499 u116 116),(R (R Z1762 u100 100) u114 114)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z2345 u110 110) u125 125),(R (R Z5267 u86 86) u102 102),(R u71 Z333 71)⟩,⟨(R u71 Z749 71),(R u57 Z2945 57),(R (R Z5742 u102 102) u114 114),(R u71 Z749 71)⟩,⟨(R Z1363 u28 28),Z3763,Z7040,(R Z1363 u28 28)⟩,⟨(R Z1919 u102 102),(R (R Z5080 u84 84) u90 90),(R Z7633 u28 28),(R Z1919 u102 102)⟩⟩,⟨⟨(R u65 Z427 65),(R u104 Z2485 104),(R (R Z5331 u90 90) u93 93),(R u65 Z427 65)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R u121 Z3047 121),Z6740,(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z3881,Z7103,(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2083,(R (R (R Z5135 u84 84) u100 100) u120 120),Z2083,Z2083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2121 121),(R (R Z5151 u84 84) u114 114),(R u65 Z31 65)⟩,⟨(R u12 Z453 12),(R u121 (R u117 Z2544 117) 121),(R (R Z5339 u90 90) u93 93),(R u12 Z453 12)⟩,⟨(R Z968 u84 84),(R u121 Z3058 121),Z6750,(R Z968 u84 84)⟩,⟨Z1588,(R (R Z4260 u90 90) u93 93),(R Z7130 u28 28),Z1588⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2222,(R (R (R Z5197 u86 86) u90 90) u102 102),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u12 Z551 12),Z2670,(R Z5382 u90 90),(R u12 Z551 12)⟩,⟨Z1079,(R (R Z3260 u125 125) u128 128),(R Z6804 u116 116),Z1079⟩,⟨(R u65 Z1695 65),(R Z4944 u90 90),Z7261,(R u65 Z1695 65)⟩⟩,⟨⟨Z268,(R u12 Z2261 12),(R (R (R Z5229 u86 86) u93 93) u114 114),Z268⟩,⟨Z689,(R u118 (R u117 Z2748 117) 118),(R (R Z5523 u93 93) u100 100),Z689⟩,⟨Z1195,Z3644,(R Z6879 u116 116),Z1195⟩,⟨Z1805,(R (R (R Z5067 u84 84) u86 86) u114 114),Z7518,Z1805⟩⟩,⟨⟨(R u71 Z363 71),Z2429,(R (R Z5292 u86 86) u114 114),(R u71 Z363 71)⟩,⟨Z800,(R u121 Z2963 121),(R (R Z5854 u114 114) u120 120),Z800⟩,⟨Z1427,Z3829,(R Z7051 u116 116),Z1427⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5087 u84 84) u90 90),(R Z7690 u28 28),(R u104 (R u71 Z2012 71) 104)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2160 u58 58),(R (R Z5178 u84 84) u114 114),(R u1 Z41 1)⟩,⟨(R (R Z489 u76 76) u90 90),Z2613,(R Z5350 u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z976,(R (R (R Z3093 u28 28) u58 58) u64 64),Z6756,Z976⟩,⟨(R Z1605 u93 93),(R Z4911 u84 84),(R Z7192 u28 28),(R Z1605 u93 93)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z2241,(R (R (R Z5202 u86 86) u90 90) u114 114),(R (R Z190 u84 84) u100 100)⟩,⟨(R u12 Z559 12),Z2675,(R Z5389 u90 90),(R u12 Z559 12)⟩,⟨(R u7 Z1135 7),Z3372,Z6814,(R u7 Z1135 7)⟩,⟨Z1723,(R Z4969 u93 93),(R Z7409 u116 116),Z1723⟩⟩,⟨⟨(R u71 Z320 71),Z2280,(R (R Z5241 u86 86) u114 114),(R u71 Z320 71)⟩,⟨(R u71 Z733 71),Z2830,(R Z5564 u93 93),(R u71 Z733 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),Z3672,(R Z6957 u116 116),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z1817,(R (R Z5073 u84 84) u90 90),(R (R Z7529 u28 28) u116 116),Z1817⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z2435,(R (R Z5313 u90 90) u93 93),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u65 Z849 65),(R u57 Z3022 57),(R Z6721 u28 28),(R u65 Z849 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z3861,(R Z7080 u116 116),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u71 Z2022 71),(R (R Z5107 u84 84) u93 93),(R (R Z7746 u28 28) u116 116),(R u71 Z2022 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z2183 u110 110) u122 122),(R (R Z5184 u84 84) u120 120),(R u65 Z66 65)⟩,⟨(R Z540 u76 76),(R Z2660 u116 116),(R (R Z5358 u90 90) u100 100),(R Z540 u76 76)⟩,⟨Z983,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6783 u28 28),Z983⟩,⟨Z1649,(R (R Z4923 u86 86) u93 93),Z7204,Z1649⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u12 Z2251 12),(R (R Z5207 u86 86) u90 90),(R u7 (R u1 Z206 1) 7)⟩,⟨Z629,Z2679,(R (R (R Z5405 u90 90) u114 114) u120 120),Z629⟩,⟨(R u71 Z1163 71),Z3517,Z6832,(R u71 Z1163 71)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5046 u114 114),(R Z7491 u28 28),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩⟩,⟨⟨(R u71 Z330 71),Z2295,(R (R Z5251 u86 86) u100 100),(R u71 Z330 71)⟩,⟨(R u71 Z745 71),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u71 Z745 71)⟩,⟨(R u57 Z1248 57),Z3715,(R Z6993 u28 28),(R u57 Z1248 57)⟩,⟨(R Z1839 u40 40),(R (R (R Z5077 u84 84) u90 90) u102 102),Z7584,(R Z1839 u40 40)⟩⟩,⟨⟨(R u65 Z418 65),Z2449,(R (R Z5327 u90 90) u93 93),(R u65 Z418 65)⟩,⟨Z882,(R u57 Z3034 57),Z6735,Z882⟩,⟨(R u62 (R u30 Z1513 30) 62),Z3866,Z7087,(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R Z5128 u84 84) u100 100),(R (R Z7768 u28 28) u116 116),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2189,(R (R Z5193 u86 86) u90 90),(R u65 Z70 65)⟩,⟨Z545,(R Z2664 u116 116),(R (R (R Z5367 u90 90) u102 102) u114 114),Z545⟩,⟨(R Z994 u28 28),(R (R Z3234 u61 61) u64 64),Z6795,(R Z994 u28 28)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z4931 u86 86) u114 114),Z7223,(R (R Z1658 u94 94) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u12 Z2257 12),(R Z5221 u86 86),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z651 u93 93),Z2683,Z5465,(R Z651 u93 93)⟩,⟨(R u71 Z1172 71),Z3572,(R (R Z6846 u28 28) u116 116),(R u71 Z1172 71)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z5061 u84 84) u86 86) u100 100),(R Z7502 u28 28),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩⟩,⟨⟨Z334,Z2404,(R Z5268 u86 86),Z334⟩,⟨(R u71 Z751 71),(R u57 Z2946 57),Z5753,(R u71 Z751 71)⟩,⟨(R Z1364 u28 28),Z3776,Z7042,(R Z1364 u28 28)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5081 u84 84) u90 90),(R Z7641 u116 116),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩⟩,⟨⟨(R u65 Z428 65),(R u104 Z2498 104),(R (R Z5332 u90 90) u93 93),(R u65 Z428 65)⟩,⟨Z917,(R u121 Z3048 121),Z6741,Z917⟩,⟨(R u62 (R u30 Z1520 30) 62),Z3883,(R Z7105 u116 116),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2089 57),(R (R Z5136 u84 84) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10324 ok10324)
