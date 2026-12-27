import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 116555346771992) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 981890277923356724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9003074085041039229092) (lf 828759098526138390) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9739988966106397196292) (lf 85770966892568) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020251149) (lf 7084387479601361141788) (lf 3020251149) (lf 3020251149)) (node (lf 16174948559) (lf 8265096208204882935862) (lf 16174948559) (lf 16174948559)) (node (lf 15906676941) (lf 1044942878038360132) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422724115) (lf 119852807651339) (lf 3422724115) (lf 3422724115)) (node (lf 828762948696850582) (lf 1026938369496236072) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122609976631447) (lf 8412679184486756958292) (lf 122609976631447) (lf 122609976631447)) (lf 7986798679)) (node (node (lf 85232590831888008332066826) (lf 837755296490422296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953940565911115702276) (lf 954875276826345516) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 53332690001951) (lf 5534689831825006821388) (lf 53332690001951) (lf 53332690001951)) (lf 3162395))) (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 15302172834) (lf 126451891093528) (lf 15302172834) (lf 15302172834)) (node (lf 121509793849541) (lf 981901273039798324) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108608643239) (lf 8560036937906308562980) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000833945388945089052676) (lf 85770967089180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 8043744272225569259548) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 8043645209526441345082) (lf 5839151123) (lf 5839151123)) (lf 1080995317645164718)) (node (node (lf 46732801122323) (lf 1008906381149601846) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550815898) (lf 126451891093544) (lf 12550815898) (lf 12550815898)) (node (lf 66526963769431) (lf 1008923972329013334) (lf 66526963769431) (lf 66526963769431)) (lf 16376496348)) (node (node (lf 1946329101) (lf 102258474057752) (lf 1946329101) (lf 1946329101)) (node (lf 12027664488512300269574) (lf 1026938369496236076) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 14967070879) (lf 7305586270103599759372) (lf 14967070879) (lf 14967070879)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 918820090991181852) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854109071898083468) (lf 1035947767908483124) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8781695141208057757862) (lf 7969786164642314584102) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433745) (lf 3490021387) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 7113900072) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522516036) (lf 8043735284817523802176) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 132507057856721)) (node (node (lf 116558232961156) (lf 1035933476472012864) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576148527) (lf 8053489708) (lf 34638576148527) (lf 34638576148527)) (node (lf 1794139) (lf 1103472078591655956) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 6375858207) (lf 117653515960344) (lf 6375858207) (lf 6375858207)) (node (lf 14027382921) (lf 1035953265466703916) (lf 14027382921) (lf 14027382921)) (node (lf 15101272273) (lf 7674737324360576057356) (lf 15101272273) (lf 15101272273)) (lf 3277119))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (node (lf 10920940892388331929636) (lf 981870486713958428) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893198023) (lf 8053932084) (lf 13893198023) (lf 13893198023)) (node (lf 13282196222757368004648) (lf 891813892698193962) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3288473609) (lf 9060679724) (lf 3288473609) (lf 3288473609)) (node (lf 92484965266054652776169490) (lf 1035927976698888232) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106488855) (lf 1026926275271098432) (lf 48934106488855) (lf 48934106488855)) (lf 2023669)) (node (node (lf 118209782210711) (lf 1035945571099918422) (lf 118209782210711) (lf 118209782210711)) (node (lf 13624713411) (lf 981886979388424236) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 6494001586253917896712) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244303)) (node (node (lf 123158188507292) (lf 1008911876090232856) (lf 123158188507292) (lf 123158188507292)) (node (lf 1044949476048404616) (lf 100062672109620) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1876069) (lf 7969741118750436147220) (lf 1876069) (lf 1876069)) (lf 3162443)))) (node (node (node (node (lf 548869) (lf 3227993) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1008923970718318616) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 105560230330420) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892455) (lf 7305793441184017317910) (lf 1892455) (lf 1892455))) (node (node (lf 79174032212100) (lf 3489857547) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 8855274910680699322396) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 8412679167994082541622) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929871) (lf 936859785516154954) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 126452897726516) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685179542) (lf 1035947767908483112) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804653068439) (lf 963886876543598676) (lf 135804653068439) (lf 135804653068439)) (lf 2023639)) (node (node (lf 102814874558611) (lf 85769020735512) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182403) (lf 112157300195372) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913153249393756454942) (lf 6272559594774731063308) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293467))) (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 15302172804) (lf 85765396955164) (lf 15302172804) (lf 15302172804)) (node (lf 130305886871693) (lf 116555346772020) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805324288199) (lf 7969786163542802956324) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7526974222789667537028) (lf 9060057128) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 8855464061865049227292) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 8265096210403906191418) (lf 14698586323) (lf 14698586323)) (lf 62129856716849)) (node (node (lf 46732801155093) (lf 100064618807350) (lf 46732801155093) (lf 46732801155093)) (node (lf 532539) (lf 100059182432300) (lf 532539) (lf 532539)) (node (lf 53332287332377) (lf 117655798104150) (lf 53332287332377) (lf 53332287332377)) (lf 1949918)) (node (node (lf 86322065875085) (lf 119852807585816) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 117655797940268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843297) (lf 828753600296828940) (lf 1843297) (lf 1843297)) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 1008892084880769052) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 1026943867054456884) (lf 6376005711) (lf 6376005711)) (node (lf 1908841) (lf 891813892429758502) (lf 1908841) (lf 1908841))) (node (node (lf 1695883) (lf 102263909990444) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 102258474123304) (lf 105564995960976) (lf 105564995960976)) (node (lf 117112149942421) (lf 8855392024062220468288) (lf 117112149942421) (lf 117112149942421)) (lf 1085498367919587536)) (node (node (lf 30238247673875) (lf 963882479503720524) (lf 30238247673875) (lf 30238247673875)) (node (lf 11732412989545260630046) (lf 954863182198259756) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1558297154224209946) (lf 5460866824533992112136) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227913)) (node (node (lf 10671579287) (lf 126450682724376) (lf 10671579287) (lf 10671579287)) (node (lf 14564335813) (lf 126451891093548) (lf 14564335813) (lf 14564335813)) (node (lf 7181475939) (lf 828747003763834900) (lf 7181475939) (lf 7181475939)) (lf 3547567))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 85769020932124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 8412553067204515938358) (lf 16040714439) (lf 16040714439)) (node (lf 15638257893) (lf 8560262121186212380714) (lf 15638257893) (lf 15638257893))) (node (node (lf 1187981) (lf 102263909990452) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 1080966172666970152) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 7896161338824648720460) (lf 52232641372183) (lf 52232641372183)) (lf 2023635)) (node (node (lf 963870386419851398) (lf 1035947770123173978) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14161600707) (lf 102261695397932) (lf 14161600707) (lf 14161600707)) (node (lf 14832853149) (lf 8781397851398063046664) (lf 14832853149) (lf 14832853149)) (lf 3178773)) (node (node (lf 1335331) (lf 105561169854488) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 918836583665713204) (lf 1663051) (lf 1663051)) (node (lf 1603338648727339044) (lf 909828289731313684) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342667)))) (node (node (node (node (lf 548875) (lf 3391835) (lf 548875) (lf 548875)) (node (lf 29140078370853) (lf 1080981565829988376) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 963882476215304244) (lf 42336231399437) (lf 42336231399437)) (node (lf 56631493189671) (lf 8560262110191096102934) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 614411) (lf 112159246352408) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 7896161312436369653788) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 8412697182392592056374) (lf 15101206673) (lf 15101206673)) (node (lf 13503521126143398363182) (lf 1044953873154637912) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013723795) (lf 8053489671) (lf 12013723795) (lf 12013723795)) (node (lf 1515702) (lf 1080987063388209192) (lf 1515702) (lf 1515702)) (node (lf 9076798002144061571222) (lf 8855446078252865290324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577650871)) (node (node (lf 120409073868947) (lf 3489988632) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295801989) (lf 981901273039798316) (lf 14295801989) (lf 14295801989)) (node (lf 123710025195727) (lf 7231790286609372577804) (lf 123710025195727) (lf 123710025195727)) (lf 3162407))) (node (node (node (lf 1597579) (lf 3424613) (lf 1597579) (lf 1597579)) (node (lf 30239724216359) (lf 1035913683047612444) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323533) (lf 1008923970718318644) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407143526567) (lf 936849888569327652) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 253969) (lf 116557292929064) (lf 253969) (lf 253969)) (node (lf 26941055115281) (lf 3490021416) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134467) (lf 8855401027962940342330) (lf 14430134467) (lf 14430134467)) (lf 1657386792661942320)) (node (node (lf 83417800140907063963435012) (lf 963872583899070522) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532533) (lf 116553870114860) (lf 532533) (lf 532533)) (node (lf 12691900403601495457816) (lf 1035951067651424352) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3195139)) (node (node (lf 121506572181645) (lf 7113900056) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503909063) (lf 119853881704492) (lf 15503909063) (lf 15503909063)) (node (lf 193520556769360) (lf 8560081960708442816524) (lf 193520556769360) (lf 193520556769360)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 1080949679992438812) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 123153356161076) (lf 7449731147) (lf 7449731147)) (node (lf 66528037642343) (lf 999900283486847014) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433759) (lf 112155286667275) (lf 1433759) (lf 1433759)) (node (lf 131954281685136) (lf 117653515960360) (lf 131954281685136) (lf 131954281685136)) (node (lf 9003002018649834406084) (lf 8412679173491640680512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1085497268139327664)) (node (node (lf 47832447000599) (lf 963886877550231636) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953518256) (lf 1026920777309929516) (lf 12953518256) (lf 12953518256)) (node (lf 122610245066955) (lf 828744803935240200) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 15100797085) (lf 864791188308672536) (lf 15100797085) (lf 15100797085)) (node (lf 14564237449) (lf 864791188308672564) (lf 14564237449) (lf 14564237449)) (node (lf 6913024067) (lf 738671706910261268) (lf 6913024067) (lf 6913024067)) (lf 3260741))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 95668988559498) (lf 7822239228152575868956) (lf 95668988559498) (lf 95668988559498)) (node (lf 62128917192781) (lf 7822284278442500816950) (lf 62128917192781) (lf 62128917192781)) (node (lf 61030076604459) (lf 1044936280431722544) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 112159514787892) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 105561169854504) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1008918474770874444) (lf 119311441748167) (lf 119311441748167)) (lf 1728691)) (node (node (lf 48929945346057) (lf 1035951068926492768) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 963875879145439276) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 8560081958509419560968) (lf 14832804045) (lf 14832804045)) (lf 3326229)) (node (node (lf 2886000675) (lf 1026932871938015256) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1026922976333217844) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108474425509) (lf 7674728321559367811092) (lf 128108474425509) (lf 128108474425509)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211615) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 1035951066443415576) (lf 55528357404677) (lf 55528357404677)) (node (lf 114912724082885) (lf 112157300195380) (lf 114912724082885) (lf 114912724082885)) (node (lf 108203214755541699262988326) (lf 1044936278955327514) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1663115) (lf 119856096296984) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 8486457122796149047324) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 8486511180285328752694) (lf 1728595) (lf 1728595)) (lf 16175194319)) (node (node (lf 7748434236364146507923) (lf 864791193073483830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 1080989262411497512) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 8486484176279750525014) (lf 1777753) (lf 1777753)) (lf 206716307046488)) (node (node (lf 8043618172539877081226) (lf 125351036780568) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182341) (lf 1080980466318344236) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321375) (lf 7969660049559096819724) (lf 15101321375) (lf 15101321375)) (lf 3309863))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 85765396987932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8117504253868195217548) (lf 1080981565829988404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407143297191) (lf 8560262117887677497380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81605370723245044590002182) (lf 131948911853579) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446953) (lf 117653515894824) (lf 62126769446953) (lf 62126769446953)) (node (lf 8043744303020015894674) (lf 8486529196882861523002) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 132507192107185)) (node (node (lf 117108525670533) (lf 102263910383674) (lf 117108525670533) (lf 117108525670533)) (node (lf 434205) (lf 125351036878892) (lf 434205) (lf 434205)) (node (lf 14564384981) (lf 125352379498596) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 4228112411) (lf 102258474123288) (lf 4228112411) (lf 4228112411)) (node (lf 15637995717) (lf 1035951066443415596) (lf 15637995717) (lf 15637995717)) (node (lf 15101321433) (lf 936849886958714892) (lf 15101321433) (lf 15101321433)) (lf 3522869))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 864776894657495068) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 125352379449396) (lf 14027448523) (lf 14027448523)) (node (lf 62129454227497) (lf 8560262118987189125158) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 117656804573228) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 126450682724392) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834291348) (lf 8412697187890150195264) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 811091)) (node (node (lf 84023517546408279848181766) (lf 116557293224020) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5033746499) (lf 100063611633708) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867210) (lf 828752500516749320) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293453)) (node (node (lf 15101075613) (lf 1008908577555300376) (lf 15101075613) (lf 15101075613)) (node (lf 15638077577) (lf 981884780365135924) (lf 15638077577) (lf 15638077577)) (node (lf 15369789635) (lf 7674584206371291693076) (lf 15369789635) (lf 15369789635)) (lf 3227975))) (node (node (node (lf 22541129293829) (lf 3219847) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288703019) (lf 8486322014807327686684) (lf 3288703019) (lf 3288703019)) (node (lf 12396716473473078771728) (lf 8412580088802280210486) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1630363545428901930) (lf 118759604551742) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14027202705) (lf 117656804573236) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 1008922871206674472) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 112158239965260) (lf 135804250415303) (lf 135804250415303)) (lf 2023543)) (node (node (lf 1269787) (lf 126452897874022) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 1035933474257109036) (lf 55531042021381) (lf 55531042021381)) (node (lf 1826911) (lf 1044936277747367944) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 12013838499) (lf 981901273039798296) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 102262634922036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130307766132901) (lf 7305649325995941199894) (lf 130307766132901) (lf 130307766132901)) (lf 3375445))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1080980466318344216) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1008911876090232884) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9003056068993060733092) (lf 909828289865531414) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9740061023700435124228) (lf 9060057112) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288703013) (lf 7896044218846057807900) (lf 3288703013) (lf 3288703013)) (node (lf 15101206733) (lf 954863184614424630) (lf 15101206733) (lf 15101206733)) (node (lf 131957302001868) (lf 972886383511928902) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1812127763) (lf 119856096297012) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685277862) (lf 1035945568885194792) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 118211661586583) (lf 8486466160781729382484) (lf 118211661586583) (lf 118211661586583)) (lf 7986798647)) (node (node (lf 85232590957989897410068490) (lf 981870486713761816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295802051) (lf 963882476215304236) (lf 14295802051) (lf 14295802051)) (node (lf 52232909938767) (lf 5682263784414951669772) (lf 52232909938767) (lf 52232909938767)) (lf 3195163))) (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 8053932056) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871749) (lf 1008922871206674484) (lf 130305886871749) (lf 130305886871749)) (node (lf 135805726957799) (lf 8781397866791225835556) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017446539126980612) (lf 819740903148535836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 8486511165991677591580) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 8486421110491804434490) (lf 6107586627) (lf 6107586627)) (lf 1974385)) (node (node (lf 29139004497941) (lf 1035927978913873974) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550750362) (lf 131948912394280) (lf 12550750362) (lf 12550750362)) (node (lf 53332287348761) (lf 1026938370838528086) (lf 53332287348761) (lf 53332287348761)) (lf 16510730462)) (node (node (lf 10537361557) (lf 105557411594264) (lf 10537361557) (lf 10537361557)) (node (lf 12027736546106338197510) (lf 1035945568885194796) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 14967038159) (lf 7969669056758351577100) (lf 14967038159) (lf 14967038159)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 954848888547016732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 119853881704500) (lf 1695823) (lf 1695823)) (node (lf 9076843046387410583718) (lf 8560081975002093977638) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695889) (lf 9328558124) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491159056) (lf 131948911886376) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531272257522515988) (lf 8265096213702441074752) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 132507057856689)) (node (node (lf 954848892909928580) (lf 105562176831552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 96111964126363120197550110) (lf 837769590141796396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 134702523793446) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 1302683) (lf 119852807651352) (lf 1302683) (lf 1302683)) (node (lf 15638143175) (lf 125351439925292) (lf 15638143175) (lf 15638143175)) (node (lf 1013431976714764496) (lf 8560262104693537964044) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3309887))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1008892084880834588) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 131949449314356) (lf 14966972619) (lf 14966972619)) (node (lf 13282196226605860044840) (lf 1044936280029069354) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5435957257) (lf 9329115180) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 100063611633704) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470535) (lf 8855464081656258527296) (lf 52232641470535) (lf 52232641470535)) (lf 2007251)) (node (node (lf 819742003734659206) (lf 117656804737110) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161584323) (lf 1008908577555300396) (lf 14161584323) (lf 14161584323)) (node (lf 15101305051) (lf 828753600028393480) (lf 15101305051) (lf 15101305051)) (lf 3260687)) (node (node (lf 1008911880251736208) (lf 1026926274868150296) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1044953874094915720) (lf 1080963973643681844) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 55531981545509) (lf 6494019607249497178132) (lf 55531981545509) (lf 55531981545509)) (lf 3195211)))) (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 1026938369496236056) (lf 29139809902627) (lf 29139809902627)) (node (lf 1679437) (lf 1080969471201902644) (lf 1679437) (lf 1679437)) (node (lf 61029942616135) (lf 7674737329858134196246) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 106507) (lf 9328558104) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 8265006121918684200988) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 8486466144289054965814) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856897071) (lf 972888582535184458) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013707411) (lf 126450682724363) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1080983764853276712) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135804116066455) (lf 981901275053113428) (lf 135804116066455) (lf 135804116066455)) (lf 2023607)) (node (node (lf 120407060603027) (lf 1080949679992307736) (lf 120407060603027) (lf 120407060603027)) (node (lf 14295867589) (lf 1080976068271767596) (lf 14295867589) (lf 14295867589)) (node (lf 12913153249393488019486) (lf 6493920523659648335884) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326235))) (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 837755296490520604) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 1080980466318344244) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805324288167) (lf 8560081973902582349860) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918813498284261508) (lf 9060122664) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189365801) (lf 1035913683316555804) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916739) (lf 8043744288718243676218) (lf 14295916739) (lf 14295916739)) (lf 62129454063665)) (node (node (lf 46731190509573) (lf 864793392096739386) (lf 46731190509573) (lf 46731190509573)) (node (lf 483381) (lf 102258474123308) (lf 483381) (lf 483381)) (node (lf 66526426865689) (lf 8486511200076538052698) (lf 66526426865689) (lf 66526426865689)) (lf 16510730462)) (node (node (lf 10537312397) (lf 123151745122328) (lf 10537312397) (lf 10537312397)) (node (lf 15503777987) (lf 1008926169741606956) (lf 15503777987) (lf 15503777987)) (node (lf 53332690018385) (lf 8560036924712169029644) (lf 53332690018385) (lf 53332690018385)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1026906483658686492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 1035951066443415604) (lf 7449747535) (lf 7449747535)) (node (lf 62129454243941) (lf 909828290939273254) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302663) (lf 105557411594247) (lf 1302663) (lf 1302663)) (node (lf 131954281685166) (lf 105557411659816) (lf 131954281685166) (lf 131954281685166)) (node (lf 121510599237781) (lf 954868682172563520) (lf 121510599237781) (lf 121510599237781)) (lf 1085498367919587504)) (node (node (lf 47830433718291) (lf 1008918475777507404) (lf 47830433718291) (lf 47830433718291)) (node (lf 1581121) (lf 963870381587218476) (lf 1581121) (lf 1581121)) (node (lf 1558295504352788506) (lf 828739306377019400) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260681)) (node (node (lf 14966579355) (lf 7113965592) (lf 14966579355) (lf 14966579355)) (node (lf 15638077637) (lf 8053932076) (lf 15638077637) (lf 15638077637)) (node (lf 6778806339) (lf 6272631656766815633428) (lf 6778806339) (lf 6778806339)) (lf 3178821))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 1080949679992504348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 8486340043499488362550) (lf 16040845519) (lf 16040845519)) (node (lf 16175145191) (lf 882806693846089776) (lf 16175145191) (lf 16175145191))) (node (node (lf 11879456909) (lf 105562176487476) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 981890277923356712) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 8265096220299510841420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023603)) (node (node (lf 7896026205551422750854) (lf 119855828107354) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235342531) (lf 1080966172666970156) (lf 15235342531) (lf 15235342531)) (node (lf 15101305045) (lf 828755799051681800) (lf 15101305045) (lf 15101305045)) (lf 3195157)) (node (node (lf 2617548835) (lf 954875276826345496) (lf 2617548835) (lf 2617548835)) (node (lf 50033081294923) (lf 954865381221548084) (lf 50033081294923) (lf 50033081294923)) (node (lf 1603336999258325028) (lf 972878684514615316) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375437)))) (node (node (node (node (lf 286739) (lf 3440987) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 117655797940248) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 981896874993221684) (lf 44535388872717) (lf 44535388872717)) (node (lf 65428391780423) (lf 828753601236353050) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1155211) (lf 116557292929048) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 8043735265026314502172) (lf 4228243499) (lf 4228243499)) (node (lf 16174948497) (lf 8486484158687564480566) (lf 16174948497) (lf 16174948497)) (node (lf 13503516619794991923246) (lf 1071975470918910040) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161207443) (lf 9060679732) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 123153356161064) (lf 12886417590) (lf 12886417590)) (node (lf 9076770979996205891734) (lf 1008922872817385556) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1693419988264484952)) (node (node (lf 6862900449933387776138) (lf 102258474024984) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15369543813) (lf 1008922871206674476) (lf 15369543813) (lf 15369543813)) (node (lf 15101321435) (lf 7305577262904345001996) (lf 15101321435) (lf 15101321435)) (lf 3211559))) (node (node (node (lf 1335443) (lf 3457381) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 85769020833820) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 1026938369496236084) (lf 121509793800333) (lf 121509793800333)) (node (lf 127008828350631) (lf 972878685588357156) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 117656804573224) (lf 647185) (lf 647185)) (node (lf 62125695672361) (lf 102258474057768) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134419) (lf 8412697184591615311930) (lf 14430134419) (lf 14430134419)) (lf 1657386792259289136)) (node (node (lf 83418980732527781374738436) (lf 981886982408585274) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532525) (lf 117653515960364) (lf 532525) (lf 532525)) (node (lf 12691900407449987498008) (lf 1080987063925211232) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3227907)) (node (node (lf 990878240020267148) (lf 131948911886360) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466157489704943750) (lf 1080983764853276716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025212121) (lf 882806691430170636) (lf 123710025212121) (lf 123710025212121)) (lf 3277107))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 85769960390684) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 1035953265466703924) (lf 6375989319) (lf 6375989319)) (node (lf 62129454243881) (lf 1044936279760633894) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1695903) (lf 116553870049287) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 119852807651368) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 963875880487796800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 974947)) (node (node (lf 47832446984211) (lf 1008922873824018516) (lf 47832446984211) (lf 47832446984211)) (node (lf 1597507) (lf 1035927976698888236) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 7305586267904576503816) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 15101075615) (lf 864793387331960856) (lf 15101075615) (lf 15101075615)) (node (lf 15637979273) (lf 918834384642424884) (lf 15637979273) (lf 15637979273)) (node (lf 6913024035) (lf 7231862348601457147924) (lf 6913024035) (lf 6913024035)) (lf 3342661))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 102266259726474) (lf 7896026204447548293148) (lf 102266259726474) (lf 102266259726474)) (node (lf 62128917192721) (lf 7896071254737473241142) (lf 62128917192721) (lf 62128917192721)) (node (lf 58830516477995) (lf 1071957878195994672) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14026940553) (lf 116557292929076) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 1035940071326973992) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 1026932873280389196) (lf 119311441748119) (lf 119311441748119)) (lf 1108019663920054450)) (node (node (lf 48929945329673) (lf 123154362876000) (lf 48929945329673) (lf 48929945329673)) (node (lf 55530505150531) (lf 981890277923356716) (lf 55530505150531) (lf 55530505150531)) (node (lf 14832803997) (lf 8781442887394336833544) (lf 14832803997) (lf 14832803997)) (lf 3162391)) (node (node (lf 3422904355) (lf 1035940071326973976) (lf 3422904355) (lf 3422904355)) (node (lf 58829979607107) (lf 1035930175722176564) (lf 58829979607107) (lf 58829979607107)) (node (lf 130307497681093) (lf 7674755343157132083220) (lf 130307497681093) (lf 130307497681093)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3277151) (lf 1106053) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 1080987063388209176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301387) (lf 1080976068271767604) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214782563847118569510) (lf 6494001601647080685604) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1155085) (lf 125353654517784) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 954848890023739420) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1008906380142968886) (lf 5839167571) (lf 5839167571)) (lf 16175194287)) (node (node (lf 1220629) (lf 954863185621057590) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 125352379449384) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 981902374564741206) (lf 53332287348821) (lf 53332287348821)) (lf 2007277)) (node (node (lf 1286173) (lf 131948911853592) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 116556286296108) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967070935) (lf 8191020978444014092300) (lf 14967070935) (lf 14967070935)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 819740897712635932) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707800064226900869260) (lf 117655797940276) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 135805189808295) (lf 8781695104366632828964) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187979) (lf 9060679720) (lf 1187979) (lf 1187979)) (node (lf 62125695639569) (lf 119852807585832) (lf 62125695639569) (lf 62125695639569)) (node (lf 1744981) (lf 1026922977675739194) (lf 1744981) (lf 1744981)) (lf 132507192074449)) (node (node (lf 85771907383428) (lf 102263642062906) (lf 85771907383428) (lf 85771907383428)) (node (lf 368669) (lf 126450682724396) (lf 368669) (lf 368669)) (node (lf 15101272279) (lf 1080989262948466788) (lf 15101272279) (lf 15101272279)) (lf 3326211)) (node (node (lf 6375596059) (lf 105557411659800) (lf 6375596059) (lf 6375596059)) (node (lf 13356277897) (lf 123152416636972) (lf 13356277897) (lf 13356277897)) (node (lf 15101321425) (lf 972878683977744396) (lf 15101321425) (lf 15101321425)) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 918820090991247388) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027448519) (lf 126450951569460) (lf 14027448519) (lf 14027448519)) (node (lf 66527500738601) (lf 8781695105466144456742) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1140957193) (lf 119855827861548) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 7113965608) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 8855419045659984740416) (lf 1761367) (lf 1761367)) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 981902375571374166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5570617411) (lf 864793387331960876) (lf 5570617411) (lf 5570617411)) (node (lf 999920078253867162) (lf 7969732104954111623176) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326221)) (node (node (lf 15101075601) (lf 1035930175722176536) (lf 15101075601) (lf 15101075601)) (node (lf 15638143113) (lf 1008906378532012084) (lf 15638143113) (lf 15638143113)) (node (lf 15369789603) (lf 7969732111551181389844) (lf 15369789603) (lf 15369789603)) (lf 3260743))) (node (node (node (lf 22541666164741) (lf 3416479) (lf 22541666164741) (lf 22541666164741)) (node (lf 26941055131661) (lf 819740901202378780) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448525) (lf 864791191127326774) (lf 14027448525) (lf 14027448525)) (node (lf 1630361895557480490) (lf 127555697705022) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 117653515960331) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1080980466318344232) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1080976068808933452) (lf 119311441649815) (lf 119311441649815)) (lf 8121147495)) (node (node (lf 50031738724379) (lf 85764591550488) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953868503918561476612) (lf 105560230330412) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690034775) (lf 1071957875511640072) (lf 53332690034775) (lf 53332690034775)) (lf 3293463)) (node (node (lf 15235063971) (lf 1008922871206674456) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 918839882200645684) (lf 113813212455107) (lf 113813212455107)) (node (lf 128108474179749) (lf 828753600967917590) (lf 128108474179749) (lf 128108474179749)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 116556286296088) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 1026926274868150324) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9003074083391570215076) (lf 972878684648833046) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9740061028098481635332) (lf 3489857543) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 26941055082509) (lf 8486340029205837201436) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 8043744286519220420662) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 1044943977549987910) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 123154362794036) (lf 3422773267) (lf 3422773267)) (node (lf 1107986675685277846) (lf 1080981565829988392) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135804653068487) (lf 963886875604074580) (lf 135804653068487) (lf 135804653068487)) (lf 7986667575)) (node (node (lf 102815008792731) (lf 1026906483658555416) (lf 102815008792731) (lf 102815008792731)) (node (lf 15369543875) (lf 1008918473160097836) (lf 15369543875) (lf 15369543875)) (node (lf 12913153249393756520526) (lf 6051198665889813790732) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3244315))) (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 131949449314328) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 1026937269984591924) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407277777095) (lf 8560054952304818077732) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112710479126669) (lf 963856091224653852) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 1008892085552283676) (lf 16040452267) (lf 16040452267)) (node (lf 6107586579) (lf 918836585679126586) (lf 6107586579) (lf 6107586579)) (lf 62129856913489)) (node (node (lf 46731190542357) (lf 100064618692662) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816283967642) (lf 8053932072) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426882073) (lf 8855473100950141190230) (lf 66526426882073) (lf 66526426882073)) (lf 2015470)) (node (node (lf 10537361549) (lf 116553870049304) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504384708614) (lf 117654858416172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 14967038111) (lf 828752500785184780) (lf 14967038111) (lf 14967038111)) (lf 3260715))) (node (node (node (lf 1409392645) (lf 3391851) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 963856087935975452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 1080983764853276724) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266164902) (lf 101166210334758) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302667) (lf 100064618266668) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 8053424168) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531270608053633044) (lf 8412670166292385923136) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 132507057660081)) (node (node (lf 116558702747780) (lf 1080969472745799744) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732417495893935505438) (lf 864791188308672556) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1558297154224275530) (lf 134704671424600) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178761)) (node (node (lf 1302679) (lf 123151745187864) (lf 1302679) (lf 1302679)) (node (lf 14564253833) (lf 1080989262411497516) (lf 14564253833) (lf 14564253833)) (node (lf 1859683) (lf 828744804740546580) (lf 1859683) (lf 1859683)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 1026906483658752028) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 7527109351664846848054) (lf 16040714443) (lf 16040714443)) (node (lf 13282196226605860028456) (lf 1071957877793341482) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5436219409) (lf 100064618266676) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1026922976333217832) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 1035933474525855808) (lf 47834326425623) (lf 47834326425623)) (lf 2007219)) (node (node (lf 963857191810515078) (lf 117656804851798) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235326147) (lf 1026922976333217836) (lf 15235326147) (lf 15235326147)) (node (lf 14832853205) (lf 7969741112153366380552) (lf 14832853205) (lf 14832853205)) (lf 3293455)) (node (node (lf 123158188507280) (lf 105560230330392) (lf 123158188507280) (lf 123158188507280)) (node (lf 1044953874766020744) (lf 100063611633716) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 57731139018789) (lf 828759098391920660) (lf 57731139018789) (lf 57731139018789)) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3342681) (lf 155659) (lf 155659)) (node (lf 55528088969251) (lf 1035945568885194776) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535388921925) (lf 105561169854516) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029942616103) (lf 7969903249436533407766) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 221195) (lf 100064618266648) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 864776897476165660) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579089) (lf 8855401025763917086774) (lf 132505178579089) (lf 132505178579089)) (node (lf 110620845065368920025317422) (lf 1044946176573243466) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 9060565044) (lf 14161191059) (lf 14161191059)) (node (lf 12886417590) (lf 119854821228584) (lf 12886417590) (lf 12886417590)) (node (lf 9076798002144061571270) (lf 8486511196778003169364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577781975)) (node (node (lf 120409073885339) (lf 85769960259608) (lf 120409073885339) (lf 120409073885339)) (node (lf 15369609413) (lf 112158239719468) (lf 15369609413) (lf 15369609413)) (node (lf 12913148743045081579550) (lf 828743704692031500) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178789))) (node (node (node (lf 1204363) (lf 3375461) (lf 1204363) (lf 1204363)) (node (lf 30239321546787) (lf 1008892084880736284) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724033677) (lf 116556286296116) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608413863) (lf 8781442902787499622436) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918820095555379338) (lf 100059182333963) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 62125695688745) (lf 1035913684256079900) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 8265105217603160948794) (lf 14295916691) (lf 14295916691)) (lf 1657386792662138960)) (node (node (lf 46732801187861) (lf 918836587893719098) (lf 46732801187861) (lf 46732801187861)) (node (lf 483373) (lf 105557411659820) (lf 483373) (lf 483373)) (node (lf 66526963769369) (lf 1026940569861783642) (lf 66526963769369) (lf 66526963769369)) (lf 3162371)) (node (node (lf 14832345237) (lf 125351036813336) (lf 14832345237) (lf 14832345237)) (node (lf 14430101703) (lf 1026940568519524396) (lf 14430101703) (lf 14430101703)) (node (lf 1585320401457315920) (lf 828755799320117260) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 1035913683047645212) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 123152416636980) (lf 5302214727) (lf 5302214727)) (node (lf 66527500755045) (lf 936849888703545382) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433735) (lf 105557411594251) (lf 1433735) (lf 1433735)) (node (lf 131953275027600) (lf 112155286732840) (lf 131953275027600) (lf 131953275027600)) (node (lf 119311307415701) (lf 8043744292016778559552) (lf 119311307415701) (lf 119311307415701)) (lf 1085498367919390896)) (node (node (lf 30238650343447) (lf 112158239719431) (lf 30238650343447) (lf 30238650343447)) (node (lf 175926223028272) (lf 981884780365135916) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610379350219) (lf 6051198663690790535176) (lf 122610379350219) (lf 122610379350219)) (lf 3293449)) (node (node (lf 14966579351) (lf 131948911951896) (lf 14966579351) (lf 14966579351)) (node (lf 14027366537) (lf 131949449314348) (lf 14027366537) (lf 14027366537)) (node (lf 6778806307) (lf 6493992585651732906004) (lf 6778806307) (lf 6778806307)) (lf 3195205))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 85769960456220) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 837769593363054646) (lf 1712209) (lf 1712209)) (node (lf 16175145189) (lf 891813893100847152) (lf 16175145189) (lf 16175145189))) (node (node (lf 14026940557) (lf 105562444922932) (lf 14026940557) (lf 14026940557)) (node (lf 3557187621) (lf 1026926274868150312) (lf 3557187621) (lf 3557187621)) (node (lf 103367511405016791359471638) (lf 954875279242330188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1859795)) (node (node (lf 13745439023113) (lf 1026943869403299936) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 102262634922028) (lf 14161633475) (lf 14161633475)) (node (lf 15101305037) (lf 828759097586614280) (lf 15101305037) (lf 15101305037)) (lf 3227925)) (node (node (lf 2885984291) (lf 963882476215304216) (lf 2885984291) (lf 2885984291)) (node (lf 50032947060803) (lf 981886979388424244) (lf 50032947060803) (lf 50032947060803)) (node (lf 1603338648727093284) (lf 1044936278552674324) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457357)))) (node (node (node (node (lf 548883) (lf 3473755) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 119854821228568) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495239061920104460) (lf 1008918473160097844) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 61029808136231) (lf 828759098794573850) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 117656804573208) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 8265096193911231774748) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 981884782378696758) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 1071984267011932264) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 8053489675) (lf 12013756563) (lf 12013756563)) (node (lf 1573049) (lf 1035953265466703912) (lf 1573049) (lf 1573049)) (node (lf 9076798002144061472918) (lf 1035944470581657684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 206716307161192)) (node (node (lf 8043492070650799079562) (lf 112155286634520) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377247941) (lf 1026937269984591916) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321431) (lf 7453151215494289850380) (lf 15101321431) (lf 15101321431)) (lf 3227943))) (node (node (node (lf 1597587) (lf 3506533) (lf 1597587) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1080949679992406044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 1035945568885194804) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805726941383) (lf 1044936279626416164) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647199) (lf 119855827861544) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 105557411594280) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 8486511182484352008250) (lf 14698569923) (lf 14698569923)) (lf 132507192107241)) (node (node (lf 83418980840614172431630340) (lf 1008908580172857402) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532509) (lf 119852807651372) (lf 532509) (lf 532509)) (node (lf 12691900407449987481624) (lf 8855473108646722584676) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3252619)) (node (node (lf 1302559) (lf 8053424152) (lf 1302559) (lf 1302559)) (node (lf 14027382981) (lf 119854821228588) (lf 14027382981) (lf 14027382981)) (node (lf 15101321437) (lf 891813890684928012) (lf 15101321437) (lf 15101321437)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128487) (lf 819740897712701468) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731143) (lf 125351439925300) (lf 7449731143) (lf 7449731143)) (node (lf 66527500754985) (lf 1071957877524906022) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695919) (lf 116557292929068) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 123151745187880) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 8855401031261475225664) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 974931)) (node (node (lf 84022336846697872777953286) (lf 1008922874092453972) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 100062672109612) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 6125057697579801018376) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 12953297041) (lf 954865381221548056) (lf 12953297041) (lf 12953297041)) (node (lf 15638143185) (lf 954863182198259764) (lf 15638143185) (lf 15638143185)) (node (lf 7181459491) (lf 7305649324896429572116) (lf 7181459491) (lf 7181459491)) (lf 3162439))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 102266058326154) (lf 8264961085922410414108) (lf 102266058326154) (lf 102266058326154)) (node (lf 12396644407632502292496) (lf 8043645207327418089526) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1630363545429098570) (lf 8560262124484747264048) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1450129) (lf 116557561364532) (lf 1450129) (lf 1450129)) (node (lf 11437512784544503578646) (lf 112158239719464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881991) (lf 8855473095452583051340) (lf 122610110881991) (lf 122610110881991)) (lf 2007269)) (node (node (lf 1261056275853262868) (lf 1080987064931844192) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 55531042021443) (lf 1008911876090232876) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832738461) (lf 891813890416492552) (lf 14832738461) (lf 14832738461)) (lf 3211543)) (node (node (lf 11208532131) (lf 112158239719448) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 102261695397940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307497681061) (lf 8560262109091584475156) (lf 130307497681061) (lf 130307497681061)) (lf 3293521)))) (node (node (node (node (lf 1138821) (lf 3293535) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 123153356161048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323595) (lf 112158239719476) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407277777123) (lf 828753601907441700) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 42334217805837) (lf 9060679704) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 8855392004271011168284) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1026920778652483638) (lf 6107603027) (lf 6107603027)) (lf 16040911055)) (node (node (lf 29138736029715) (lf 963870384875814966) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816351084699) (lf 126450951569448) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882133) (lf 8412724221582542372950) (lf 66526426882133) (lf 66526426882133)) (lf 2007261)) (node (node (lf 15944730714125) (lf 8053391384) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 981902372551442476) (lf 1630279) (lf 1630279)) (node (lf 122610245099679) (lf 8559955859918876213260) (lf 122610245099679) (lf 122610245099679)) (lf 3522857))) (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 837755296490553372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 1008926169741606964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870068535266394310) (lf 828755801064947750) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187975) (lf 3490021383) (lf 1187975) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 123151745122344) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 46734814781461) (lf 8412634137495366893632) (lf 46734814781461) (lf 46734814781461)) (lf 132507192074417)) (node (node (lf 954848892909928580) (lf 1008911878707740736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 7113965612) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272277) (lf 1080990362460094566) (lf 15101272277) (lf 15101272277)) (lf 3350935)) (node (node (lf 4228112407) (lf 112155286732824) (lf 4228112407) (lf 4228112407)) (node (lf 14564335815) (lf 1080987063388209196) (lf 14564335815) (lf 14564335815)) (node (lf 15101305049) (lf 1044936278015803404) (lf 15101305049) (lf 15101305049)) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 954848888547082268) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966989007) (lf 126451891093556) (lf 14966989007) (lf 14966989007)) (node (lf 66528037642281) (lf 828759099868315690) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 123154362794028) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 131948911951912) (lf 3691405347) (lf 3691405347)) (node (lf 52232775721031) (lf 1008911876761583680) (lf 52232775721031) (lf 52232775721031)) (lf 679987)) (node (node (lf 100615985488019) (lf 1008923973335646294) (lf 100615985488019) (lf 100615985488019)) (node (lf 6644359235) (lf 918836583665713196) (lf 6644359235) (lf 6644359235)) (node (lf 999920078253801626) (lf 8560027915313891016712) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162383)) (node (node (lf 105563720745104) (lf 954868679756480536) (lf 105563720745104) (lf 105563720745104)) (node (lf 1044953874766020804) (lf 1026920777309929524) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15504007363) (lf 8191093040436098662420) (lf 15504007363) (lf 15504007363)) (lf 3293511))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251173) (lf 8855256896282189807644) (lf 3020251173) (lf 3020251173)) (node (lf 123709085573325) (lf 918834387595395126) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177957) (lf 909834889216999492) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 119852807651335) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 116556286296104) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 8043744303011894837332) (lf 135804250415255) (lf 135804250415255)) (lf 8121147479)) (node (node (lf 50031738740763) (lf 85764859985944) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953940561512599404548) (lf 1080969471201902636) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332690034719) (lf 8560262102494514708488) (lf 53332690034719) (lf 53332690034719)) (lf 3326231)) (node (node (lf 11476983971) (lf 1026937269984591896) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 954868679756480564) (lf 120410416455883) (lf 120410416455883)) (node (lf 130307497435301) (lf 7305658333195195957270) (lf 130307497435301) (lf 130307497435301)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 981902372551442456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 1035933474257109044) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9003074085041038983332) (lf 1044936278686892054) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740061028098951421958) (lf 9060122648) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1433647) (lf 837755299711893532) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 8265105215404137693238) (lf 14027432081) (lf 14027432081)) (node (lf 62129856929895) (lf 1071965575314260038) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 123154631229492) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 117655797940264) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 8855401042256591503444) (lf 122609976533143) (lf 122609976533143)) (lf 2023655)) (node (node (lf 120407194837147) (lf 1035913683047514136) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 1035940071326973996) (lf 117111747289283) (lf 117111747289283)) (node (lf 105784551419033653416149022) (lf 6124985642184786214924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277083))) (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 125355399856260) (lf 85764860084252) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 1035944469373550644) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407277777063) (lf 828759099465662500) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 702640716170477700) (lf 1008892087498440732) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 1026906484061798428) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 7896161328929044070458) (lf 14430150867) (lf 14430150867)) (lf 62129856913457)) (node (node (lf 29138736029701) (lf 1080963975187660854) (lf 29138736029701) (lf 29138736029701)) (node (lf 102816283967642) (lf 131949449314344) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769429) (lf 1035945570093285462) (lf 66526963769429) (lf 66526963769429)) (lf 2015454)) (node (node (lf 14832345243) (lf 117653515894808) (lf 14832345243) (lf 14832345243)) (node (lf 12027736550504854511622) (lf 1080981565829988396) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8265145767599913156766) (lf 8560027917512914272268) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3441003) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 981870486713892892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 119854821228596) (lf 5436465223) (lf 5436465223)) (node (lf 9076870067985174806694) (lf 882806693175001126) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 102263641554988) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 100059182432296) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307530389) (lf 954868681233039424) (lf 119311307530389) (lf 119311307530389)) (lf 132506789224625)) (node (node (lf 1237015) (lf 105562176946240) (lf 1237015) (lf 1237015)) (node (lf 11732417495893667069982) (lf 918834384642424876) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1558297154224275482) (lf 1103509466550960216) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211529)) (node (node (lf 1826975) (lf 125351036878872) (lf 1826975) (lf 1826975)) (node (lf 15637995657) (lf 125352379449388) (lf 15637995657) (lf 15637995657)) (node (lf 6913040483) (lf 6051225691885624573972) (lf 6913040483) (lf 6913040483)) (lf 3522881))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 1035913683047710748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 8264979114614571089974) (lf 14966972615) (lf 14966972615)) (node (lf 132506789404901) (lf 8781541985277836836906) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9731940489) (lf 102263641554996) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1035930175722176552) (lf 12282388627) (lf 12282388627)) (node (lf 65427317907527) (lf 1080969471739166784) (lf 65427317907527) (lf 65427317907527)) (lf 2023651)) (node (node (lf 963870385950048390) (lf 1008926172358901850) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13624729795) (lf 1035930175722176556) (lf 13624729795) (lf 13624729795)) (node (lf 14832853197) (lf 8560036922513145774088) (lf 14832853197) (lf 14832853197)) (lf 3326223)) (node (node (lf 123158188490896) (lf 1080969471201902616) (lf 123158188490896) (lf 123158188490896)) (node (lf 1044953874766004360) (lf 864793387331960884) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1603338648727339076) (lf 7969786154746709934100) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260747)))) (node (node (node (node (lf 286731) (lf 3359067) (lf 286731) (lf 286731)) (node (lf 55528894275619) (lf 117654858416152) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 954875276826345524) (lf 44535388921869) (lf 44535388921869)) (node (lf 57731273252903) (lf 7969930271034297679894) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 352267) (lf 102263641554968) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 918820093004709916) (lf 7449485359) (lf 7449485359)) (node (lf 16175079633) (lf 963870383869182006) (lf 16175079633) (lf 16175079633)) (node (lf 13503521126143666798638) (lf 972891881070067792) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10403111059) (lf 9329000500) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 1026943867054456872) (lf 12886417590) (lf 12886417590)) (node (lf 8191327264458147414166) (lf 1008922871877861460) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577781943)) (node (node (lf 120409073901723) (lf 2953117720) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369674949) (lf 963886874261880876) (lf 15369674949) (lf 15369674949)) (node (lf 123710025195735) (lf 666609714825691148) (lf 123710025195735) (lf 123710025195735)) (lf 3227941))) (node (node (node (lf 1335435) (lf 3391845) (lf 1335435) (lf 1335435)) (node (lf 56627600613411) (lf 1026906483658653724) (lf 56627600613411) (lf 56627600613411)) (node (lf 121510062301325) (lf 981902372551442484) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407143526599) (lf 891813892295540772) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918820095354028164) (lf 105562176487464) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737416605737) (lf 1080949679992946716) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698602707) (lf 8412679170193105797178) (lf 14698602707) (lf 14698602707)) (lf 1657386792662138928)) (node (node (lf 46732801122309) (lf 954865384644313146) (lf 46732801122309) (lf 46732801122309)) (node (lf 483357) (lf 112155286732844) (lf 483357) (lf 483357)) (node (lf 12691792317210438565912) (lf 1035947769116541018) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3187075)) (node (node (lf 14832345229) (lf 126450682658840) (lf 14832345229) (lf 14832345229)) (node (lf 15503843527) (lf 1035947767908483116) (lf 15503843527) (lf 15503843527)) (node (lf 193520556818520) (lf 8560054939110678544396) (lf 193520556818520) (lf 193520556818520)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3260783) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 85769020866588) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 1080987063388209204) (lf 6375989323) (lf 6375989323)) (node (lf 57731273498665) (lf 972878685722574886) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695879) (lf 112155286667271) (lf 1695879) (lf 1695879)) (node (lf 1080969475564880016) (lf 116553870114856) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510330671253) (lf 8265105220901695832128) (lf 121510330671253) (lf 121510330671253)) (lf 1085498367650955440)) (node (node (lf 47830836387863) (lf 112159246712908) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526449) (lf 1008906378532012076) (lf 12953526449) (lf 12953526449)) (node (lf 122610379350171) (lf 828743704423596040) (lf 122610379350171) (lf 122610379350171)) (lf 3326217)) (node (node (lf 12953313437) (lf 8053489688) (lf 12953313437) (lf 12953313437)) (node (lf 15638143173) (lf 837769590141796404) (lf 15638143173) (lf 15638143173)) (node (lf 7181492323) (lf 828752501322055700) (lf 7181492323) (lf 7181492323)) (lf 3227973))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 837765199679471754) (lf 7527091322972686172188) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412365) (lf 837769594302578742) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957033582820) (lf 972878686393663536) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1187977) (lf 112159246352436) (lf 1187977) (lf 1187977)) (node (lf 1387137825643986964) (lf 1080969471201902632) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110882003) (lf 981896877006602316) (lf 122610110882003) (lf 122610110882003)) (lf 1859763)) (node (node (lf 48929945346069) (lf 1035951068658057312) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 954868679756480556) (lf 15235375299) (lf 15235375299)) (node (lf 15101304989) (lf 7969786148149640167432) (lf 15101304989) (lf 15101304989)) (lf 3277077)) (node (node (lf 3422855203) (lf 1008918473160097816) (lf 3422855203) (lf 3422855203)) (node (lf 58829979623499) (lf 1008908577555300404) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108474425541) (lf 7453367392674450538516) (lf 128108474425541) (lf 128108474425541)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3162463) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 1026943867054456856) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495237412451287052) (lf 1035940071326974004) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 108203214782563847118798886) (lf 972878684917268506) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1400971) (lf 119855827861528) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 8412670146501176623132) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906966672) (lf 8412724203990356328502) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507192058031)) (node (node (lf 14161240211) (lf 837769595309211702) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 125351439925288) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 1080980466855444564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 206716307161176)) (node (node (lf 8043618172539944263818) (lf 116553870016536) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289221) (lf 116555346772012) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321423) (lf 7674512144379207122956) (lf 15101321423) (lf 15101321423)) (lf 3260711))) (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 85769960357916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 117654858416180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 135805726941351) (lf 1071957877390688292) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 647215) (lf 123154362794024) (lf 647215) (lf 647215)) (node (lf 62125695672337) (lf 112155286667304) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 1008908578226700346) (lf 14698569875) (lf 14698569875)) (lf 132507192107217)) (node (node (lf 117108525670547) (lf 1035930177937129530) (lf 117108525670547) (lf 117108525670547)) (node (lf 434221) (lf 123151745187884) (lf 434221) (lf 434221)) (node (lf 123709622509781) (lf 1035953266674679908) (lf 123709622509781) (lf 123709622509781)) (lf 3260675)) (node (node (lf 2080595991) (lf 100059182432280) (lf 2080595991) (lf 2080595991)) (node (lf 14564253893) (lf 1026943867054456876) (lf 14564253893) (lf 14564253893)) (node (lf 123710025179345) (lf 909828289194442764) (lf 123710025179345) (lf 123710025179345)) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 837755296490618908) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449862223) (lf 1080989262411497524) (lf 7449862223) (lf 7449862223)) (node (lf 66528037642341) (lf 8560199068592405823526) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7600842271574581133446) (lf 116553870049291) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 125351036878888) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 963875881427320896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 974899)) (node (node (lf 84023517438318590189256710) (lf 1035944471588290644) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033730115) (lf 1080963973643681836) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 6493992579054663139336) (lf 120410684874907) (lf 120410684874907)) (lf 3260685)) (node (node (lf 15100780689) (lf 963872580610506776) (lf 15100780689) (lf 15100780689)) (node (lf 14564335753) (lf 963870381587218484) (lf 14564335753) (lf 14564335753)) (node (lf 15504023779) (lf 7453223277486374420500) (lf 15504023779) (lf 15504023779)) (lf 3211591))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 8412535038512355262492) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540220432) (lf 8265006136212335362102) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1630363545429098538) (lf 8781695110963702595632) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1712273) (lf 117653515960327) (lf 1712273) (lf 1712273)) (node (lf 11437512780695877238806) (lf 963886874261880872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881943) (lf 1035940072535146572) (lf 122610110881943) (lf 122610110881943)) (lf 2007253)) (node (node (lf 1261056275853246472) (lf 123154362990688) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 55531042086981) (lf 1026926274868150316) (lf 55531042086981) (lf 55531042086981)) (node (lf 8265136760400524181660) (lf 972878683709308936) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227927)) (node (node (lf 11476967587) (lf 963886874261880856) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 1080966172666970164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 125909316706469) (lf 828752501456273430) (lf 125909316706469) (lf 125909316706469)) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 11074289796) (lf 125352379449368) (lf 11074289796) (lf 11074289796)) (node (lf 114912724082829) (lf 963886874261880884) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608643271) (lf 7969741127546529169444) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 80999653353768227677749252) (lf 85770967023644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 954848890963263516) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1080963974181027894) (lf 6107619411) (lf 6107619411)) (lf 16040911023)) (node (node (lf 46731190509587) (lf 981884783385329718) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550815914) (lf 1080990361923141672) (lf 12550815914) (lf 12550815914)) (node (lf 48934106603545) (lf 8855446079352376918102) (lf 48934106603545) (lf 48934106603545)) (lf 1941725)) (node (node (lf 1946378261) (lf 3490021400) (lf 1946378261) (lf 1946378261)) (node (lf 56630687883331) (lf 1008923970718318636) (lf 56630687883331) (lf 56630687883331)) (node (lf 14967070927) (lf 8781316788803793485836) (lf 14967070927) (lf 14967070927)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 864776894657429532) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 1026940568519524404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9076870068535266394278) (lf 828759099599880230) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302673) (lf 9060122668) (lf 1302673) (lf 1302673)) (node (lf 91882494582086001678942224) (lf 125351036813352) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48933972254741) (lf 7896161332227578953792) (lf 48933972254741) (lf 48933972254741)) (lf 132507191877809)) (node (node (lf 116558702747794) (lf 1026926277217255488) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356244511) (lf 131948911951916) (lf 35738356244511) (lf 35738356244511)) (node (lf 123159866687700) (lf 1103463281961631756) (lf 123159866687700) (lf 123159866687700)) (lf 3482023)) (node (node (lf 6375596055) (lf 116553870114840) (lf 6375596055) (lf 6375596055)) (node (lf 15638077639) (lf 123153356161068) (lf 15638077639) (lf 15638077639)) (node (lf 15101305041) (lf 1071957875780075532) (lf 15101305041) (lf 15101305041)) (lf 3244351))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 963856087936040988) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040730831) (lf 131948912394292) (lf 16040730831) (lf 16040730831)) (node (lf 13282160193960349040680) (lf 8560081977201117233194) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5435957261) (lf 126450682658827) (lf 5435957261) (lf 5435957261)) (node (lf 3691405331) (lf 8053489704) (lf 3691405331) (lf 3691405331)) (node (lf 52232775720983) (lf 8486529200181396406336) (lf 52232775720983) (lf 52232775720983)) (lf 1666396739890462770)) (node (node (lf 118209782145171) (lf 1026938371845161046) (lf 118209782145171) (lf 118209782145171)) (node (lf 13356277955) (lf 954865381221548076) (lf 13356277955) (lf 13356277955)) (node (lf 990912328639266970) (lf 8781388844198808289288) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211535)) (node (node (lf 123155906789520) (lf 963875879145439256) (lf 123155906789520) (lf 123155906789520)) (node (lf 972891882010476680) (lf 1035927976698888244) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15504007331) (lf 828753600833699860) (lf 15504007331) (lf 15504007331)) (lf 3342663))) (node (node (node (lf 79790579942186610048679940) (lf 9060024331) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 819740902141902876) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 7896161326730020814902) (lf 15101206735) (lf 15101206735)) (node (lf 16175177933) (lf 936856486981271620) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 119855827861556) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 1008923970718318632) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631495) (lf 8265105231896812109908) (lf 122609976631495) (lf 122609976631495)) (lf 8121147447)) (node (node (lf 85231410240267290920763402) (lf 85765396856856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953940565910645915652) (lf 105561169854508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 53332690001999) (lf 8781695088973470040072) (lf 53332690001999) (lf 53332690001999)) (lf 3490073)) (node (node (lf 12013854883) (lf 1035944469373550616) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 963875879145439284) (lf 120410282221763) (lf 120410282221763)) (node (lf 9003074085041039229124) (lf 7305676347593705472022) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p33344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c40b28777803e3c823b7c8510edd1d8603380b900ce1d8443387771f9205527f8c6a908ed3fbe0478f789fdb1f543a24feb80ce024439c8fd29fd3218441d43f986b20fe27a9cf5301713f9e1488f2c9fcb1f5c3f1c8790fc53f8e04b829d01ad101604c84048ebb019c05c875d10ee1d1404180071f6d3f8607a81de9eab02e47aa8156881302642044eb99d7211e27efc073053e035a7edc1b9011a3f6a7eec5a908e93ce61798f389fb7040c1798f789fb3121c06b4fcb9f9610227ebc5e104453f5601e80a29f8b03842268fc49fa71114033835907453f4603383a29f9f0384229860f1f893f3605c875d10ee1fbc23b4fcb8056035a040c067001202023b3c76701710fe633883f89f930bc41214fc78e921fca7e2c25f0e6b019c39a4fc38eba02e27e0c0b90eba21dc3a280829f6f08a411b487b9f6e02e2430c87b10c21b7a7dfc6c7059d021e03380869f7b019c127804100fd1ebe3a487ae9f77019c0404fb980ce010c0404f61836a02fc0688691068e1a8c1a582ce9e73019c7b0881f0f3208d400980071e713d86033874d0ef63d827a9cf5304753ede3b187c190a21f027dac6c705993ece7ab87849e83006405c8f410e611e9e40f87a69f5b06e40468fac8f9f219c3e74fb18d7a3afa3efc7c50fbd3ebe0d58cf69f5b0d0c0bf87c31f57207c3c44f4f9e9e02e27d4c05b1f4f07dc10f475f8ebe02e27a1c31b01723d0c0bf4fa5869e0c527d1c2a10d913e8603380db013e02047cfc7490ea93e76081815484cf0c6c1334f9b862a0c127ccc49f0af6151a42dc07310b53e5e24e84c09f2b023c1334f9386562da27c8c06f00a63c827c7c7f70f8a1d6a3acc7a7103e1d62543c32b150d3dc604980eb1ee13e364c489cb1852049453449899312048c0948a9a9313280409689889f170a7c1214f2981723ca40404f15893a14ac78a47418e82200242dc29f10b53bae77585ae902321ec4084f899eae1e8a7c3c5af1dd61c5a436c86f10d91d963b280b88ff721ec3fd4f858c9a3aa2793c0e91e4d1dae3b588790e8d3e0e22f80d68f23039c3c84f8183ea087a7bfc32b14791e7e43b879e9efb07c430a823c9ef7219c3ca474990ce1d227bcc06901723d540ad4f7781ee17040f24f758f421eb415f475390f21d4a795cf2b057d3dce2f48f318dbe3cc44164f7180b6029a7b2c08f00d607c47b282690f263dbe43c87a09ea73d4c3ca4f6d80d63d927a7c75d10ee1d423c8c09300a2029a39ec05100a606ca39cc7df01721cf43b3472f8f221e6439787390e8a1f747a747d98ec202e239ac0b90eba1d8439787350e8a1f647a7cf4f01053dae05c83a30ec23da643387d89ecf1e6440f87dc9ecb07c411b4f6386b213a41d44f6180fe00140aa42c1858202e27afc09f057a1d4c3d6c8790f593d7602980889eb702647acc45901ad3d467a880b89eaf219c3bb4f558eee3d4e43387609ea31d8c76b815485831d9416087b18e721ec27a7c00907453c9e04981ab1e4d1dce43b87729e9b01fc7a5c0b91e533ca43a2478790a21e1a58bc217162d3cd679a87909e9306dc0aa4f4790ee1e423c1c8790f051f5643b87d49e8b02e47a1c7831e8321e43af4197812a065a79fc0bf05913cf607380889e77041c0b147798ef221443cb4f3982aa01fc79bc7731e6b21dc3a24f3390f21daa798c87d10bd3b4604c8ed09e5f1ce43cc484590f62112114c79901721ce43b24221844200841144199812a0662796c1f10469066608781989e5702e43d58f2990ee1d72793c059014d216e0fa82428e7f1cfc42d4f2587921b22791c023006e087a790c0ef01113c7e23684369e3b02540cc4f1b89061b2278cc6950e491ef637b838b0ae213423a1c7430f793c5e0ff82010de53c5626188010e2e1d063a088729e2721ac3dac87b0f693c4615c86ae9e1f07ec01c4f0d8b5e126c41387fd09851eee43e87ba9e17127c2a34f0996ee3c1e1988b389e0b1274261486390c61b7a3fec86f0ff91dfe3a0877e9e07017c1114f018ff2203e43e880e9dff203c43e88689dfb03d41644efb8a8e1b7c409886f10c5200e43e88029df30c8419182e904e13bde16382c501ad3bd610282a504e13bce382852302a213aa778c2a304e1129624e84a51ddf0dec00c87cb10ee1cb2776c5ad1dd721b443788269dd3126c2604ee783f207dc1924edd88ce3b72772c50709fe0462771c06f01e20222770c35103c13b7e085813a8a2b0d9c28a4edd89ea3b2267dc09908c20d9c2044cf7820e04ea67accf50c96195c67b4cf599f6193467a4edb8186034c0ef400180120014000844709c20e840ab8ed98fb63b5e42887789dab187c31486f29da70324067803883f707e40fd86f29da3118c2044ecf821a12e2766c56d08793b2e22e8ec9838e169a763c0ef038a077a762c0ef1d8701bc044481790ee205a760c1070279079e2b6844083c3079c05f81e09d7f03d475ec34f059d3aee23a8eb98faa21dc3f7451581321184200450f8a2a1ba42874eb78b7e1c8275ac09906c2106422c84009d671bfc29687168dc71b8c758c5750e413abe15282729d5b07f41374eab87de19e2754c7150bd23a9e435882f90f620ba752c56d0e413a8e1f7854a9d4311fc24880d69d3f1bf429287169d3b045c0ca4e9b8dfe1c5a74cc4ab095a00e274bc57b093e1512130c23304c1) (ReplayFast.packedGroup 6 0x9c285bc6850e49242e048808f2155237e46f8337121542d64368846a167063419050b19f3242be40990ad90da1c5a24ac45d092a035a855c5c90cf542a624e854aa14f01ac3ee8f691e5e1f640078236a14b024c07480d6a147007c10f50a18ace157a7f4cfe90c2d427e02e80a8a13b0c6c1a4509b880a10241b081e683c703dc0f150998ea61f5a84bc359212b0e8c849cfed01053fce0e380f71fe5219603484e910ca3b640ad50918dea0892847c04301c2097c041508d80860e8c7f68fbaa11701440545089821e3cf2843c1c9021e064a842c5531d39420e3848724a10306f41798154a0ff12bc2b1858f0ab141f608481c30346064a83dc0df0092104c0514f7584ee07b47ba507989be056a839c2a120e541de01a810b021a0ecc83ac62f0c6a1bca839c6bf059d41c62b8906f8dee1c82836c093036541ae2b98720a0d30ecc1f0436b8b2a170a1b4c36b06d21bca833c7df07413d0e04782931e85419679a8236a0c70bcc7ce87790469418642488130a893e267c4826aa0bf1a643914fbd83d63ef482ecf3504693d9e7b38238a0b70cdc0984fbf81f23efa82cc4670765415e2dd81e4a0ab1c242ca8726a0a700f420990519f76413e7cf80a0a09b1d3c3fb8478a09707340b15049803e3b0a823c2a10d7a0b327fdc0711ff541163628720a0870a543ec50418a82060a0f1c5bb03c540fe18d82930f021e7c81d801304d540f633f8720a0770c6c0dc817ea07314e425387bca06f0d541d0503589b60592819c017074540c6178823a9ecf3d9c1d3502f8be21bca814c76d0ea640a2816c413014140ae3518664a05304c419b809ea04f00dc11246c182ae3b5c39b442f8d821c820d8c0ed036210bc05450258bfa1c82811c82b0ece1d143ef808300120e82330c2370f261e6c3d987df107e0dfc1d2851d0cc14086274815aa03f12fc0994fb382ae3ecc0c0476f8ede1cda80ec35f0765406e014821ea033136c30483b2a02f07ec11350159e6a3f9a809c7490105404602a8ec2a01f183c806c3550745402e22d83b29feb10c40554ff18e121c8a7f5c5c71d513f6e24786d09fab11a406b4fd1890a1b427bac2891eea09a27e7c0ed085a02aa1b2c1af0e410d8e1b283630de53f260dd882a9f8b014c7614fc3851609347afc0dd008e0a147af4fb782ca0c26388830286030c0437583089f4308ec7becf6707451d8603987608b0707042c14f6188ae3d827afc08b1ebd3d960458fc89ea701ac7db44a580d63d4a251c4a309493d8e0728ff09ebb02447e2487d85163f3a43cc44d1fd51cbe036872e8f2b01ac3ca4267811e099a43bc0e308e90fe604883f88b1b115c2c6486f852e3f6a433c06d1ef921962278f6290c7022c7d0485f80ea3fd242ec4471fa121560458fd490a70a447b2485180be087a041c067010501fe033807e810b019c042417f811a05fa11ac06b0469028e04580a284d3023c1344181811a06020c1c08d03050e9603683a4874701b41d1409f8116027a1fbc09107ed0e8603683a0875301b41d443a780da0e9a11cc06b047108f6035823c846f01ac11b423b80d608ea0adc06902b5055e034815682b301a40ac415580d205521fac09107e9028604580a084d7023c135484b80e23d72424c86f10c520164378804906321bc418473390ce1cca404c86710111e3e433878e8edb219c3b6482b90ee3f0a396c8770e591f8643b884a8f9321dc3f047c78f921f1a3dcc7c90f711e763e4879c905320ac414480190562002421c85d109120f642e883c8fdb21743f6483390ba20ca39dc87d0e75210643e8842907321f441c47c58f8a215241fc7c5108120863e28820901b1f1440647f78f8a1fda3e9c7c50fa5207e40f88529037207c41f42e190a20b82405c85110351f36428880a8e6321e439847b390f21f3236fc8650dbd1cee42f86de85c31ecc17040198e76006239bc73700311cce39980188e631cc400c472d8e5a0062804c31b03720a4c1a14fe780d63f9a7a4c10300d23d227c5c0731f153bd604b8ef49de3025c7784edd8b723b7276fc05f1dbd100604c8400815f024c05740ab812602aa300c6f50c01090e03982428807026420144078132101a125c0730495091e0398246848b01cc122424980e60922137c09704dd09c604b827084e7025c1394ead812e3ab213ac09704e9134e37b84d282c701c40b1416980e205a20b5c07102d502a604980a8815b024c056416780e2059a0b2c07102c917fe37a85fe8c0f1bd430346038dea180a302c6f50c09136637b84d889ab1bdc26a44d18dee134226bc6f709ad3a7604a8e9c832b02540ca4193812a064a803c1c51e7701c479d50058d021c827d5c0e9014f024c0534f3d80e207140b1477780e207143bb47ad80a201c479e47a18f5a1e827cec1b900d60bcc7ce4ecb8b763b2a2c1c58302b621ee3bd87c30691160e2c1887b06913cb60e385b903bd07862dc81e0876701d41d947c3903e1f0a3cccfab0f311e5614b81b906363cb41a4879510ce1efa3f4c7c50fd11e0643b8780a007022c06e8285008e027a800c03507353ffe10a8ea89ffb01cc0e282fd02c53fee0e280d69d5f00dc1cd4763812e3aba05cc76301713fe6028806f1e793fde02a8ec49dc701547714ff581f2116c06b4ff388ba035a044c029004202227e4cf4f01451dde3bb81629e43)) (q (ReplayFast.packedGroup 6 0x478a916c70b23ed24ee195893aa4571c4c914c73b10d1489e3ed8f691dae1f640068156a44b175c3004d718dda1b9c2894d679ae2359a911c7e30f25191614b8f388c8319143738640a44310d439052018e0e480290fceeb0e314866067802b243148761ac83f4a2d306dc8b4521b819602f40f252198cfe100a84ac017000e425290bc5752079485633e85fea427010c7dd921186fa48363d98746916348344585099a1320282798c2d51e6142361aa908c927f23ac10a893e9adf09341278d6e8f5f1ebc15f4f318b8e443c3818f30a41f01d403884a70a2548364ab82331235482e3d9837aa41324844b78233116d481e4b0891d046622ca902c23d0ef2056a6b8c24d1ae1480e00d80290d02089a900c07500e61a5432251ff8656223a497c32b125d47f62b48720a3f724d41958904a3f30cac49551f780e601c4171830aa3eb01cc0378d631c7e096470e51f384a6093c71351f180ea01cc8f7c5d70c8547b600d8029044947ae0398071060147a67618021048502063a587db01020e82397c72f046d479e37686f1040d479613791e385c60c828f0c1c909f605928efc1eb23bb0a6411b51db828204ec2b984d0a3b311d4809d0130fe5475e222840d07ea0dec3e787e4a3ab18b48b74ef183fa3bc28e9c42523a30d8420051cf8e161c928e6c5531e39472e78b82428f530c6c13d91cb02fe001400987a8a3971e243c387a70eae099c003809ea26f150c0c1485383820a6c1a447a9851244da1f6c1b70206056a15dc29104790ade089850302d50ac60de815a84d3024433881f104d23d4c11b88530f360adc3e2868c84d30ac413487a91ede1f143af82bb0d190ac615982b107da1a32646d0551919450629d85c322823a8285ec5950a6e170c25390bd0a19323637e86f90dfe1bec6464d2590862052658d09b1d9932366468d250f6e1664392869f239632c41958c38a3970b8c8898271006608fc54bc165061526168e591cd130a04a454b51cd824604b44fe51cb938e29940928c249c1f01c40b2802d01ad00be0398245005e035a706c86b105e179a6d1c52502a2368c707840f1c19472634a91c78e0e1c8a8e2c6fb0e25470e25391c18e221bca805c3e320160f9a8dfc6db05dd3c4e2e485e68f6f1c2c39346d78cae1b5c41985e90da61b6c38a8f1305dd1b5e3db887105de1b5c38a51b58bae46d28dec7110a1946ee34385cf0ce946e61c283930071400600f9000815f017405751a186a20aa4357485990622162832c2331ca523a683280829193468447488c8a36f04948c451b58cd217fa78cc7071e3146ce10985eca363026404a85690ab946be0178242a3430cb48d051ad8af246ae3428728a3530ddc36fc6df234f200426051a5812600b400e8095028206ca8d1c413081a36da8d0c32b1185467e29e84d0a33b195c8cdc6ff1d5123a619b88e8a33315ac29b90e4a32f1a441f6c81f0ec90fae1f583ed1e8146562b181dea32717242f451918cba1c528c7c6590bd146361f78544a31714a47825187813202542b29186a313126c28f84c2a30f12a42af5185803a460e017821e8c3b18743795097889a425a3a1c7430e290bd637f82f50e2e1d0e3a18874a303026404a84af0abd45fe01e8fbb1f3e21528bec741098545ee06380bb059945e615181fd048945de7dc8f3702a945d614f916ea2e701740554203840608143795171811e0a243b2516f83ea09128b6c0f5069e0b228b5c615074d45a60818f54a2cf100c204856722094596048844f1055458e12f8e52a2c30a5c0e087d88b1716ac2c5515f88461c828aec6c7069e0b2a8adc0f522b3071c06b5157853a09c28aac5c91d51454e24e8546a2a33a9c38a514180e2450286ec4af21b9453e2e485eaa29b103c2068d90a29742d433b51498d5e451e39f8870a28b36640b88d80a2871fa400c514180ea143a89fc0f701d2365a849c44721260e9a7bac6711ee944f601e840f014144de13d9136a277017c0a051398ea2027a89bc09f0eb23e5289ac639049544ce0db810302fd44c67e38476a25f3e7c04f501f809a407a896c6710d1d1dae25f876b1f7544ae07e81031b051dae3b58132a2531cc43a34f5580d23d52893c063224b17ec112512380c600e2890c70f0de51e8614482bd0f423e5288fc28903da09dc134511d88aa182c1d1511b8d520b0a88cc1c9021e05aa88bc29f05990b4607580aa85970b4406082caa22b06b4390511385c60c7a888d11122262b7c32c8c58a227197432b8ad6a223318c56e865b18ad3c3628d8f0ca21f171c2f4510d8936146c261510b907220b2884c82f0bd13dce2e38f72a20f15ac2685105895e156a09fc145003e04fa881c6ed0bfd440625487bca1ff12a426850fd9062211a87dc0ed015543e63f68416a1ef159425484d2a1eb1fec41785e70db21302879c4a909ad43c637a8720a1df19b42ff50ed8e220c12875c38f21d3129c26a50e7871e1362872c4a709a5438e1ca8604a1c315a486e50df904a16b286ec18d0ab5436e3d987f0a1b321ac38b50d7904a209c3fd886d09861b5438b50d58272135a869c5db0bb200e2868c52709820dc4220846d0b61433e3708720a19b1a6c34c90c8a1971a6c06b50c983ae074406b50c790da3a6a862c6e90e4d430e32b8712a18314f42e150bf8b261c9a85ec3b509a142ee15290b983ee) (ReplayFast.packedGroup 6 0x4e161998bc0a7070cdc5235371a6e2300a9c0c33717694dfe16a886121b14df619b8baaa6f70ddc87a5379866e2eb29bbc2131d514dd619b8b7ea6e70ccc5a0537186662cda9b7cc0106662cd29b6c65b15d54dae0198270a61f15b4987536989d2366a9b3cb3106762972960c0f125814d960b18516a6c7098c855536190361f729afc33914814d7619d8a54a6b70ccc5fd53598676299a532c33b14c94d5e0c790c50ab520e641c88689f0b171c37d8f84a6ab0b54381873aa6a71bec5ef53518a4e312a7d1cfa30da14d3e07a82c901a207729a6c33718194d2e19b8b76a6930ccc604534786662ce251fc337147d296651c833314b14d163428674a63f1bec98f5343a67a2972529c33714a5492e01b802324954d0624786c8a6670cd4999533f866e2e5a99ec33714854cee1989339866e2dba525c33714954cde19d8b3ca66b0cdc5bd533386762cb2925c36f06c2492a998c66d0c014cbe02d80a8a65b30346018c0517f6301c29383770c9a4bcc8e2532b8c9a4712994c33114c54c9e2eb86670c014c962b18720a5d311649745323896e06442ad532188b2100a98fc64d0e294c761bb8ee8a6371c3431e53198cb628a298bc36708c2100a98ac3dd00ae0f92953d2a70e4d496624e9258a53b4a7428750d58e121bca77fceff0a950e5e2b8839721a94c4e2b8838b0276135a86fc81121bd3286198832b19414c465f683291801336e1988cdaa61f12242e14f1582523c52868c57510d621cc3fd882921a149662e786fb24b14c36385872aa617200441a46478e0e191a945c6fb251646ea984c65123894c1e1c691b4a60b0724981c10f03294c063248718a5ff195c35752fd90d61c5297dc86d0e314be64358718a5ef0b4c19052dd908a215c3564a8d951a4b7297ac4b30de53c0624e90a91e021302979d0f510d54bc60728fcc9fff196c7ff4823901e208a977c1251e294bb60118224a5d70c843758726a5d31194366528187624a02973c6571d514b9601480cd04dd4b3642488470cf52a1e54392cca5c71214336838d07c14b860e180d6a1fb43f42f452df853a0b3a965c86b0e252a0654092caa5bb29a419a8c08a5b70a9436552d787aa4b5a96cc7290e4e1c1c94152d7877a190296acbf7065e29aa969c109028527de29089f6950f0ce45434a8186620ce41958a80951b0cc419c8a8ca59f0a9439452cba59e4b2a968c5270a3630ea967c3350652295a966cbf5065e29a285ad0b50cf54b2e52c832f17cd4b260e181dea3b3038c8ec47a9851a1ea27a1c1b91e8504d60268134a58f11948b34e0d8c9a3832040c0e30101475e1ab91d6a0cb1954832511b81ca446a8b0c06b22c1162e224858aa127038c8494865837e219284ec2932139418e14b9062a0ef11a483b52c588963d8a43cc0e310f14b0e3778320a32b070c8ca524181fe490291cc0472471490e0359242a5830a7c8f45137837644da8e1c6f7238541e60df9078a2d711548b5502d81be40b295fc0f91f693f4633f8fd0a0a7037c82942678526099a1fcc44d07f116360e0858c90cf0a544334863807a218a8cfc56b233d4a3e0ff928ea4e3018c9385267888a499a926c1cb24993ec61508fb0a57b07140b250bd8e1242f28f0c10f23c14aee0789116a21f192c8875135854e44d286ec56921b9078e0e381e29feb03b47fa485581b621528e6c1cb239942160e59084836301640d84ead85463ab295cc429255e02ac95bc021004609c406a8402a56b185439752b388ca1ca2958c71f21814abe06080c3255b09c401b8402a55711ac15280d6a55311c42d652a78dd60c7a952d18925471d0474f52a183ea090a94fc2e3060546260949188a31f08548c7529da37a401a94dc53909a14a663838724a52f1a148e752958c9e084c8875293853e092209ac4bf02694a46019801f04494a3e17c8246a51b07d4123528ba16a1c5a944c6b3228e1c62943c7451f753e0602a8f80a50b0d541d2528388ca0a94350472fa12a1cba15dc1f105754a0638484af0b36143293fc59b220949f61958329137549ee02f8142a29f0ddc8a7527986720cec5a052778ad6134a93ac70f0bae18f2897c03d225d473608b91cca117039c845527380a63b02938c5fb24df07dc111526d8952156a935c6f306c649a62ef8038a4cf0d5c20683f4a25f036c897807ea4cb013c2f2837ca4c7498c9328a39042a292a932c21104262992931ca27145e085c5145195834e46540ca526180460d848ed525f853e091292ec4130092037c223835524ba40dc3eb8f690f661fcc1bd852908e94976209804901be147c291837b21b611d27a0c08d020606dc7a04d138a3e148c2928d12a0f70d542238413009241ec7b28755029e3da41d04e0d8df6171c7068714a4b7496c4a9852112a1496e293851d12b949669148714a3bb18548ee478f819e033433f86a0843b1d543c7821ca4af15c426b5255834a02a2929c6810dea3a92928c5b7249f15042d3524d8aaa0652925c21f0c0949267ca87a722e1491e0df84e902ad491619982be9ccf0a641488e66a037006c80d5243811e07c43985241808a0674099523f8eda1e1291ec56d207948ee13f8f64a4730a14051522190e21c62219c433244148de37e8716a46b0d3c7df48a586722292919c1f11ea53db61488f6c9f7b093c7de5231819a02f4167522f831a))) (q (q (ReplayFast.packedGroup 6 0x2ff2783c3331e0d201624f857b100a3e629f0c369076533665d6833319b143e687c8814a7bb17fc031821ea7031bf4858534581aa0a9486f53278cba0ae494452c3830a462e23585a6a1bf420c2d387289e3f0fa478f4aeb856a0acc57550c589621bca607c45908092e16238865d05664a225c0cf330fad23d640987fd1f2d23c6a19805d03651fb62018023028250ca33cc3930c0504860908281831a3be20c4c4630805048675890c502420a046098c21187a311c481852703124f745ec8b811d3631142d6c87308e220a42d8441590e220f430b4281a18a04842d68c2d093a31847588c1d07de2d04628854b004a205463187ed108611c48dd841518ba0a0438390b71d5516b67588121218a19e40c485ad11ea127429388f107de152c409881110da1ff44128f9706e22e14a0b93fc91e3149c24e88f117a64f7437f81790e2e21ac408915327ea4fea47ac8f5181e4f741f78179170230ac23890df0a5a26fa86fd42527ea50322d6cc29121e306424e852727ba05e45c08c5f08e2437c61b87090e4e15e42d688230a8d43be2eb9326a15b1a14391476f85ba1dbc09849078cfa43ba33cd0c50dea241c60a8c23189a0fbc24e818927ba152c0c2881510862e0462791bb1896175c33487070e4e1c94342846b0d3e19e42d3826307620c7c32186f123952e26094918a804b4f0c5c28393070a069c0124b858cfa4f0c33681a725852e060d393c28bab1a6424086c882433ac409085d527012d5615382428bab431419b8b9b177e17545a3c529136926a61d883e48bab2f2c5c683ef093a152c40987fd098604a44da4121a18a04849be83371722149c0c48b4d0dfe1c5c43588731052175424d8b9d11a31c24467c7270af216ba3d1c1ed0e661e8c7ca45d58ff6130c09489a8825f07dc8ab41219d6217845c08b850a4e0cdc0c48121025e204c40a90ad10861b4c37c86ff16aa0fbc9f0412f893a505419b8527093a2d5437f854b215a1c5c413886b0ff6130420685ad0af215ec39387091749048619b849d168e233c5c488d105aa1bfc8568717102621ac2a587fb10c20fcc26084c30baa04840978bbd8e5a1f2c1be4bb98bae180a5c2c49d27160cdc5c283ef0a96204c4368189169e0b5437f88490b9e2ee478c8bbd23222af2993c3b126353a5e33e932697034314a148b8103124cfc1f7833716921b644358eb313491b6640888451d2e152c5c790830db24d12a1ac67d0c0d2e068628337170150a68629428a7eb15e49eb454b8a8a4fd42a5542f9d362f52a0ac3ef282a3a8a776ceed0e2d06268f18185031250baa19c1b301d202aaa18c49d1d4550be8898ef105c61bd438593d50f6e473c54b942f0b46140415291210d4150be38582e30f6e473c34c8ef50b4e140437951218dea175c890542d8b3643728a5d14b0e2950ae9ba8c0ca84f4ceca13539fa73e30b2a14c337172500961908323004a0ba4a02542796620ccc5fe53c1818a4f02a12cc2121be307a012c095004a4fe2a11d3df063d5016a0293eea843029406b541f812a0c82a0ec8bf066623aaa0dcc470a4230ba86fcf990af6437aa0cc3331651505e23885b0a81330dc4e58be12812127c779535ba6b62cbaa0ac54527eb05e49fa5413a806314461d8523139d50462e786870ced503e37f86fd17ad50362d688230a91502e599833317fd5026621857b186d501e5658333156150160668270a8074ffc4e285251861500659f833318154ffe296852113814ff674d8be2a7f730646098f991d463042862c38f21894fe61908323012e4f7a9fbc9b50a462ea29fac57925d54fce04a809706454fc62358ec8a7df4f7c01c93ed83120c829f5d1e30312478c9ea818502c94fa606185a6a7cf2ed47cc8ba8a7bf0ba41758038a0db025483650c5a7be43142b984d727cb068c77cc3230642025c77c53d381aa030c16650c5a7a64bac2b990c50346135a9f1ca0f07de27b29f0d0b70ce94f4e25393d2a7bf461c0c693dd86423be63758ef906464f6e1528724a7b31bf437f8c86a7af1c2439353d585c61c2c9d4830aa7a71bc437483210396169c2358724a61b0b8c986870b27a30c7c77a86f2a79f0d8420153cd866e2f3294dc4a70ae64a6a9e5c337177d4f26253929aa78f0cdc5d94a9785c62a5a961d2c30bfd4f1624c84d0a78719f487853c181a23be2983c681260d4efe0fd821ea77b0cdc1988b74a7770c7c1908ef1030a062454b4eb18dea1a0475853b98e0e49aa402c813100a3bca9dbc80510254e4e0bc91e2a5b34b6495340a780b2029a99ac33126694cde9c9933714d14ed619b8baea7670cdc5ce53b1866e2ee29d7c33714894eb610b821515794dce14f86ca981b4dcc60653ab842e08545625359a6b22cea9d4cef1063d4e9e33f9070a74b0b8c8e15279a4f229b2529c33914a54ac624792b08ccf19f42eb86670bfd2c3e1088b0ea747084c56a53a18aca12a4031805f09ad492e33e924aa73f0cdc5cd539d893e2e3a8a8d1511e254e6e1998b30a7330cc49a4d34916794e5e0ca8320a34f3c4c68dd1a71069296624d8d1a947f28fc52c5333842e085455a4a59a666296251fc331067228fa525c33914954e5619b8b9ea7270cdc19c8a4ea7230cc45b94bc1866e2f029c7c33316754e3609484c2a7170cdc5dd538997620cdc6215387866e2f2a9bac33126e9) (ReplayFast.packedGroup 6 0x129c5ab44eba7d62d4c1908179100a05e43b78541093e13aa402cbe5187620144e74b578e124f448414b53a166235e46b8bb492ab1c2ca1d49538a424e02471c6fd0dfe321242bc53921c920de03190168db315cc9ea93eb094e439427b930c8d63196c9bb45eb87620f7200cc1210032510c2f5801902423be40bc818d0db21ac429388e3175a2d4437f90b110ae4fd45d046b18d6220dc9f548e38a4e238c38487270af2215c37f88f5866e2f7242bc52710ae4de2471c8e319224e0464448e38dfe4de485888e1866e30ca36cc12100322e5419b8c248d6300640908f09024200641998337180917ae00c812104fb2f1c19b8c5880330064384942d04fa17ac36c88e11df21c9c841809502f206142bc85a3106e1ac45dd8b3717562d3c2e4849d0dfe238a358c6b12881238e16a8efa8d631a14358943d288a0cdc48248e184fa4dc2469cf8f08e91b662f5801904fa1c24687895312aa2e4c2e486d91df21c9c84181850b4651146888657184620dc10b919b19011b6613e94388bd723d413ec019285a1c2418b86d90bd6149c13e88e11df21c9c41b9083012a05e40c285790b46238c5a99153102621b499587170e321bfc32b88d296a71a141a58bb111b62d342e494450dfe2ecc7ff87170cae21ac438944f108a1cfc107940d0d5a1abc07287a091c7149c59a88bf1652454ca2286ff10262cfc43690c291c31c2447083310a4e1c245bd8b73102a12748f19113134605e41318f15215a1bec4358b790e323c6432b8b7c91c3149c59a8b3d093a238459491e3222605e413190ad10d64cac38c8b3b0cae3c6459f48e18b921bfc74d886b10c20b4c190831f02f2098c856481596f62dcc5a285c9093a23f213ec6d90bd6006440a833304f9205636c85eb003250b43848727210615e42d183371df206140bc80950a4e2054418d153102220942d748158d0a23fc6219445188a1ac632b828284fb0cdca168527284a12743848c0904fa478c889817904c642b4435932b0e32301c32b8f19181509f64768c0911d650b42939425093a1c240908bd10dfe09f4a008f190d6219fc3928727180e1a6434d85a52656035c05290d084fb172432b8713289e21ac13e886121fa42b2358cc09265a2fec34a83b10cd60c94377931a8bd7006436c85eb16824dd45e585c911c62384a168bb50e123be4393908302f206142bc85a322a651144098bcd1062463c56245eb8bd60ccc9a645eb8db200645a9849d0e123be43939083012a05e40c285790b46151c40988151062210c39f8685066e318448985c921525034a2283e907de09f413c8c63183a464c2f586b10c9615d41b8846d18ba10e434f942096a750b446bc337188d234e5ab8f1916a520ce419922090af42bc8a946d9803250b4384939f284e3be4393809502f2061439285a3106e215c5a48b9711ae23544698b3117221bfc2e494451732195c38a91511d5221ac027820f0db21ff41f784a2a5a3085c2e4919a906f1c2439385a31df2061404a942d222648b49a2883690af1a1419b92d10cae30a4141c28310ae20bc4229193267309f4a0652d191e65114615524986664ce286cd44d0e3142b640888450a8e503448ac57921592446144924882a70394354828f1e55006600c937d27d600640a988f50a3a126c4888915066e2d3a48ac8fd0b924e2a488c15327d6006447a851d27b2313459b890195aa4e8c32d944e91eb2efc19b8c5082a700645c98337184500669f58ef9031a4cfc0a98527003223d44808337174924062e493b3093a23f419b8b4a91fb1bfc9bf48f58a4e3be40c681790dfa42c49c4849b0dfa17249bf83371699006629393eb1df206340bc940f003230dc61785c9093a43643fec811108a21842a382d30af20c7c394870584c61a1433b40198a4e42c46218bd90b92126c29388fd12023a6c43587fb108a218488684c105a60b74080837706ea0de418f801904c61fa433b867b08a20fd20a9d33f27d63be40c681790336054c382876f866e2ea2382c49b09d713ac2e4938689d70cdc9f3945316b1054e61d8c47122a24446308be525a2126c2bd8f990b921c14a2488f509d6204c1ba837902a61ff4424876f22194cfe9f58ef9031a05e49cf942f28a24cfc2e4833717222d2424f8f9928a750dc409542f9842307c24f857b0dfa14847cc84eb1026051c43693d5285d48a69148e9aa8a30cdc5c7544f8e2651367539192a89714ac28e8a08a8931c140a89448a88f1c14a2354498af613aaa23c15109d5511634d883783aa035a3ced30b229d13ae275854684c320dc3ce8260a8872edc19b8c48a8830cdc626543f8172202c2c3543d866e313a9d1c217274550ee17193a9253d4df65cf8337186130f69be8c3ca77b1cec416919298074ef46015371a77a4dc27e5c0991f9550e65c98333198550de16a870510914de69bc8c3e958f2644563815115a14f1e94a8ad2a5ef4f1c62250fd82f24bda141c5c90d5e09e414190fd281950a61989400a76f4edc6055425866e3002a06c5c90ced4ff61098990a76f0cdc5be539b8b9e1c0c3438fd98466185a275d3b709d511ee23d8fd8a15342a49b1cd250ce93f5603a8fd491eb23d48a94f079e0e4d2e9a58c049e034cd4604432587de0ddc7cb8f010ffe05e4421936306494cee99d939aa6934cd49a453fb998e0ccc5cb5339a672)) (q (ReplayFast.packedGroup 6 0x85c97342e9883a1c8210dd1010f1902965d980a5043600642b786f10e6e134426982e3061e0ba409c838b05d6066c18b83831da6100c74586b50d46123c74781a30356401c2228e171b76381489980df081e1e2c3fb84768d6b1bdc2b78baa885f144c825850c85070f9498a8ec284371cdc00c80a528561b7c141821b0dee15bc18790b30e4216a43f68e91085e1ad43618e8f1d2639bc225828f01ca1a8c23c82210fea38cc3d88217042a0afa3f6c0190ade42f499a833116a64db236fc0a5050650ac37b8019242e42cc9f6856f217a2df410d816b0dbe0c3c70287ed1d2210bc2e18e8f0b2e1014745856f217a503c389886b105e4d248a8866b081a2b1c5979295182d1fb632d830f158e3812141c0a50dee00642b78bab0e6e0a0c052478d8ade0e2c24187bd09b212ac2b785c303563b4421c4737814a1b7e29e80188db30a148974283803215bca0f8b7d063e086413682a50e4a1ba42688397070e501210cc2830ade0864275c5c30b2e432223ec5c90ce90de62328fca850700a413840a5803207649a494270b92029417186e505a613ac141921706f211f419885c908fa4d6c1bb8333166a2ca424e86ff0dbd11f623e8337102911f66008bd117f6127437f91a886f31b9490b87ec8507509c05282e305a613ac1418379066217241998b351652127437f922886f302943788325975a0062170c1511c090a0ea1380a505c60b4c37884eb00322eb41bc9425093a0cdc2e48c0b17a2195c37f922a82030ec429d83e2814b04042758283014a4d220f7c33117c1029610d8b7d2166507c00c85c905c211f424e83250666029447e87fd118a07ba052c0a5003111f62e4801906662cd446d81ef0db10b8610d90b305c20de640a8b2c85c3086c5be90b3283e0b841928019066e02969ad941d01490b866008c7526da4b42141d3fb21660404275941f003217249248b9111aa2cc40f7847c8437006438590552775029690b867f0dc22aec05241ef8b2a1c244704101984a42cc275828326764e649f6941f00320cc40cd83330b92195c5be8317117a230459a849d234e0de41ba889b16661bf4389944f10d61fec43084c303de040439687370ed21e34170813104360bc40a882b902d60c3c1658e0088fb1dbc47e93eb16910a0e27590b317fa3c0432b941f00320a0c596881511364faa141c283066e1a1494c847c97fb195c5fe8cc716de085c86c4c25a8524eda606c70f0c7d2bbe32d8aee9777127424d8ccc976b0dc47064bb383b200623f6c2eb0de200642b7818d21c2157c2c887ec976300740a0906c975b164c870489b8ade16545be889b22812eae3418720973b163c86e4185830a4f025cbc7e30fe12e562e4821705aa4ef25c1c49f288d2df60c28320814b1224470859701ae02946584abb8d361c9247ac5970e512386866872291374b3c18f44eb803207649ba84ea8edf12749ce44eb80320764606447d981211f4603448b893a127c684447d8c961a1c141427da7b60c7a10cc48b08fa035a102ca170a4a3472090cd251d45006610280190242510a00cc2190dd61bc413e8205024213ac00c85730ede146429690e509a2483c44d813907064f7a3b7c20504fa086417181210dd61c9c2bc85af11c2431c41344eb8ede086600c8abb024242cc13e820505024de410c84ea91c323d45a844eb91c22e82140c5210a5a282a13ec12104fa08161028019050215cc37586f109d64f9429c84d296f303fc7d6476f8dd60a0427545498cea34942a444eb9df21c9c9618724840b0814275938b00321bdc3b78b7d040a13ac9f585c927b22de25bec4eb040a4f2a5bdc70d0de617762ee926896f33ffc55ec337157920161b893c489d7201428c84eb040a4fb4a0f80190dee15cc48294130e12129c87284d102720dc49358e0d18952d3637f86b0900b08146268b4d100924062bc8728900b13ac1028b3718621bf448044eb98a2081627588050a4e14b428c8205066e2d5c9f6941f1106269437b8573094e4394268813906e238344d7870d24d52d5e2968521134d20165ab8205100a13ac00c86f70ede0cdc10c8ba4956b0cc419b8ab496af006437b876f00321724102880509d60cdc37b854106424fac10c8185063e269c5a58263268a23f47598271093221ac10188450e0e19ec33b8ba307de1a1c5c193a7174d2d4e2e4833727d61ff6251849f11fa0cc45a244a386622dc2102c4eb040a006437b876f27fd08162758805040a2d3461b86fd0e2e30dc2a0886b10d220444018f9927265022102cb4d040a20142758b3304331bf425142058032086410293ea8433006437b876f100a13aca07821917ae128e5a98320843313aca0780190b922014190821902f20c7c9d38f192162098c6088c3507de42d4995421989d6201400c85730dee17242a08121064205e40c290b10e420c7c47b88fb138230e434193451d66195c205827110d620cc8a881e90ffa086425146b18b921ac25a9c179216120ce41985e8900b20145a6c01915771bdc3b748e38426196c86c480589d642cc40293eb11c64e242e48fff066e2aea402d41b18862cd49f5831f17b2098c74d886b105e2114a0686850e4a1c1c9e38c408db32e445a68b9d093623f2102d22d2386129c2b986f70e22507c88993d50db24c3410284f7027213441b193ee89d7006437b84eb0edf) (q (ReplayFast.packedGroup 6 0x249216bc70b0dd20b5c48b90e10c370ce445144238b8a15fc2bd85810e161c1c2bc807500e601c424d84e31bfa108c20e88b0884701d403880731bfa1c2c48f82331169107603a807100de354c0398dfd0e0e1b8437480cf019a019401585650ab21c8490c92d90d42100c972840b0846107421492031bfe399c7048e0b1b4237e402180e32475139638488f90b8a13944ae85790a421be438b887110d220f43dd861b12de1c2c472870712121be417b86db0e521a144b986168c371be438389090e1623942bc84e912da148438b8871107a1ca4342861b12e7195445544e58e16239438488f900ea01cc038896f09ca37f40a8888689cb1714384895d12de1c2c47288f90a421be438b88690f7625cc36e84e505ed25ce38488f90df225742e285210e16239438b886910063bcc443496f8e162394383890912db08cc455496588da0f7a4aec70900e601c44b2895d12da37ec385892902a222724b6c95d1176227438489650b8a01c4037801b0052148c4b68d511c0a1c2c12b824f1252381c6fb8233079e08942fc91b512f125b64b2815123d624a24b3c2f10621257638583109297032c05e81de927b0e3c48349358a4e3e1a482c70900ea01c42578904924314e490749058b36145a46ed1470e2922de89480828b8b22dc2e28976914f45f438945c58b8a229c336892112d9229e482896f0df6280497e85c5105e2414500896f019e02f403a807300de00ac00d88dd252a25b437a867d25c6252c05591fb241236ac04e88a70e4215a44b384011cae0fbc4b94921920a25bc2e386fb244d24162e286478cd64802321c07500e601c438790b10dde0c2a2e2c647120a25dc32185c50cd225b44b985c91ffe1bfc490832b245a24d2321c7070c8d17164ba89770cba2414323807500e6190c8f885c512da25cc10a895d1065191e4bb897512de194c32386850df64644438873f23423c4449e51a1a452191c4b786fb12ea464443886530d0a1cfc8d05229862247ee91691fa8c8f25dc4ba865d0c8e25bc37d919110e220f491491cf241225bc30b85cf12e5191e03980750c8219a44b68647239e171449086ff244d257637680cf017a01d4038806f0a3235c492d895d0f7a1bf424b915106e20f7a914c68712e53ca60218f28a44f3ffc4825221871e46d290bc639181502062238080a2370a3c88d509d83724272871c68121c547ce06e92389f9f158c7e7418b8ad2062a87fc56521fd470608392bca17b15ac85e51bd86da498283dc06920f50fae04883ea8b0701a42c14f6185363d827a8c0691ea110ee0349226887310ec38f84388097012c1aa85e5097e0dfa8d4c6151efa47728b4c08d22d1469e02a8f0ea33b205400c519b905e17b28c7c5990e4d454e37e85250e254506383869f0e4937ae07b8f8298f71c94152827d064604540ca41ef9bd607bc63d4deb83b237aa865c699219543f61fe8558a1bb1c94393835121a30a848ad4deb97c20ce453d4d779bd635dc0b68e04887f024c04c843ea19b025404c855ea18f057c1834c7f986231fa862c6e90dd60462861c0e7015542d62ec83890bfd1ea606e87a88c6f18dc37950b18e1e190a857c1c31e3942b61738f1ca153176c7d650a386622f5284dc711218933ae2968ceaa05b0ca45954fcf8b1e44127e5d3f7177d3ede38692f49f5b19f49984d1d813234724d3cc311e11062e0c589a69e7f0a741394f09895e4702741c0d51d053bee19894189d9b07240b24e8b81a23cfa741c0c30591385e024902c9b7707dc13a4d318dde07e49ee4d258066428a68ec361007130ee19b8c3a9a1f03f40ab4d0b93b2341629389d499fb0db42004cd79aee39bc1298e4e96f30a4c18d8b7893270c6c4c94ccd9f6e0c02507c569141d332e2598118941f12dc0c58a0f14b306242af4a0f8ad2283c2ad840303163b4a245c48b14b2342a0c3c1870ab532c6974840499231c3c61886f2991300fc7dd47f58fea35648f98e1c9903044c3794c7f8e224bd2618c2e5186131d602e8fce98a30bec3794c4d89fa13cc3794c3b86562d8a5c7c4af141d1fd63fa8b8e98630b9c01c4c0b854e0912134c29904d130067478e8b1c9e39e47418d771d26385c14c8615037221e23fac259049a358a35ac7f50d692ff66bc8e7104a6394a5fdc71109660b9c3794bad8ae63a6401c813709a52eae8de871117231bc41814b8f9c7e47cc6b64b7d80c205025a9c10b021a1bca5a4c2e70605226e44d8e3f04ae35b2563c3150605283e2b48558940322dc32a896e93d3251c45786551281277e58982331a61269e25b855a91b70a84167489b84aa097c6b148158ade1c8235ac6b519951fd63fa851d0fea14ac4ef47ed8fda14742958a0683a300640ec81d084330a7416641d183a2029428c82188ffb119c1f247378e6e14742958a0e8feb32fc29289dc8fdb27e42928cfc87f70fec76646b599ae147c4f4421985c6507c00c9113239e2df4152821883a3029428c80190ade1ad424481d10b850fee84d83fb1da1074600c92170dca42cc0e881d70dc2122433f8abb0b2e3f2c19081a51d991ad6a1586b501491e3632d8ac28d6b146400c821b0032415435a86df8dbe147429589a68dbf2e3c29289a48d6b1b7c35a85c90e6f34142928a008d6b1ad460f8d0718fe085c8ce46df8a3a14ac19b89c08d6b1bf429289bf1406) (ReplayFast.packedGroup 6 0x4cee0309335820e0502998c49b0a3a130a996c38f2206467a995c38f2791439e2b5853d21cd4c3629e9276a30f19f42b790f0976315a4016918717614bf61f793630a894bd613f827b1b994ba637586ef0c79199601e86651ffe20fc3a74e1b84ae097c12e8e1aa5cf36142f28d90a5cb4fcc46452e38d0217fa96ec59b1fe14b461f4847c86d714ec1b54ea79d4e443a967c0fd037e055a965c19b24754b0e2aa8ec8847307ac127823898930cd452f4bb795aa31241098b36961f4eb45878bb6a56b1f54403526d84262cc2935cfed0f7501fe3a2807ea4d33fb404252658b52125a930c7d50f95496e2238ebb9d761eea924c42d213d48ee06f87bb081e426291cc1bd1a1d48a60718fb8a44f168c82f4d0d9a1a14b44ff4a1f939e085c50f4a198a4e14ac50c4a9f953e04a4536521b8a4e14ac50d52198a56282a908c4930da1483e98a8ec48aff01342bf4fd98e1e0c2a2a4c3ef0a911c0e3818fd8a413394c70382f31cf5452e2e786870ca2452a903c1c31fc1480e0e381c325d5480618e908527a124c63438931237541ae37b906a86db0db42a88408a1eb43d496551fb938a0cdc4d551f981de077a8f8c571072a134263fcc7f0071434623590d0a3bf1c242d287269c87072c1904e21895e33f26b3c6f506ca10d621a91729abb38846b38d5c9c433884129824f1c55388671082591c8546d6070825f0d562e3a8d7c5630ade0652492c5731249430e02890c2a343018467b518d893e46328bec6ff2321451e02f8edf0276064419051298d02181a68ac57309ad288604b82a51bd5147e6938a210a3e3452839c29704752e463748b909f43183c14b8fa0a0df115495a5051869e41ca810c04306ae10449088fff81b6020a7f5c6a108d61c9a7e0c2a504dd3e1e7c38e351ce209347294f879f0e096c1288e3e9f0f389c12a8e1c9eb315c426c4d37a39e2e6a590cd911b0e364c22a81eb06aa46a258acb151a6e2c6c593864b164134d658d8adf042e2b1258fc2110426316258cc8dd0d652c5669a8b1f1632194458a4d3d9a7a2f741088b509a7b08541098b28963f193432b8b1e9a6b195432d865d1a6934ee02a93be9a6f34f469d86531a6d34f632786591a7908760238285043a47ca788d1af01ad37e60208df89de7097c0434ecd80823eea757cd2502753aae124824505fe3c5a742c03d013d39e608181569ccf15ac8374e5782060602705c20304dd38262a08e0588c647426ffc1fd0c4e09126fec6210de537e612c807e9bef13842974dc186b211341d14da1807a3eea6a9c459279d2efe1958b6a973707340b44b93889611546e047a183da09dc3d04b8f85120b0a5c5c7d30eb52e1e02a821e968f03bc0e281e4956f07f415182429403043c766497988c20d9c1d949778c1a477c3cd883f0cbd25d685383a312e7004400b8f528abf0dbc2af855b0c0625be1b081888c33193430c496d8ac6164c2ad4969820e059a4b1c2a7049125863fd918892bf03843d780828e833ba43a09236844f018c757822692bb2e3455b86550cba2e1c78c8b8a92b7111423b436f8dda156c2af836f0311255e2318400929325244d58527134925465cd8b47177d2526296852b172520662c381810f062062498c40d0d59249674c84d0923b4b7433a491780c63472484c59b171d23e630a860d1d0923667f9845b0a19231e0e1809501ee3d620c9c1c3032523160d481949177019c7e048b59e2e091a459c40d24c922960df84df1a1d228e2299036911f111c27090369107025c15180d68f7711341ac83a08f1f1044828476b821e49323a1c0a90046100a36dc03f0ed5186e0df90208aff0d5425f837a883b159493642f585ea23e419b88d885eb171417a841d0c3615fc03989671c9e0bcc73c441d8a42107230dc57f05ea0bc403883111c0915fe2bf8887066e220a308c0e1010515fe17a853f02a20bc42bf861100e601c40378311117635441278dfa8c2305444a585730dee1c84178861100e2006c01483111bee17e4112461180e601c40378311117635446fd82571c0d15fe28c82d70b8a3a7c291c8731052233a17ac52305ea2392291d22d0a4615fc47345238656148a2bfc32d117d148e9168337118d139691691f888471f3c1be441d8a4622721a2c6eb21650b5e16b921a85ef0cdc19c889e85eb0cdc46242d792ba1714272870905ea0b5c37c8f8685eb1c1c2e2852105ee258216bc4e50b8a257438482f505ad0bde37c86e70dd2033c05e807500de146492d87bd05ee0f7c1f184970c92241c459895f042a3faa17bc371071e38344af42f585ea1484296889485eb1c2c17a88a50c36054419c888085eb1c2c2bc82f505ee24742bd891e85ef15e437c87070e2e21ac17a88450dc20bdc44a895b06563c544988951254e15cc390872904c61a143c789631d56252217bc57b02a2225a17ac70b0dd2438417a832b111e054448b42f5865624c216bc4e512ba1c2437c87070e160b5c48e896105aa22cc90386550e860bda16bc70b0e0e15e427285c512ba1be429085810af615fc16b892312d20b5491b82f510d21eec17b83450936138c20e8956868b0d2c14b880309da1cec1ae83a30fb61f04195834485af17142bd895d0a4215e427286f908461c5c43487bb100613b416b82d505ee184447e42d78df21484385871710d2247c16b873b0b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x362c1538d9f00d20a1c072844b0d52465aa14c1bd00d20bcc90287d91ef23dec009823ca40b00340079204a84b0a1c14f8d871b1e07c41799421847a1de41f652f18d524bc2134c45104d1507e1498d8e99030444640541d876e366279acf350105506e69f8445088e11246ca8d931b3613fc4bc541982c63602a09c4db09d24f72a04c06f01e2035aa02c08f05261f629ffc0b3016a111c22284490896364c6ca8d9b1b3e02644bc90d1056e362a9fbc24f1b1a0bf46c3512386c6448a9f7c1bd27db36349f3c2fd1b014e1e0e681649bff0a1c144828b051e36246c38dff1b3d4d8612681eb0516039423584651b363654048844700da4d843ee8f691e5e1f6411a81bf03760bc46c090891b054d861ac93610746183c6ce516580da362c07282590082020c3a287d51e8e4e1c6c3828b03d6354c11a8d9f05e211ac2328d9b1b2a45943dd81bf0376136c6c091191b054e1e6c580e504b20104041874f0fee1d343d887450faa110c9f3860927d6367c23584651b36365404887bb09b613a46c08a011b06363c0dc9386a7d7362c12c80e5051e1aa48bc82bf04ee36229f3c44301ca3f4c6ca84651b3e1aa413cc27908f14f9602093d8a7bb05ac6c0408983ea36149ee8088a79736246c28d8b04ee4f2a9eec20103fa362410480f11b1609dc1e383bb1b3a180c97393cb84b62afa9b4d0ed1b0e0a2c1ed83d31b3236447fb8d8507b207ac1268d97111e1f7479793c7046943b63358d9f054e189c12280211d8919ae34293691b0219ac8768d8a8cd70f4c6c8845521b640dc3ee8f2f01de3b8c7618d8500424f2c14f82450cd63afc6c653cb9b0e0a6430a81eb047a4f1e1798d8ea1db03bc76183d31b22436c22a802307b636641ec90371b2e3da435480e50fe611dc23c840b1be616ac87653b3869e36329b4d1cf0eed4d863dd90db89b6436c6c081c51e41436e27083db1b3122ce1aa844725ca4f1c9e585e51b16039435593610c1e361c15393b307424da42328d9512b6436c459536981de01bc7fd80d71b02071c9b453b38bca0d543eb87b311664ecc6ca53db84b64f2c6c553b38fba206c9e393cb08ca362c35593b30cbd4f660718082a767182c6cf860f1b0e0a9c03987df0e9e3da4972844700da039484793b31a9203bc06b81b50fb24f561468d8ea6c34d841d153cb9b1a4f1c150916ca78f367c88d8d8b278b3e946c653c18c920e742368519241d4efe02b8ec4a77b03943558478a77736641e88d90a55b0a9423292aca767023c6c4860f1de2361a9d6d3631b0e07d407287e10fde21347b4881f08aa01b423c82790c1245e46c491711b1e06f46c0824706bb0bf46c6427988aa21747e983a704f236542c0835d1b354e8e30592e7223a4d869b0865ea73b1bc43748d3f0c12182c9f08d92a467023c919539984aa09341298d9d1b0a35249b1938b87b2365a9b1cd531fee3522921c61508aa3da47bd83a3002e47726a9c0e50532094c83744198832354a8d4c1c71b35457e2aa8cfa9f9b183433d936291d3365c304828b0cf61d74223844b0892364c6cf82b71b3519ee001800f11d10ade30481c708ce01d431c86251b0e3674145825525ca1a7c7f980d71b2e03bc6a4862f056e3652317c091088a1d7215bc6251b3a03bc6a486391b0e095430481c71a7e363c15b8d810cf60bcc6c890731e6a423a15bc3ab07624b9412a862f0c1201d415b82f120e63d1c3a28083007605940898c909e73102c98b47eb837a36042838a008cf70d7c0c484211a7e457a15bc16b056e044483a44179b02451479c435d888e0d7442687e11ed21fbc1d18f6306a6102c0c4435d851e1aa4223869084f3004414786a901ca111c03687671f9a1f1413c868e858309646c2427986b20d541ae801700220394223806d082e1fac420867b04f20b041948910a23746a4921938b22354e4e7788d88a487490c9c5c25f04b63524922cff71b09490e8d4828f0d52039492251a98c160a3c35484470f561f8434850ed8312366a03cc4550c2a07c4047829900d646a41d187d70fba3da4797886705e201e45f387d880f301e49218f7d81f63cf25f3d0891727360c0dc8d8e8c47188c6ce82511dc63612311c3d31b220f1c1ec8d93172618541aa8f7d10ce0bc43bb461d8d22162c405884e8a0b188c30e44f996b60cb41998be689e313e427886f289ff13fc2828f168c33171c30c495186562d724a4c94912a1290e61890ec934b26949c58a43025228e29c5c123024a2cc24d2c9a512fa04b44cf41878ad2061a9c4c49f25f92d6e198833706562d6a4e9d27d13a60cc44dc4df1a29a37c26f9d3891be610446cb5389882610346ca5387851a22ea809c0e32026256a9c0c35522394dfe23492170c7200dc1d9537d8b2e417a56bc33115ad45fe06d917ea6ef01640a15375881a256c33893718fe21f8c1fb536d85e2219a4adc40d12b52b9e56c832b15cd4d8e14c82570eb9349e07184791f8e3eea581cd270cb62c0a9adcf8f08ed4d3620f9316a25b0a548964e1b9eaa10ec6b0c0150741356654c8e351ca6093c6bc4a999532095c1288d589533387412e8d62930f261c54c812914cd2ff644d8bfc9abb34c41104d5784a2095c6af4d559aba358470d8d551aba358470d8d56a67f2b2c9998aec9ac3357412d825d04a235826aac2551aa91086210854d1c09) (ReplayFast.packedGroup 6 0x264c6c381b501a615e42278d9506ce25e41de84170392459a9c5c0e1248b02246a45217851e4912828c1c5038636047a48d829327071404489929d7f18b412249939d7e367c6c08d490eee264a7b0ced70e96021a75fcd8101a23d84121921705e2364c6c681c3038e360c8958d9b1b1e3afc30d4f61817e00847618d49235207d46c2804103fa362404781ff1ec206d405f81c31b060c9c6c78d8d06360a4c89290511b2e48d607191e9889222ea892cd891b0a362c13b8ab29d7f1dd43be8f6f0fbe3afc0f481f503fa36146c4826704ee4f2a75fc245242e18246c984532739264e6c781c71b36070c6c180d113260914121938b0c120bc46cf8f4908ae0a6c3bd91250f86207c0708ebe9327363c0e18d831ec207fc0fe89931b113d8605f80d1246a3d848f4941b27d948d6a0d8d81017e034491a8d491d8600841ae8242a46b506c6c080d10eee367c6c6923505fa4a82a0dc0d128360bc40448d491ec21ddc6cf92350386071c0fa916f2256366c90b86091b26186c27484530efa1f7c1d3541b817e0344121802103ea506c7618d490eee48d46cf541b81a2090c01080bf1d863d829edc4551b3d3d860da80d11a924f6c6ce8f6122de09148bc82491b0a48d46c482f104b24fdc6cf808f052a362c6c0943b1f7e365ca0d80e3038644ac7a84f61a51e4f6c6ce86271b3e18b46c98455287a3d848d4543d81a2090c0fa8d851b1a0c34a1dcd491b1a09641a78d8a9ec3364c2748609036a0bc47b053db9a92034412f8d8d279745b46c5538b81a2091490b8d9304860bc430481b5038e366c229835d1b0213a47b0531ba50a36424c9c327132548d66c2825d04b236749c58d8a9ec305643be87df27391dde3bb8ebd838a45123bbcf610eee367406881c50386071c6c08d831b36363c75e8d8d1b0e4c6c07080e31b1648d46cb531b90de13a41e18d928eef07148a287771b193d8622b93c11b3607348a24777a782192434280d11ec2361c75e8d8105fa090c1248777040213ec98d53c188aa112c6c993bb877a365a7b0c60d04ae3d84947c1c51b013d8614c81b50386071c6c18d9b1b1e0234179823b094a1e5c3cd80e10f821f1475fcf611b153af60e38d9b08ae36340a3914500d2034475f80e101c6362c6cb834f1f7e36749478ebd109a3da49ce93a3877a364a9cec4e9074d3afe6c7829b038e366c22b81c31b0602340da80d101721d9c3e087c51d7a367475f86910c1209248bc82f1213a362275fc0d10d463afc6c586a907aa365a75ecd8f0536071c6cd8457017e034494786910d461a9c75e8d8aa51f034c0688d3f0c12182c122928f1d56364c10084f127394e2e06980d10d7a4da631386a0a5cf00446c483a90c1245e2960cab7011e3622922c6a7058544b61da8d90a24b040c04681b501a21d82876c29b1b1d3e96178824296430a6422186909603038c45d4ac39d8635224bbc469076522ce9728d8f051a0a6c6c58d9f01f2117c7ef484f837a501240ec03b0082010c6c28d9103ea44923bbc2430066059a335c29f22ea09249fb8d848cc303d47fd461d888a0d5c1fb4153878e3672044c1530112364c0f5866b1b3a4b9403788b31b324f046cb83cd1b220d546c68ff71d8a4b9c010801f1ffa3604270861d0cc20914605829f1b3e4e8c6c5466184822ee47f9850f1601187676280210cd636740448d9302a622cc6cc93c11b2e0f347fb92e703d62adc960824717724f2a0a9cd8d0112364c0f5866b1b3a4b94077806f1fee361412d93db1b16365c14f92c120a23fcc17f872a811319ac6ce80891b1a3fdc6c2825b1f4a362a044c08903d60d743bb40898cd636740f5806f01de02246cd81c725ca119c06b82a71b3e3f7c6c586a7110636247fb8d85078209dc3678ac281133604427861d0c12363c2bc81bd1166366426f8661011220744bb408983d645e46c4884f1b3e115c3358d9d103e022422d84611b2e3654352912c8113207c3e181eb22f23624047884f1b3e115c6c7829b037a01a43358d9d25ca03bc0448fdf048e362c17886a710a61a3c132815320f1213e0f58089242d18766cf84571b1e0a6c2bc8d81037a19ac6ce88b31b32137c330884f08b6365c352861c909f115c0f58d8f053619ac6ce92e501de3f7c6c586a70d22213c40589778b1641e2330c1eb01a20224122863b0e550946355895a83d7361c3358d9d01de19846cf81eb1b163b8c7618d8500ae094497389770d4a2c8483cc3c11b2d07ae0f58d930cd6367435382551fee0eec6ffcd8525ce25da330cd870cd636746ff8d8b04aa07ac6c990791b123fdc1dd83c11b0a4b9c6cb827727961aac303867d158507ae3358d9d04aa22cc6cc93c11b2e0f346c883550c1e0a2c0778ec31fee00ec6c292e703d61982459c66b1b3a0f5c7fb8d97078a36144598d929bff0a849d98efc8cd70f1c6c9866b1b3e37fc6c590db9f6236326ffcdff088e4e2a6ffc3d31b2243b46c3866b1b3e37fc86d903726d21f746c08f2f0eee0bc492248b391664f049dd53a38d4e4e8a83cc46901de01bc04b82a51b1e035c7fd8297038e070c6c08d9b05e644ac83c877b1e5e491692281eb046a09341288d8d1b163ec46ce5079a0f20f146cc54398c120a8c6c4829f1b160a9c6cf8069050e45c4a02881f1ed21a443538d9d0c5a50be1d38d92a85b0a8c6c4808f053e)) (q (ReplayFast.packedGroup 6 0x16240878d830372023431b835d1b0e01ac2c580b9005a009c00984431db744fc06b47e7889244fa2c5c027005a004c06c8f4d01ae117c6cb4589821e360c0dc811101f6009c01680330026367c2c580d91e9a035c6cb845b08ba11646c98d9b1b2a150c2c487e707f21cae31d8d888b133d346cb845d1b3611646ca854301661e1c40581810b12066c2d48eda8b17367c0878d8303720d746c3806b011a18dc39587a501721f644058f69283e136c2c5916b1b25162e26d810f1b0606e4013802d0026141c27d8d9b1b3216342c585410a86365c6ca847b0a29507e0878d83011a18dc0dc835d1b0e01ac3d287670fd21d94797941f1b36508430a860d1b2636744bc83bf1b2a0ee46cb854324ce3642a10c35d1b0e04440878033002618ec6c482bb05e205a2a0fc7a5006a41646c98b9b06ba361c30a806b021e360c046863703721d94797803305e20aec8f28d888f4b0444087845708aa11446cd8d931b2a3b944bc472b80261cac386870f02d11cae6cf810f1b0606e41ae8d8700d60234088863701f600d4019863b1b1207c418d87a504d619c46ca941f01721e1c0c185411da21caaa0fc035004e00b400984430896100c23d8d968f4b023431b80fb0f4a3dbc3c3875f0306115422885411b263ca667d8d948c770c84137435d86ba3ca2319c6330c761bcaa0dc31704dd45b669f86311b3e1154304808d17ce1cd2876c03304893ca601982428c6f18dc8768d9e9d7b056c76c87ba8c6f0a1c019863704de507c6c44637805a0a1c0138ebd006a007c0198d3f27be3ca412286318c6218da794c035005a009c00f93df022e0c8278bc5ab08923d343fb882108ea102c28a8541222e161a590c01302c913c603380750b5614642248f4d002634fc3ec882b0e921fbc7dc887722da4514205809906ce118428a8541287e136c1d984f102d2187c00f84b7192113c603385ab1e9a004ca1f84df040305946c041ff964234fc27f8d9b03fe08042788d990b56367c0fe8d89052a023c2258f4d07720f1c6c88d4900ce4dc467d84af1e2e142c6c09145037e3ca29b8c44b08da36546f9916d0ce20d5c9b84b21806e0ecc4bc89770886119c6ca8d9f1b3602445908d8703fa3624338941b07860f1c1dc8d991a9236448a685ab06ae4dc443b541b83fa362414a81f51b0a366c7a68d9d0112352412e8041222e47a2590c4671b36110c0f4941b1b3a1a94922860d0532095c11b879b0f8a2c82a0dc3c3078e0ee46cc8d491b2245342d58357008621dc8ec87f1049e1f8c6c283f703ee19c46c453a3853213a430a9420a6db112c22a84511b2e364c6ca809910bd4afe15080d708d61eda947c44b05361f628d4cd8f0382366c07a91a8a2c301ac6c4808f1b1e1d143a4882b22c2366c6c691a99b1e06f46c081b91b06043c0098be7069e0bec0b281e5063e163c78e461184a618427d0c6091f4145b67a6846d1b2a37cc22284749f070a847c15167a2ce361c89593991b15459e021835508aa18241d187df0e9e3da4036851922ba362c0708fbb228a0bf46c78ab717ce50146c4515d853e45b2895c685073a19048ae8d8ca2431e6c7a387df0e8a0e8c00480848cd719ac88bc1c11b1d418e7fe8d8c8cd73d3422a806d052a023c05c882b0ece3b5c3a287df20c6445c30a8d8722ea4a4c6c282f10082020c3358d8109d2358430d5117811e0a5422a906300da3d343b28f2f0ece1f7c0098735273a0e9c6c084db0cd6361c9b68168a0c701b47a687670fbe004c3048735273a0e9c6c084db02ca05a4173811327ee44849488d84a0a319c4349500fa01e445c6c3500f8c1218546cf846b1f630a843504fa18c2a3cae8bc8d869327023c13b8f2a887710ec1d041eb9e5e0aea009c0131b2e07ac22491a890df3ee46c84777877236420f5c0131b2e3d3443789931b0e06d40f581c5038635246c08d832256363c046829705e61d747a8825304ae36343bb8d8b1b3a3ec46cf4f4d81c64912437d24510de264c75ed43b1b0d21be304886f1b26264c6c38fa11d7a403c6c883b91b3a095ca0d80031e99403e75e89931b0e01ac0da80431f723d343a282330ee620ac046800d1b0605540e48d809f4321bc6c989931b0e06d41e183b71b3a364412b8043117602446ca91df12f121be437928e9f3b010c6c84f679a920f6c1e88d9d201e3642437c0131b2e111c4c98d8703d6070c0e38d491b06366c6c780e309d221ba009d2451b1e4a3c0098d9d1ece0f5475e4f679326361c17981b51ece3e740ac8d830396366c26f84e9274636627b3c9931b0e0bcc14b80131b3a06d4068877b0f863d9c1298d8b1f7e0d1e1a583469ecf264c6c380131b3a06d4068864501c24afc6c540139326361c12b81c5038636046c18d8f05e6004c82890631dae001c3a580848027264c6c38013038a36040e38d9b1b1e3d9c8b38d929ecf0bcc12b860f09d23e8400b8f66a8770a5c6c7541b9326361c12b81c71b36021c3a49041a2c2363a7a6cebd1326361c03581b51e9a02346c181c920813f3612b82991f99004e4c98d8704ae02cc0e38d9b08a6364c0098745010e459e1de8ebca083105c6c740139e8e1e0405b89931b0e459c3048f6d046e08ec6c481e9002641049e5d3c71b0141060da80d301a207240e68d831b36113c6ca836704de102418b9040a2cf363c8d480b3016e) (q (ReplayFast.packedGroup 6 0xef41e18d911b2e36749ff80431e9a09541348d8b1b0e1aac12f863911761b3c45c426984ae19ec252425580d63604034863701f600d413482a1053e0a746cf8d871b1e36240de808f04aa1f647a68d97077a0efc6ce860d05763cbc1e0877b1a92451484045838ef20aea134c027005a004c111c0f501ad02e601680130446362c1348d870172141607a8fde87e34db46cf863904890fb614f82b780663e9205cc2231b1609a46c3829f00d636040de808f00d218dc019844308ce118423480b90eca366c6ca8d9f0f82207c338885305e21a4c304824a84d301ac6c081bd011e01a431b82f3056e110c23384690172366c6cf87c110a5088e0358d81037a01a431b80fb006a088c6c382f304d2110c233846922e2366c1f88d9e8447088c6c18117022a01ac6c081bd00d200cc69f863307da0354221846708d2092c8b88d9b1b3e0bc41f8c7c310a50fb669f82231b06045408b863307da3654047803500660ecc31d84db08a20fc46cf82f122690fb61118d83022e045401a80331a7e11841f68d870c660ecc26d858907e301ac6c081bd0c6e03ec43d82b087db118415bc06b1b0206f431b80fb006a0bcc134c2550f7e0d2212acf571ef6056c80c82ba844701ac6c081bd01f609540c185411e5203ec0358d81037a09540c18637011e150428282231b0e0bcc2c18d9b03e201a401a82690766136c7bc83ed07e23e22134c60904d20adc6cf450588ce11846cd85431b29088e047863700d636040de806902f2141405c8ed722e2207c01a80330446367c31d86090c5a33ec6ce8d950d4e19c4346463b80d636040de863701f600d401983b309b618ae7bc858985e2091a111c2a70c72088a282c06b006a00cc2218505226a18e41738ccb076514166cf84511e5109560358d81037a023c03486370f0a1e1c3a48f570172054c6c38255054e367c2258d97076a0f041df8d911a920d768478d9c84ab110c0358d81006a009c01680330026035c11186391b3e112c89f422384960ecc17884db07d9054e3c487c30f4e1e147bd81f105e6099c11a82af201101ae31b80fb006a043c6c1808d06ba16240a98d9f05420a941538d8b1b1e36246c3938b063601ac12a82231b26507c6cd92c71b2a44dc2278f4484470d740a98d9f054e361c28282a51b12007c06082a11b16188c7f382f1002605a41ae81531b3e0a9c6c38505054a36240f88637003e03041508d8b0c4608dc3078d9d00d6043c6c18d8f06364e2c08883270b12023408980fb006634fc892862b03061e1c05c84531b36088c284902e8c57007c1ae80c102a6367c1538d870542362c31b8ec31a9201ac9c58589021e360c04685410c561d1c3af844d088e36546cb86111d6a3e72315c54106ba054c6cf82a10222043c15283271b06363c6c4831b003e03046c582a71b0e188c892850503e218dc11b860f1b3a3b0c6a480d5006a00cc7b787b304d6088c20485e10bf636546c8835907de010c1be462384a62b0a282c35d02a6367c1538d8700d6043c6c18d8f054a362418d82a11b164e2c2c480d5011a18dc07d80350f263dec3c194410fb109561ae81531b3e0a9c6c382a51b1207c41508d8b2716363c06a810f1b06044c08886371a7e182483a85051b26367412a92330f3208da0a9c58906ba043c6c1808d0226044431b8d3f02a6362c14e829f1b12361c31587930c7618247b686231a92095c6ce872b1daa364a395cd8700d611543af8f4d2256365a31dc62b0f260d740a98d8b053e361c035810f1b06363c14e8d89063607c408883270b12023431b87a50ebe18ec6c9861523ba188c6a4807d13b518ee1ae810f02221a1406a803507663b947f8462b821e360c1ae81531b16363c14e8d8906360a7c6c381f10b12035431b80fb006a3dbc3c1826b030619c4a1e415386ba03540898111006a00cc69f81531b0e18ac6c986330766057c123462b82a6361c9c5863b1a9200cc08881130c5636340878d830222044c31b803305fa45b4123462b9a7e097c6ce8d8d05fa091c3158dfc8c770d74060904882a718ec129939904aa35240a98d928c774e2c31d8d9b08ae49142c4806b021e360c04686370fb23da43b28f2f00261cac6c9861523ba129400b82f10752136c0b4472b8b12043c6c1808d0c6e22ec7e680430cbf1ddc6ce463b803e00cc31d844b08aa1e946cb8d930c120ed41e083bf1b2235246ce86a7211e37fc3a6881b1fae197a31dd38b248a1624035810f1b06023431b87d906ba035401a863b2486364a31dc507076618243ae4589821e2e4a246c1830a8210221aecd8f021e360c08880fb006616243f3878706ba11ac23294211b350d763f387870b12162c0878d8306ba361c0898111005a00cc69f848d0c1241d42828d931b3a18ec3959233837218dc07d8035063648cca20c183089a50f62a084091b2918ee009825504ae362ca048d48891b00d42c4858b021e360c046863703720d746c3806b022200b4013801301ae12343b287a701f600cc31d8d8903e23d0c19d8266a843365489b831b0e5512362468d9b08a6113c6c98d95258f4b1c4bb448da83e364c2238d97091a11346ca448d8d4212340c4541f8a0e25da3f3c5890b16043c6c181b906ba361c035808d0226044431b8027005a004c69f80b90886035c3f38d9b283e111c2228d931b2a141c83a8978a83f) (ReplayFast.packedGroup 6 0x4e2c0358d8100d2363c0de87670fd20a9c6cf80d50306366c08c8d830172364c15b84db09c236642dc836d1d9236542a083f8856f053c14f8d8b271601ac6c08d8f037a0a8c6c4808f0c6e03ec019862a829f053c05c8d9300d6360407d803321da18241d387db1dae090c17882b11b1d053e15b81831b3604646c180b91b2601ac6c086370066136c2708d990692053c0448d490b720db46ca835d10f10d26922806b1b02136c15b81831b36078431b80fb00660d24395876086db118c96143498306366c08c8d83006a004c04880031b2a3eec231855508021d3c2d3840b0fee3f7215bc1831b36009c0168ff31b2d0786013802d002603647a680d708ba365a0c1c1831b0e00cc6c781e106924e2c6c5829f056e0d7630482448693363c1a480b91b2603ec0358d8103c2186c3be87df1eae060c6c381bf09d204646c1811500d218dc0198f79280a00446c483a905461824125870b06090d2605c8d9301f601ac6c081e10c361df43ef8f570306361c0df84e900d218dc1a48f79280a4b9a1a4c1191b06045c69f938b1b160a7c7558609056d07860c18d8707da362c9c582f100d636040df80b91b2613a401982472872090a0c1c06b1b024f1c0f08d8b0172364c0c18d9f0c2a0d240358d81037e13a431b80fb056e48147bc43498172364c0358d8101f60a746c48d8f05e6160c30d418383c2362c0358d81037e02e46c984e90c6e03ec150858b0306088e08c8d83006a00cc04780911b12088c6ca41e183c249121a1c6152732054a0f0d38b00d636040df80b91b2613a408c8d830c6e00d4019825302a618546cf81e1011e02446c48d95054a088e232826f032210220f0c06b1b0218dc0df80b91b2613a407d8183a78e3de20a9d0a712e60ea208cc1190306367c013802d00260a842c582230306367c0358d81036e023405c8d9300d218dc221846508d61d9c6ca8d9b0fbe0d6427483a0823301ac6c081191b0e4f1c6c58d8f02a64e2c019834306ba0784a0d8d88868702e46c98027005a004c1a44153a716060c6cf81191b0e01ac6c081b70172364c31b80fb006a03541528d8f1b120bcc18d815328820d720c1c1191b0e01ac6c081831b164e2c1b641838922035405c8d930232361c30a806b1b0206dc07d8013053a36246c781f1284a0c6c17993a309b6138443383431b3636643c98f4d0f06365c9288182892302e46c981191b0e18540358d8109224f1c15b449180d6360408c8d8706db4f1c1a1c0b91b2611540358d81036e18dc04680690ece1f7c3b28f2f0232361c30a823c867b1d943b38f2f0fbe08f6819823c856f02e46c9806b1b0203ec013802d002603647a680d71b2e117422c8d9b10ca365208cc03302320adc9c5925f1b150ade08c82b700660cf41518d891b1e16241ae433d823243b215bc0b91b26009c016801308aa111c6cf8d97054e37aa08cc06b02f2431401981191b3a0adc7a6938b1b2e362c7c5829f1f7e0b9c1a78304856f18246c781191b3a189c6cf82b70172364c22a835d1b120cf40f0c0b91b2601ac6c0808d036e03ec31b8f7909c236642748d9b00d21d943e1875f0f060d0c0f0817e86bb02e46c9806b1b0202340db80fb0c6e3de42708d9909d2366c03487650f861d7c3c1903b201207860cd834b03c10ade05c8d931b3e11540358d81036e0234034863701f600d401982f107da362c9c58243156e1d7c3b280d51b121e0c40f831b0306150420490511b2904666c781790172364c0358027005a004c3248119054e0adc1a4c443088e3b6a15bc06b017205e43248119054e162c6c081b7011a01a431b87650f860adc84e83491b120cf618b8eac82334314974863d0dda046212ac45b1b2d02e612a806b1b0218cc0448d4906da0d7412a82f100d6360403480330c7218b47c58ab71b3e36746c58d890d4e4e2c12f8d8f037a02e48b8833d0f622e3a1b6cd8f06da352405a835d0c120954178806b1b0200cc1798d87048650b483c436d84aa0bc40358d81006612441b691452782367c89a86328923110c1ae825505e201ac6c0802d0066004c24880c10eee367412f82571b163f7c6c347778c5a18ca248c0130486361c12b82531b3a362c312936d1b3d0db61b680b3010d0db6221825500d636042488d97088a36541b686328923110c07d80b500d636043a2877302ae136c12a8013077a0efc6cc8d9d09be366c3ae8d8b04be1ddc24885a721ee47ec28d852114091dde3a687b10166110c1ae8255004e004c3bb8d870c72220c6cf8d8f1b12485c19e80b88eef095403593ca8ebb01ac6c0802d002603e46c78fdf05e6361a395c1bd1b1d0d7612a82f100d636041ae8633a78e361a1aec033048d09560358d8100d218dc07d82550886119c230845b08d2366c6ca8d971b3e06fc0488f4d0ece3de43fb84df1b320edc1e18d911b3a1a944ad425580d618cc76b874b011235243958d8704aa362c32f9145076e0f0c1ae8d908cbf4e2c7dc8ef30cbd0fc61dc8d9c86db01ac019844b0892367c6cd913505ce457c1b6811884ab00cc0098255053e0fc2395c0891a9218cc76b874b0ef63cbc31b86930e56362c05982548e5701ac31b863b04ae36741e183b9228a21ba31dc63b01051a4e12986110c77001c11a46339b1e01ac6c0863701f600d401381bd0562055426d83b30c1202246a49145076e)))) (q (q (ReplayFast.packedGroup 6 0x53e14c92e50112352400980d50886053c3978d9310be119c2308d971b36365488b862e829f02246a4806b002601dc0a787dd1e5e40c40b14583a5ca02246a4801301720a846cb80d71e9a110c234846508d6364c6ca8d9b1fa602447b4869d0a0a425c0208d8522ea41046c345058112352412b825d1b0e45d46c244ff80ae3b0a271c03906be0d9c2718d9089cf09dc15f44e392b636521d4c465054250221aec06b16410c66223900c83c3364c6c381e11b0a0c646cf8d5324890786145806d1e9a110c035801326c6367c232846b1b2a366c048835903c225d43b2882b0fb2183c79787451ed236741d0941309ba0bc41d48d9883c301ac00981bf1b0202240f08d490f761f743ef8f2f0e9e0d7431d431985524d848b28d488457367c2328d9508d6366c1ac809103d201b47a68443045607d40fe8d851b120a2413b911713261d943ec89110d561e9c7b4911f07420e8c33984e709c63fa418c8d8e8923362c355938b08d211846cf8d95048a07d40fe8d851b12096c7ba41598062366c2248f4d22ea3614020815908d211846cf8d9503fe367412e86a50106404c3a78d910fee11e42d5941c83ff07fc75f415981ea004c01740318026119c018829f01ea00ba018c03108ce34fc6c584910766136c28384ff1b02451432f87450ee6056227ecf4d05460a9c6c78d891b3e06f4047928e82b3091c178872b02b112467a6803706a60d7c1b38d911b2a11148bc8c0b1b12367c35493748063119c1db84f51b220ecc4bc83c3008600c46ca8d9d082e362c12f86ab2025105e009850487e3010406c808304b20fb607a8d8a873f094c145938b00d6004c3a48f7b010e1a4c8a2835d85e2058a1a4d3bd07e10d1e2368253271623a219ec74f0a32094c145938b12f2136c78b8d9b0a0e09ae6c7823d9b0206f420b422f88aa0a3c9c5822f1b12023c11e8d87273241ba11ecd99251a363c17e8d81228a13840de8e1a845f0a3c9c5822f22f24e646c3422fa0de3caa111c16502c613cc27e8c50840336741008d8b08be004c04480f71a92088c1298d8704530a9c313802e84474e2c35d845f044608bc6c487450452361c1539368845f02246a4808300860f2c6c8422980d63d1c7f382f11e7a4f2a111c0891a9203dc35d845f0026025c1528a211ff601d46c08d9307aa36648a284e1010e3fb43dd8d952506182420c931a8403436c6ce41eb868e363a0f0c06b002640d203bc1e11b024b949c58d8b1e9a365c00980770306217c6c980d903d6415c0f28f771b36143c27488951d4107ae9c593b31b1507869c58d8b1e9a365c009914527663dda0c1cd492716362c7a68d97016601ac00982a1053e0a746cf8d871b12183412b8f6d0f361f7c0c18d93223a45ac890835509b636440b283c92289060e6a4938b1b160a7c6c382570542367c306829d1b123db43cb880b0f82363c0c1815b80d6004c0b2816309b6141c1788d9b10a616343ca83170a82056a0c1d38b1b163d346cb80131b0236341a781831eee45120c1d38b1b160a7c6c38d8f05e6095c1508d9f0c1a0a746c48f6d1e8e1d143cb8ed7016205540028084829f004c06c8f4d1b2e4b949c58d8b1f06367c42f80d71b26116488e83591b2904661ac84510faa0e8c30a8d870c121eec26d806d0f921e7c048806b002604646c483f90ce215040a78d8b053e09140f4826b062e0c6c0adcf1d1b05053e0358013271620ac0de820082330d6422887d51f420e8a05cc0f91f0501ae01a80b91b2604646c1806b0886114c226835d1b3501ae05c8d9303d6367c0c18d9b029e02246a4806b1b0218dc034822902b60784111872b2045053e0f58d9f029e361c0c18d9b004e00b404490d11a92094c6c541eb82b6060c6cd822900d636040a78d8703c218dc05c822f1b25056e114814f1b0e02e46c9806b1b0218dc0ad823d045e367a0adc0d50452053c6c380b91b2601ac6c080fb01623d349c58d971b161d74150829d02b6367c6c4877b0c2a07aa11ec229029e361c0358d810c6e03ec1528d8f1b1206f41798fee845f1854a148d8e8453053c6c381831b3602e46c9806b1b02004c26d84e11b3208a47a6938b03c2365c6c580d50b6e1d74150829d0b4e367c6c486150576488c1a4422980d636043958d8f0172364c0358d8109c236640a78d8700d218dc07d82f304520cf46cf82230fb21d7c7a88f690e923dec11e860f073e367411783a98c760ea2117c14f1b0e02e46c9806b1b0201a407d822f0e6201ec7b3423d80d6360431b80690fb23dec7b4814f1b0e02e411e8d9287530f6c6a4433d829e361c05c8d9300d6360403486370c2a0cf40c18d9b0232360c01a80911b2a0ade23182b68453060c6cd81191b0600d406a822901220d766ca82b78aaa1022114c2291b1603040a78d8700d636040348637003e1f647bd82b71b3e0a946c486231fcd0ade05c8d930c6e18549cc823a8453053c6c380b91b2601ac6c080690c6e0a8414e8d9f1b12185404782290575053e0c18d9b0172364c0358d8100d218dc009814f01aa0a8c14f82a71b12363c6c58d9f011e06f49c587670fd20d2415b84db09c2169c2dc8d98856f0adc304806b1b0201a40a7829f1b164e2c31b82a31b12023c6c781bd0fb23da405c942e869304646c180b91b2615042aa83f91b290ade0a782a31b12023c31b829f1b16) (ReplayFast.packedGroup 6 0x367c1518d891b1e08ac9c580891a9201ac00981e304961d143d58087058636341a58f771ffa4512125c7e10d1d078e14382a71b3e0a8c6c48d8f045602246a4938b08aa114422b8d931b2a366c1df83b51b3a364484787450e9a1ec4161834b03c6066c81f915f1b0508ae0448d492716023c033806b0ce2365420c8d910086020c3a2874d0faa1ec411582bf058609946c6834b1ffa36040de882b08aa115c6c98d9b262e16ec0f1848500322ba2115c6a70d121a1c6ce83bf201a364a0acc08f00ce010412c827703da020c3a2874d0f3e1ec488f8f9502b20af419f8689105507fe0448d4904b236140fa912680f34fbc45d402f80e601dc9c580891a92019c009802f1b2e3d6c6ca809103fe364c03c844d06b2097c12c82011b0a36346cf916f25420bf414786091b1e36040de8f6a83ff00bc6cb80730026116c0ff4079805e365c039801300f2366c22e81ffa5ca035a03cc44d012200bc6cb807300ee4e2c0448d4900f208046cf828f222e1cd445d8609008245bc6c2407980ee02246a4801325ca035c22f8d9f0c160a3c88b8f5c805f01cc03b82a901123524009802f1b3a4b9412f80d700f212446c9911b1b3e08ac23584650496366c6ca82f1222e4fb42748ebd0f76001431140799b3a01e41d78d9280f3182422180891a9201dc009911b1b3e11946ca8fd30fba3da43d887f3277a16a40f2834b236a4e4a017c0770112352403c8d93088e00bc30486271b3e0a3c354817d030609646c293ad0d21060e0448d49103a4f620bec6a9088e02246a4938b0e8a1d3c3ea87f704f100be03c8d9300ee0aa40448d49002645bc6c2804104b24f643a687b127d60914115802e82b30a2427340798c5a07fc316801308d200ba03bc0891a92362c03b8d9d00f205f46cb81831b0e0a7c3168158830705f46cb8d8b00f201d400982690306112c2228d9f1b2a0a8404c80d683070a6412a8d890522023c0448d491b1a05f46cb8f4d1b16060c03387d91ef6259c15d43f99b1e0bcca0c429984aa36348d48d8a84d309546c48291011235240be8d971e9a362c03c818300ce0354221846708c211a46cd8d951b3e445c338808f0ece1f1434686a3059909566c68d8b069e09a20f5c043202505f66c580771b3a0efc03cd3b300ee01e46ce86c7059501e60f58d930306004c6cb80791b2a05f46c480971fc63f7c6c380711b0202246a4872b287621e20becd93030602246a48d9700f236547e987dd1e5e05f46c382910576095443c822985e22f9c6c0417d84c6364c0c180891a92365c03c8d951fa61f5c3f181eb00ee36740098073053e3c441148fdf2226367c04a82950ce20fe46c1887902fa24e203ccd931b2e111c0448d491e9a07ac0c180771b3a019c035801301323f7c6c3807927660a646c4823d1b1a367c6c791a9280a3da47bd83a710ce136c20bc2f105e64f7214cc01324623f8a12ac447011235247a6806704c636346c791a905e650147bd82ba80f307ac00980991fbe361c6cb8d9300ee36740448d490d7a367c14c8255049e361403c901b1ded01e603b8d9d0d7a367c6cb86c31a7e1c840448d4904d236243358d9b088e3d340c18013084236441aa908d00f245142d981e484d30a741644255811235247a6906e83d74ecc74141838306361c03b8d9d276608f46cf861503d6364a11cc5ab209a4f620f5c1831b0e01dc6ce93b3047a367c14c801300ea0efc1e183b91b2e36440f58fe3047236246cd808f03d108f635e88da8473004c03a8fe31b1202246a480431b2e3d340c18d870c12112c11c89790a0e45148b08fba8473365c00993710b5207920f5c46708c2366c6ca809103d30ee46c883c31b3202246a4911709e1060e03b8d9d053e060c7da8d968307182403b8d9d22f2362400981831b3e0a5414f802f03d6364c0448d4908863d343358d9b201e118c6ca83590ce202246a491751b0a010414f824503d24a4c8bc80671a7e444c11c93f71b0236347a08eab239a360a11ccadb158219b458b4183853e00bc064929300e64afa03bc0891a9201ac00992e500ee182428281831b0e105c8ba858d1b0a01040f58d930c16367c041846508d61d146ca8d9b0faa1eec6c684e927ce504a0f5c29f011235240ac8254830701dc97280130c1a183c6cf8d9302b70a847ea414f8472010479a4077829e02246a480731b0e095c03a8d9300e201dc0098d8f052e08f439784471b1a365c1a78f76829f02246a4814f04ae361c8ae8d8c829f160c6cf92e50c9202246a480130b1207ac6c386410532053c7f180d71b12060c7b68d8f0f2e3d1c3e0880b0e8a021c0ad8d81228a06f417993c104d107ae2c485831b3e4b9432480891a9201ac0098fdf075e364c974862b1b2e116422e88b31b2a366c0f5885b1b0a162c0b1807683d70d6488e87db0f820a7c178911703d63bf2315c0891a924b940358d3f1e9a162c6c2885b03ea1c3c8918d910632010c311c7df0e9e4f622c4d2e50112352400985891b0e105c14f91751b0a16342c58d9310be05646cb458d81123524035906300ed162e0448d490082110c0358013212e020c6ca874508c61f546cd83a7273a4fb4a0945898b06367c97280891a92004c14c814f1fc6035c6c481831eda363c3cb8f470f82202c3a285891b26115439745898112352404380830086056c6c883b72289)) (q (ReplayFast.packedGroup 6 0x360c0488d95011e3624003913f000e036403f87d502a61d3c3fb81191b3a1aac23b840b255d04660fe8007018245e475f811882a7001c06080891a9205ac84782591b3a45e46c291d5023101fe0448d49000e030c69f87450fde423c6ce91791b1a189c310870f05f2367c3798f630aae102c67e4077805e36040de800701b203040448d4900ce20ac3ec87451ed201fc9e280771b1636440b5908f04b236746c291d522de04666c98609063101fe89f800680ef00bc6c081bd0112352400380d9017a02ec0358d3f278a362c6c682f905fe01dc6c2804104b222ea03bc1f522450016178802f1b02363c0de800701b202246a4806700ee19147de82571b0a367403f882b1ea21d140028fba80ff001c0178d8101b202246a4808f001a36240aa92711dae364403cc74b1f7101de178802f1b02363c0de800701b202246a49145227e03d46c5825300ee36441db8d930232000c007905d0c2101de021816b11761d140078f47046900be00380f506ba01dc6c985071b3613ec6cc80891a92362c0178d8704a6001c06c839f0fe601e46cb84490b5611d423c8349277a45343548d911b3a36546cf816b0c4a0cf203cc0f7000d01de6c5802f1b0e0a2c0448d4904a60d7426d80770e8a1f547a3807902a608dc00b83a480f30d7426d80770e8a1f546c5802f1b0e0a2c0448d4904a63d1c0358d97088e0e8400b823505e23cf203bc06b0026058c0448d491b1600bc6c3825306ba136c00380d9017a02ec0358d3f05e21c4403b8d9b0a020fc40418d85008605640fd91231b2101de14580891a92094c0038453227e4f64349800920ce1e6a017c06b20c5001e0be80791b2e01fc03b802f1b0e0a2c0448d4904a64e2c0358013000e3644021816b11761d140078f47046a0bc41fc400783c2362404b807f000e364c03a8077005e361c14580891a92094c9c580670026060c3ec80911b2a118406b82a51b3e078c304867a83c7001c6c9802f1b0e0ee446f860d1b39078603f8077005e361c14580891a924e2c033808f0fb2060e0448d4900ee00bc6c3825300f2365c3a4816b1b22001c6c983b7073d05ae02193d880f301fc0038d9300ea01dc0178d87051602246a4938b00ce004c22d816b04024b9406b82a51b12023c0be87d90e9201e20bec0071b26363c0e081b91b361fac6c1416b9b3e001c6c9807f00ee00bc6c3828b011235241df83bd073e367442686a70c1a1a420acc06b0026058c17d8d8c80ff01dc0178d87051602246a48253271601fc13580071b2605646cd8449277505660038d9309ea4eec0448d49016a001c6c98077005e361c2228d95068e25e203fc0071b2601d40448d4900ee00bc6c3825300d6004c0b1816505e2141c6cd844908ae113c6cb8d9f1b2a08047ad82a51b123f9c7a3874500f3423c896400780d6004c03c80b5000d01e603c8d970112352403b938b005e361c145825302a61cba003c007206a01fa0a9c61502b101fe003807102a6113403f8d9482a701e46cb8077005e361c14580891a92094c9c581530686056630782011b3d01fe03c8d9700263d6c03c8d9700ee00bc6c3828b01123524129938b20de367c10082a50c1e36247b6879b1e8e1f7c3a283a500121842003c0791b2e01dc0178d87051602246a4825327163604003860900fe367c100872f1eba114c6ca8d9b02b2363c12982f320e61e5c7a38ed70e8a0ac4002861082b301e46cb85bb09b61384765836d1b3215340d98f2c80ff02246a48077005e361c1458253271641ba003cd8100ee00bc6c3828b01123524129938b00ce05646cf861508aa0d0c46f8f53094a20ac003815100fd056603c8d9700ee00bc6c3828b01123524129938b0552004c10086490c1e237c7ae887d1b2a366c0ac8d891eda3d1c3a28087211e45141e48d9082b32884941802b1fa2062203cc39d00ee00bc6c3828b01123524129938b0026354c0f084471b3e01e46c48097054a035c0388d810e5621fc08cc06710561f6445d90230e8a3dec003808702a208d203ccd8f005e361c0f8808f088e02246a480770516094c9c5806700d6004c03c87d920463dec26d8417046901e622380891a9201dc0178d870516094c0358013037a360403c82350f363d1c3a286110012059426d906680f306f4114402f805e0a9c6cf80770232365c354844b054636240478d8f050e031c039938b01123524035801302b236140fa81e300f2364c0be8d9b006218241d8824102d636040de942c82fb02246a4806700d607048f4882b00761fbc271407988964e2c0448d4902fa1824946807903ea01cc0448d4900d600ec02180391b220e14112417da23636740be818283c702246a48077005e0a1c1518d890232365c047825f1b3a07a46c981ff03c507a60448d490c5a07a40188d9a83c736440448d4900ee363412f8d9d271600bc14382a71b3e0a8c6c48d8f02b2361408c8d97073a0d541ef81e3251a0bfc39241e381123524033806b002634fc304862110ba088c7b484fd1b0104660178d8f054636241538d9f050e01dc9c580891a9205646c2811904be36746c683bf07aa0f2c6c98d991b22459c1174119854636240478d8f054e367c143938b011235240f186a71b3a0efc1e58d931b2211541aa8043010622ec3a281c103721f5408c8d9b1b060e846ca85bb09b60db20f1c287054e) (q (ReplayFast.packedGroup 6 0x2641d4467b81b6368233cc03d1ffd19ce0b788a48cd71374451465f8a7243aa151c1ab05450a960d182a48c8b1c2491341998392066231fc0ed249118f603791a68c77007c50746398b424d5a31bc0e924a918ce02f8f0e8c5f04ec09f806121fd18b60db8e788c5709ec74246278382465a2eec139026e1772311c3770a4e43d2310c52d243d186e97987188c231cfc13c45d38b8e174c5de45b3858e167633e866d2421165634a91ce8b1b3bac91b45838b3e417a08cc1190b05162e1f3901d07c9162629485ae8233318408c85931886165461b849f0af22cf41968bf51df205e42a3881310da3a7c4e54421a2921c520bac56b2181046663081190b16272c21091ab02e910862c48c5f0cba2b6a0bac1190a7a30a42c48c5f0a32454c43888730e7e1dfc35784210f6e07645f08a6902a204940ba458b8a7630da210c58b181104662c685c308da162408c42e18a4a0b8208ccc5f0e4e1ca41608c610df21a1408c84208b1b272c2b58c290ac6310c24e856f14d215b42c481250b1a101463083470a56046462d86fb114d16362b7858d0ada1674054801f232a4bac543459d8ade29a42df85630ada30641978bf50f6e2f8419a8c0925d6074c82a9303186e368c630458d8ade076c54645898b12123c63091c90b1a316c38f867d0cfe4ac41b585c318aa30646148c370a3219342e38377263a4c2c2f3458d98c2163429d8c370dfa14642c491c918b61674324866d15b63154389886b105e4a5459e459d8b1a14ec61b89cb0a7a30a4630848f121a243c7d185d5219229a409292a326611636630848f0b12170c2b5856f0ac630a45348c432392316c37d92ef1395162e15c8ada8b13123c2c4858b0d9a243448785990b2e3bdc9a4458b8b16165461b458b921e24340e38c610dfa162c61485932196310c0eb89cb25de29a22c5c56b0dee1c842c4c5930b2a3b2c9a485b90b2a30dc33f85970b2610142cc8c19121a243c0ed81d91396432c0568c61239e34dc6d18be08b072cf4196833b17ea0064534454d999a058a282c59d030d13f61c6890689e315c426844e781ea0792217c513020e10ba271c6532735130e33e8600894b0ae4738412187de048433a44918662267a228c68521050cfe19f872688830cac5b6442191ba1ab220bc44708ed1026024837b17160282144c06d05110fe6007863e87e30cac57443ed89361bf445343a58d721c821cfc4f717350d7637782e705ca46e490a4349a3be432a1a3c7070b2e1a743914343871a44a219fc35121a21c9219ec33b066a2dd217fc0df007a42647e942fd930e0bf4092812d13910bf64ff8123184d0bee07480ac85e711042b3840908710b06383872681671f5c3a383a101663eea15fc25d0bca0214906837e857b03fc36d42bb80be016c0d942b182120652152c10903860652151c0e90533016405442918b5e208c2a24289a702115439c427988e21ab213bd1af0e4109ae41787b5237e17a2134c2691cb638ec1278d7e84d3355c6b4825d1c45095e8f19113021e45e418542558bae19a433c424b9cf6398c18d8e1884871b542614237876247ba115c22b187a1bf437f9055190a08dc37e8cab065630ba11bd1e322260b8c500822f9de23f62115c6fd0df61bfc6498d2b1a3208a62ca87b68447088c092812914d5088e54e8123185508060ff8a93024630820ffc125025229820f4cd1303d214ac2968cfe83fb286468641f18132118c8ac4005800a36c46d382771b5d07a66898d211a2614a468441e383be03d41a841e1838647e20acc159143a281428d8a128307072c78e417d85c642b20b5cd7702d637140b98d5082d705c40b78d4e82b30564a2589fa82b3149c4fb4153851e3d7a08ccc5b0ca2317a07cc38b1eb102261c784d50dda241a03fc76d026501de1998b9e80d7040c7d940318a3a4c72017cb4f066e2f6a009c32d17dd003e37786e70605003622481c11055002608488c4800f112406f840f0a8606043c587870fd21d5c1fa8009014100160028e5f04fe38aa002c28504f63892001c003000e03d49ea8d8a800700bc00380d9017a02246a48003001a364c002913f27fe11240078d9b1b0e13d41354005a78a362c0448d4904a6361c9e28d8b000602246a480050581003e0068d9301123524224844b1b36367c31c8030801b001c223913e800b07d400380c10112352412280051b16097c6ce91d50c4e4f6c6c94005800e030400980f926da365c6cf84470c72364a001c00707da001c06c80891a92019c0178d811b1e06f400287d91ef620ac3a280031b0e0bcc3494003800602246a4800d008236140fa80070182090a006c003005e36046c781bd01123524033800701b20014415874501824a840a98d84800b000c6c7802f1b02001c06080bd00d6023c048800f1b1236540028d8503ee245c6c88077001a1d147a3807f2542361a03fc2f3046901de00380c10112352412982431b0d003600380891a9205ac89f4005800600bc6c08d8f0112352412c80051b0e0bcc4564005a582000e6c780051b0e01dc03f8d9100d6023c6c481fd0122365400380bd122e36140468d83001a000c178802f1b0206f406c80891a924f146c58119228a054c3a287730562136c1db8d930c36366c0aac5b906d9054e0448d4904b2001c06c80828233055479b8df880ff001c1f68077011a) (ReplayFast.packedGroup 6 0xcfe00d8ea08073006c01c42f780363a6217ac84510750b5e00d8593068a2382148ca01060909de2bd858c84cf006c275424390b209e2118c3770c461b4c36a8d1b0bcd05262958148845b08543278f30833f15ec786819f1061069e00d833e829b15e48e34149a6f64be20a0c18d0645033e2b2836e8197164c39140bd8e4e1b843748729254e4bac0c8818f0ac6156413b92d90cfe4ab204fc59b0a2101f60e181a303b901ee1c384f080eb0a8c0d5813b027e04343de4047808e09fc0f6809f0eb2099a039c0f525bd01c611f8c0c80df041c0b2406599020592015cfeb0e4900a61aa837a8037006c455801b066e22a2013d2a9122a09e200dc02700360bdc16b8887062247dc8ff402780360bdc16b80290b8a0bd4188892123ee241401388e7122623cc47f852d093a0cbc450857511de1edc2bc829107de0462013c2f705ae0bd400d8311120a47dc49085c5125e14a4094893b065624cc78a86fb048624dc43593010c85006e17b82d700521c7438f85c5019e032c05e807300e201bc032802b004e006c26082f5124205040ef81a706ca15d42b4840123d601d4494891312b2253c4b581291a9e377c6e28de900fa01ec118822d029205341f54075819e00ac200892100ea23cc47288ef0a4623fa03ac0cf00561004038806f0036009c490814102d6146403a85b11d3621ac43987fb10520cdc2d785790a2e12649c688d48b6301c4037816b0a32246c48f812921ae37a46e485430b5d130617b82d700521c7438f80cf0056130449088871126227419c88810aea15a44488401112e1714443833911020d9429191eb1119148e2938e9b10d621cc3fd88291f2e468c2d8402980520bdc16b892105e9033676b808080530bdc4a582f70b8a00a406684c1245a4f5c48d89290af2149c49a85af0df6209c491886d1e321c6432e892689830bdc17a40cd85ee0bd417b85c5019a227444986ff0981033617b85c5019a3acc296887310522342260d3f5126903364ac889d0a520332014c02905ee17144ac889d0a520bd4066c709120a1c9c4b585790b5e20943fd8b89122500a606682f70a460d3c3e082f50b8a149c065807500e601bc013801b00521c2448287271e3a15e449a85af0daa209441390d70ff621b408d84c10e3206cc1b886491aaa0f848488ff50e41148e2e291eb0a46224c48d852d1d3621cc41488cf23d601cc38487070a7e22c472745238b8a149c039806f05ae406c54c85230e311f0649788f285ef0bdc3e0889f066e22823e0c1d901990bde0cd82f7067622fa3c5c6ff16311d062b290f28c8f111c1d046158d0e0462272c5210b190c360588fba847b14743a040cd819a0cc419988be844b13345be40cd928e23ac0668941115e1e2c438883d065624ac112922d1231089611e894509c6250a066c225047a0c3406680bd00e601bc45782cf17f9089611e80cd017a006c0148669115e0b3c112830d00e601bc3fa423d847a191c4a0423d861a01d4039823d0f8213947178e1d0c2a38da272c4e50cda24fc45747c1803600a444a84e58c1227a4186823d00ea01cc3e044158b8e105211ec23d123213944754987893648aa4bac56b0b8508f64a3830d017a01cc4579065046619b411e91ed23e90c3647584e50619174e34386ac8ba317442e9497384b235924b3ca4b14ca2ce249cc4a91d390726843810f2232072454b491194a20ce459f431d8de60c74705490fa7e60cfa486c6fb0dfe2b82474c117286523762b984d891b7176c0fa860086930d2484148c5966e22e62938b309167103c42a48ad961e2eda0bfd23f02fd229e04a92e0914b0cac5af443b882601241aa831924c20df2008ce1b002210ea451c55502fb05f418f8f1c912b19b411244a58cba1292441c455074d19c6338861c90ff1c442898d710de207a243ec2af05722f32051c445081e11d47c780a290f714f443cc56b09b121be1aa886683d3426c63f415983d20562433c06d08aa3daa432c49f19810dfe25f804d06fd217e37984b5896e12d401c46a99d261aa4737485d8a3a149c57f485b964e2b1415a8af090a7338c5778ce6909b112c35484789047071c2e1481f89923b3a382d1130e0a1c92121c7fb0485207637d914a901705c47b081568fd71194201425181ca09423f4c09725551f9e0468fc88fc3137c31647af81c2097c3d7908e8fbb4e1c18547c58f8a28dc3268a308f8b193c32d8aac8f870ce419b8f7e8f833a5447c8e528f7f088c4c5812d13991eae22592f08f534bd400147a78e4a434439347a59db218b23cfd037008649a23ccc68f1fca1eea3cbc46523a11e5638590be8f2747c437690e28f171bec32a87148f1319a491247879c6639bc1268e4e8ebf037c3af477b8b9e1c0a3bcc11b23311dde01a802302851d960638a42889f02342a1844f287d080610089f9025a270a3afc40f0ebd1d8625391068ebf11147b2412581d20772091c75f153e04940918c2c8ebf28144c6812d139d1d762958cea8e7334cc2948d168e6b1224368429799720ca466f4293852e0a4c71e472f8b364f5a395d2d506560ce454446cd8662046212bc2e704ad186637d86188d770384779463b806618ea0e8c5e103a102962f080a4843714f410d46a781a24d12349c1b90f511a4612991628d1f113490e461d881a1872346c447206d1a262d4822a8753)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1672261c3f10c7a130c49181138dea1c2c2fb864925ca0d74379898b1e321c9c4c68113270d26368b7830a92470fc433e91cf0d32262c9728f190c92485437785db124e26344914993a8120f82491c9232429130e4c592e507e23c6433e864909861bbc2ed89270baa248c4c6c98b0e1616cc3db80d7039a0c2a491c31512451b2e385802b131a1c9231ed05507e218f41c692e507260e142d886cb13261c2c32487b7133600ac28384f7018223fc141499b8e16420c015898d854e0c2a31ed0550d96264c1f886490e161edc841802b01820a9c4c6863d0616141c27b901107c518f632486f10dde0b9417392e31e462e1c47f863d09ea0f9a4c6d0830e1600ac15387b70c0644a437788ff131a141c27b83dc8d97264c38583f125ca19248ef864513160d7406b84810b66167407886cb07263e6c37a92e50c92057c44390d50a0613cc1f246cb8c92241ca1a83e707c2176427d86ca93271c2c1f886f525ca19242eb8f19260e0ec482a8bfb24ea47bc34e823f0a22246c249498d8e160c2a4c5c69b239d25b62eb864917723c8c3f4496b866e24424accb3b065a0cec5f9801914cd253e19b832b06722d9c00c8a4c9297486c688852d1405251e60d811907de31124a2c3370656244400c8b6a928704345be48f38c06181c37688f2927f19240fa8f23127e09124a0c0d1017e0b3249fc0d511fe41a249dc31f09b123fe06080d5092d217642e88fe926f1364395c65d0e55124e24986028fd31bd497286490bfe1c7c3f4491b81ee125a1ccc01f0732246c499c649216a1bd497285ff0dda1b9c3f4492f826e3452495cd5509b1249e1228c0b26e518f637a92e50c9207ec31e851107c1248e2ed8245001d236e4bc84388d974b9432486cb242a018c2d888db06151b2e33e86ef0d95246e97286490c0e18041cc8886872b0e5488191f091b719f446d821e8d97176c1858c0b22ea1b2a193c70b22263bc4193490f8e16463a47ac91b243234023e2c7c51a0614944ff47c58a56147450646239f020f8a2eec3830c450fc63e285dd07e24b943248927091e1c2c3db91cf20aa2aec9be85790b32164c34280d711ea243c4958ad70caa4e12487c64d0cb6248c5798b1d161217249c44297925e243c32a8296925f193432d8ae69257337c32a8aec925300dc97647c5924e07643e24927924e00643e2c5dd12ce193432d87c506722b62493c5dd124b136432d86551782314a491c64d16051416257850492434b9432486cf123f074c1a244d989b20cac19b8ab289b32b241968ab080e3177c038430585c608ba120c33b156508be8f19113260a08ba038c23f00e21d8c103415d8e1e0c0c182824102ba383a1c8c39107ce014c26c44939f020f82240c4810926035a47fcaf70a422be22eecf1907e1134e2b986ed0bba134a148c2e3052123d633f873501d60fea429c67f1e351fa631984d68a2f145c4df8525183d145e28e852b13810fc658a851720aa0fc228bc3f111ea196c32b87e915f6145c42947e991ea195c32d87e910a723fc51a47e991ea196c32b899b162244441958ae9222648bc1318b0b16462e243ff8843252e50321f8cb1507e24b94429834722821edc2cc87e887e30fc458a49198f6e11ac8e7470588d60a8406b43f191ea196c32b8b11160a444432d86570a421bf438b886b108a1c3c59185c90e0a0fc2429c8f50cae24644294905920a347c2928a1a920b14b42908a1090ff057c43f432785c61edc185859914020594193803323c923d648288f49237149428e89fc87f31c3c15083f8920b2c5448292e5068e45041f5429185220c8248cc3312221245e17191e314020c2a48ac23f21612416482891518ad145e97286f70ae6129c9e4885707220e0c09b85b10a2d245619b8bc492271a7c34e80d6920b241432e8ae506564442487cae506522bb2482c01911e923fe19c911091eb444419c8aa90cba28ba479c71f09a112c625888968d531aa474748ef867204623b0c3111d211cd633f87348a6f14dc3b048eb893e4182473c2e31c850986130929491cb1c2c3db91cf2402444a470c265259909de2908276908320b4420940c91b312a487b907d12d923560e28168828307540e78ec9003605022d1c5a301ad23468a080d6919f233c468840f081a36ca468ce7d082636da467cdb91d12104473f48c78b321a8439448bfa15e06ca458c72727e21c920c2d3f3030a1632457c59f0e51229e16388a6915702f438591e30f6e095c2cc819491531d6439248a7868a1d6447a42eba10a065417593d08fd3076c06b40bd8b2602f200dc01b0fd1228600d88a690ff006c43f489f8036437242fc01b10bd12d600d84b4913b006c48741e9803607a2319c01b0c651e9e00d87a68ecb006c3b245dd803617721aec01b06b907c600d81f0912f006c5bd434980360d2244ac01b1eb5224e00d89168173006c05c489180364afa446c01b1921221e00d90d29103006c492485980362882418c01b2845209e00d8dea904b006c46347c1803623623acc01b21951c7600d90d08da7006c68e46438036269a311c01b1759171600d88e08b63006c618458d8036511223dc01b08f5156600d93de8a47006c9fc451780364ee2288c01b237113ae00d8fe28983006c8ad4495803642921f5c01b21910e1e00d849486df006c7f9434580363bda06bc01b01ad) (ReplayFast.packedGroup 6 0x467a49fc331127d250e13c893ba5520536342814c89db0ce44bd40a5947e13b4052893b268e0cc449d40a581121bfc389886b105e464c49d80a5066a498a49fc33512fd24ee04486ff0e2621ac417934b23262136999933f04262cb23dfc3351555088e3df822314051f0634382788b4716942d1478f81aa1f0235ac0db0f1d0fe635a8a3e853f0a7c1fc42318a4e08c2072c0e5109918ae06d862a926f19a487743998cda0e6211bc669046d24ce26489428c7700d431d44cb835a132c09f48b780ce22da497c03523790afe02082be8473038c11c47ab851e1eaa3e0c0c90f8120660688c7a8f1f01243c747c58376206217fc0df20f50af620782fe849f05cc15e414f849e053a003c1bb000d147e3e2851e924b03a46b346db82e61b6a1aec66d06b923d69f9883091d3029478348d1866e2d12052c0a509f123168aa8118867b0cf45454897912e147429589d6912f27542928ca690cb26042928a8290a31a7444f45d582da38422afd181095e225a120c865197d022642880890baa2ecc26c865d0abd05f60be82411455229648d8ff707c121460448c250cba207e55a940690071c7c3798b5311d11fa63f48b31065a2faa3f4c33711491cd629e816705c11c8e00c894509250a0600c8116840b0a041024717846e2d5487746d193d61494674469f868e471c34f83ea82cf059c4b484ad24ed1b3e0ed88d08d731c1c85f46758e6a19d451c43958d020e5234dc8c5067629742938a628ceb0cb452b465586724cf22eac5d50cba248c32e881f0cba28a2311c3390d3628ea2eac08907e1166661c852513990cfe160859922820cfa2dbcbdd067229da2a7c56b085d13f629c90e887330e3ca1a4297996615ec65741758c9a282a044cf19052e05d4044839910a10bce0ea83488113022451f4175a5ca192424790bd02ea14f4368858b0b3203bc7c88759261a1b3c16bc6e90f4d022614b8f190c92022424790bd0a7a15ac36883911d8a162a044c2970b6e24f404485b30dce3cb43934297852e19f416b86f5102a28fc32482970cfa175435c82d7852e0bcc16b84ed8dea24ca179ca3f05af0a5c37a867d124a4b9432482970cfa17542d986f505ae1fa477c87210aee063c2a787590e510b5e33e848506860e3427e8fd11ee2176417942979e321c8c32a905503b2188c14b892f126e4b9416b80710be623d4038871710d621a466c8845100619d4199895d16a226b45e18ba10ede13b233ac9e3198a334463c8cbd19c22eec276c1510b9e0fbc276860b0ce924de9c28cde925f19343e280a48c47076432486228cab3c6439180190ca9248637f93528d7301c418886b88da3165c34c87288d73123c36883510d722482368c48f25ca192448f86d08b6f3c642db45f38df617ca1ccc67d25ca15cc49e838f07321bb44978886926719f48ce84f8924b46743f44851803224922dbc9670c9a16da044c649127a0e3c04485db10a250d2491c339066e289a470d351184d215e42b8a27066e28a242bc339103d214e514881f86762ac23f4cf190cab136432a85b68d6b006427c45058a0a0cb41958b288a0b2d0c19b8bce885f1c341d88539094e10bc42b418b8a0a12bc0c593648c4f1b7c19986b4822f045c5f8832d167113e65ad84f9205a2cb222bc4570c4d1f76656852513b11cd619d832f16551cae19c8a3a846f1c3411b47238e46259c32d8a2706722ac2391c33712ce0cec98c469b866e4d7231ec2db11c1188e429869b1dfa1cd22f9c6fd0dfe322a2dbc94f12b11676188889c8abf124c19b8bbe8aa71c1c77c80bd0e4e1c94175c1cb05d5124e59f8481865a2fda076c0ed265d0fc6488896b067629aa0bec32f065a289a08bc32b066e2d92089c107270d01c61f8863d00e205f408b8113071e1c2c37a8d251e4612042fa84930de21fa2240c1171a4a044c1c7870b0dea19249968d310bfe24cc37685711a761c9c49f87dc82fb0fc431e807124424c1c08b8113071e1c2c97286491a4a12044b6805f27421bc4873817c822f044c1c786491772045a089c38f25ca19241ae81132869130e4bb90590e45124e385855286df188c8f7417d8bae1c2c2fe87270e4a1a742d380bf039a125c7ec937f092501c60be863d00e20dbc9728d251e46087c2d881f509731c2c3ee87b686df18f438586490046018c02a900b06de1c9c82c85b707c10dbe31e853e82fb01c431e870b07e21bd497285d706de1c9c2c9817d1a4a3c8c25c888c82fb1c2c1b787270b26243c8a083f10bae01c426186490042007c03182710bfe05f438f82bb23c624da1b7c0710c7a14fc1b792e509031c2c3938d251e46087c2d8823f0fb90dbe38592e50c92018c02a872722820dbc1f34071898601c432483f10c7a1c2c37a92e5022e0e4c1c285b1090217cc2a9c02b0d960344032448187e2130c03886490c7a045c1c992e50c02221c2ed83850b621c2c8e7825700560a9c7e080c105423b0c6aa893a822f0d0c38586030c0e1bb437785d90e3e00ac39386cb0182034406a8a0102ca157c00f85a71d8616e4805407187e21bd42eb92e504aa19245dc8385111a16c491286810e3e130c31e870b22821c9c03884b9103e00cc08b88f104e2478c395893a80e31c2c972864910be154c8f1807082274b9478c870b0dea473c34c93e113161924393898d0226073470784811326)) (q (ReplayFast.packedGroup 6 0x21924b2c11907e220e44ac47858f0a2b52479c33914e9219618887f48f0b0ce4516417d82fa0e641f8417d8ad605f428c838f21ce4cac8cf90ff0de212b409d80210f0a19d419c832b10c905f618886a30ad6022437a838f21ce14f4995919f11e643fc37486f1095a19a409d85f30042014c389896d048e21c439f817d05524f4c35993e112c905f666b817c93c320c453142eb8e124f5c841859b05d527764be852b0cab19549b349db82321a1434387250e0e25624bec9db06720cdc4be49db933e0cec4bf49d99062292419b8a6290630cec19c8b3684db09b441849d7a2f20c7a2adc5630ab521f633694348abb0194500938701a6100c2ae485b90fa216a318c7250e4e13bc31849d59ff20f6421c48058e16201418549d19f220f924e5c70b01a200aa4d5c8f71f95269e33e866d1fb5266e0448718932702fc9f4498d88be1174394498186da4b624bdca3715ea02745624901868a0e94457487d90fa339c43e890092e733cc69683ef1a712106420919292db0c843138e9c927f0d648a1868e9213022449f890912da20e45b38b85194525b65b48b85194924264b68cb483171c24484859b0315168e2d1872692db20e465b496b80b60b424aec52d1a09184637f917d11de21c45b1861116b924762e7891c928b14ac4ec452999e233b429489f4923b1a1c1f7847112390bd61f782f4927f31b46338c650f8231aa480c2b316fd126e24d8a91093e2a4a3eec9010fb9242e85b8278814b14f405242f5a3760bd42714839a2fa20e4271449b893a126c55049018a5a14844eb48fb920216ba47bcb57135614945cf42498a9e092242ec85d16262c1c28d8afc91df0acc21048c781a2034c46348d19d921c9a3dfc8bf0f7e23c23fec7fd0b151cee39d8d3883174c5c0c547638ec61c92402c5010e4d061e2d081868c2f1ea46e545d38ba63c7c94544378b8e185a19ac335086d1efe02e80aa8f470dc492b478586420ac4313c0d10c4d1cee65d8265178d12d68d884b50ab502ae45f80ab017e3c722f4d10b0bd11ce62b193228e6b14ac36847338e7228921ffc3ff21411c5e28183068bab37d42ea8d7c89633edc25880388d9f37cc6f88dee82e3393c0b88dfa8d9b2c0445d80db1b71182e305860d0c1e3a1a305ce490c163952313c271063d094e3138d6f1ab6094c71446279c8225cc70f45e79c3a36a413f8e3c8a9f030406881de8a8b077c06882cc89a700fc01e8002894b1a04838448995ea0fbc58643478ff646da19fc347067e208c367447d9d0e39543078e9487f7221c2d891c2824b15b424483fb104604921fdc48907f64c3a217c38b0e81107626993a486e71e14296852b198508e62248238813f12bc384809e867b19a438b417f893a3c147cb943107de151402680ff037605fc0984295921611f485582950f450cd64bc83de84832eec12043298b92179c402873a861f12a452c841c814b03e488087bd0716120c25589751e4e3b4421c407780ee234403b80a50a560cf41878cc7066a2a6a187c33d061e0294296807706520dcc29b83710ad6153c99587bf1c1a0cd4553437391de2a92194c07719ba153c2b5853719ca4cac1b88328867b01dc052852b27f60c3c052852d00ee046419880a50a3215cc25384d106e201dc66e854f26563394194ce0d19c10c3e052852500ee1b346694077861e01dc39a430f80ee0294295830f065231c419a8a7086530c3c052852d0a4a01dc194833d217a0cd453a433d8a4a0cd4539432998e642f463b430f814a14b4295852500ee0c3c194807721450ca605280770a4a14b4187857306524cac19e4329814a15cc03b85250a5a0c3c19490bd0a4a0cf61988bd68653325c643842f27922ed464c430f98e6415463b4077861e01dc49f833c80ef0c3c03b80a5067a0dcc82a80190652342a1b9c0770c4e029219ec4a5061f0294295942700ef01dc16ec491094901de05285250a5a0b7418780770ad64cac0528525061e0cc41998b3280ef01dc1c7929b06e50c3e16e80a50a5a1494187856b265623da187c95d0ae60cf216ec3f9217a029428c83f90a4a23ec399819b061e086c16e48fb814a14b4292808918061bfc38a886b105e23dc29b83711e263c1a47bcbff066e2dc23c2c9dd0a4e2782399c33118910dce19a932885bf26fc29389c485bb1bfc044833105ba30cc16d894485bb1bfc044871510d620440b383311866304447b88fb0b9225148a88ea90dba0b7c16e8371009e0dcc8cf90ff0e6612ac6178785080e0fbc75191331c0525769958cce928b1c5443585c922a221841b8894491a31b344f240a5814a046419880a51e011cd64e88331136d0296052869f9df623445e840a5947e029434f84918666124234fc0a5094b268c19b89ba814b257405280890dfe1c4c438883d06261a7c39a82cb103e138c25283310cd24e3a4b4c2af174d1a7e1fc869f12ba029404486ff0e2621c441e831305964edc4b4896b09c62cb460382b30cd239c24b5c69f07f22b2c4b4c6ff066e2dbc9528f1509f22dc45ce8b7291db0acc5b8469f814a0c4c34f83f9103e1cd415c82cb0a7a39ba39ac0a518491a7e052895d06260fe49db857301121bfc3898871107a207c271873511da301c1658b2d26560acc5ff81510d3e2e6c700473592ba15cc18983f9066e4cac39a8b7092bb23a451f49458932) (q (ReplayFast.packedGroup 6 0x255427c41fd8ade17141c382668147037c051414f87de23aa055c2011305003e19c8aa2800b0534002800f122209543c481d900321c7c1c2838f0e1e175c37a91a5111a16c4499880311e202ac288855f0aba08fc18540dda7a63ec48e7400f801e0e641c780052536053404481d90f6e24644e585a721fe146424c400f829a03748e789191f620d3c00740dd800a066c04481d903aa053c29f815901ba12620a7c14d239e1a1400280190112053c0e4c49903fa252c4a486fb11de13620a7d2e5069103761a5867d0cda16cc43e90a9124e39d472c8e3922e63f0c6e14005800a0e3c488839901ba05dc0a6400581ba053404486f5029e146411e85d71d2e2444334870f015e07240ac8949046e0ec448c876312360f9495d8004847b053c06e814d02b218442bb93c302ef1c2c2a7802a829f053437a817701ba053404491cf1232053c2a786a0829f24643db870b0cfa19b47d685b3047a42a44c586ef124e09c4185827f09ee0734707400f8cfa19b47d690a9124e003a06ec14f029a1bd406e81778bae1cd206ec0dd029a473c3db90550f2a22ac34285790e6e1fb428f84ed112e173c97e854902f6126a06ec0dd029f0e3c8cf86e90a7a43fc48882570299037606e814d029e473c48c879505421a841828674829f053433e866d1f5a4d0477a91130ce9037606e814d0b721eda06ec9a7011204fc06e89110cd202bc73a8e391bea370c14289a481bb053417880890cea1c64171911313ae0bec43982630efe04fc1f8933712fa207417e80031bce376c6f0817701ba053a12bc67523c6095c0e98194864f41541934787866e2682381c703023109fe09f8e691c72370c6fa827f13491cd60e486758f8619d20e4c70f05c6444c8f183051de23c240e48fd889331c64438873f0032126439146d196924e1c18046118b361eda276c6d10e6a14744f6417d8e16069a0a6c17d029a13b400c85048c0b1a9c139417d89da053400c817d09b1126624c832b066e30ec4a78b690f822d7224cc119002612643e0895882fb05340be878709da18142b9801926560cac3ee4605829a13b4302817d01121bfc3898873105221c439f833700321c8c1958b5d16c6242449d86108f0f05f4044878709da2194195833718762d7c293885690cb13b430287230299215e37f8f9310721c4c43888730e7e20a44a88c3b1286253a3c3c14d176601da302c3990c0a1bd40a6867d23fa467474b817d01121e1c16a83370656253c5b0925916bd1e1e37a814d0cfa46740be8703866e3e4a302d187029905f6381814d09da05f42b9932b280505f60be87030232181460d8839182e1e161c789108c0b05340be870309da04643918839071e24443028b8516751c0e08c817d029a1bfc04484ed0032124c41c89590e0e004c24c919108e221c44398b190e7e20a415988b9004d13b603b81d902991266597832d17d1091e59a832d17d905f60a68077230e19f437a919d119205f42d98349280505f60448e97029a461c854824710fa1bfc3898871107a19f408c89590466173c38186850cda3c9472c401380262cda0a6c17d029a195211ec5b3213e21f20a6c23d029a188a11ec787029b126408c80890dfe01dc0a68e972152091c11e87850e2621c441e886b0ff63eb42d9887d0dce0dc477492e50e4a0d2434284ec8f0b3a5c044852714c6305456a8c4b0cda16cc43e8233213e36ac04e8b36847b053411e807689db30d43bd8ad0847b19f43368fdb1f5a1b9c972823c8933126437f814d00ee0224276871310d61fec19c8fad0b6621f437383711f2e4e0c97287250e4e16843ac44ed829a01dc293851d0b664b941a49394893313b40be814d01121bfc389886b0ff619f437a887d06e21262276c51d067241549d7423da31e229a0a6c3f1116a053419c84ed029a248c0a68339066e293c0a680890dfe1c544358337067208f4438883d102205f4271832b0f0a2a1482a80bd093650545d74785847a0534195833706721bd42a98a3c847b053411e833902fa4d0a11ec14d067208f4276c337148108f60a680890dfe1c5419c887310520cdc2768a48829b022437f871510e21cfc08c8857047a1e1441c886514b6298c533847104f2149c0a68eec90cb022437f871510ae08f419d89e1165e21cc41484ec8f0b21cc414878509da2b3211ec119047a214c41c88651222299a432c33b12222cea11ec85702321bd41b88865107208f453385530ce908f61b886f5047a0cbc19d88f30aa62caa479d0551869219611e905515a1215e0be86548d670cec59444ed8a4e505a24cc65506720cdc9928f97148d092659a833b14c105f6124808902fa0e3c1cc84991222146487f84ed11e614b44be44ed97b62f8c5e98bdf023224745ec449989320e3c1248911073205f4276933707e220e44a744ed871e24441cc81190c0a14b44e4883913991266124838f12220e640be8089121a1c5443887850e7e14b427684988c0b313c41c8c4a89332b3456e81190f822b62124c08902fa0e3c1cc88b510ae181438f891112ca126435982488933134424c88fd129e173c99b4249862209244328f86922319a45dc48b58c461e1e9ae8b288c0b1e2437a838f0c0a1bb437388b50c0e0e640be808910ae1e1c359c2a90dfe1c4c438873f13b2259419b89110d6611c49af478790ca0c443c3486587b6) (ReplayFast.packedGroup 6 0x9e6930802884d717744404207806201da0cfd111066e0c2a018c089006103562cf90fc806300c40ec8031033e074446480d50e12061206ac03104f2067c16d870704f2067c01886f703a2232416d86e9072e1b9c3758575207a12640ea81cf0716495c09b81a3035609ac10480d504ae3cfc7ef8fb1040e437c1ff803881ab263406a84390356495a16dc1d109321c6443588450e4e1c94342846b11a210bc25481a30e064b4485042798062067c2ba91a5062209e486781a684f300c418885e1033e15d48d282790cfe0a5416d8709034d0b6e1888575234a073c29f8e910cde1c1c8a082db0f4e11ec354872281ab03541fe81f106f21ca216fc59f0d3a471a118c231065609fa126ce391cb2093473a429592920cdc13fc2df0a5614b4611427983b200c2135c5730e3243644358119105e09ac2f6811b06e21d0445f423192ba2514654419f8bc2064611080ca809f3a9c8e2403180ee022402786f7046219d477c82eb066e00c437e86ff169500c61189337033e00c40278675066e1bdc77c82eb0b921c548a88ea910d60dc419c82ed10c20644522849f148d08c60cf804f0dee4cdc01886751df205e4175940f0e2a45444358371102206444f0836f1f3209220c8d3a7130215c4254863903221d0498980590872121c0ef419f809e1bdc99b80310cea4e9c2a980bd1df20d3c46382b112721e8c8a8404f84624cdc02786550b92188c37f82d506720cdc1cc8a49148a149c9eb88fd0b361274523404f8caa4cdc11882790d661bfc33a83170b920d2c754871522a2013c435887110621a6c1ba882f0ff6211441e873f033e0fc44ed827f0d5a1abc33b935908e620e43d0419f8676230445e83170062102c78c8ab109da4d64255820d046644340cf8619023e24fc14a4279a66e295451c8b4d145108c633a9055017a08c499b85c9066e09e419c871921b21cac24d886b05da1bfc43042318caa4cdc33a8231068e0e1c05e833b04924bbc4cf43878b92297405e905514c2297c28e83990e260b4c435831f064225fc422826302f219dc8d68b82868f08c452a8bd520aa2f5c28e871310d60d1c4db427f858215e449a4279a0aa0532124c24906724e0c1244243806a0652018c089048600c413c86ff098a082475483390b922a3a13cc33914dd090e01882430cb62b32121c0310a0a2f4a018c08900620ce401884c504120cbc12181190b92464c86c8ea9105a146436a86ff281e203c9408bcf282a2f62121c921118908c682a940e8063022428f8031098a082411882430dfe3e1438a8ea910e2172439f8aab154a1c1c78c872504f22aba121c4c5041229d47c28a790e0e3c643928a7b14fa1a1412191928463131410482310dfe1c5413f886a8463082485e8a730dfa455453d4031898a08241c3803104610e1e37f87151d5221ac2e48386846329c41188a74806329c41bb85ed106a4154400803114e5147e0448a550a0b1bfc2628209118913160658a3e896b0ddc26244ab95a22ccc94a8c34893323dc19b940288af422c84f83de889f015c3a0436f96660cec52f434fa17a17ca0a6c14d0dbd0c3e00e80d6802730ec00943058ad212d2179c565061d01ee255807a82bb0b9c0ae414188d6050216dc70710a108f6334836e845f06ec22741c98536115a0c7c72307e1053e47291e280eb016403a40cb819602240c789190f6e473c0ea81cf0036444c0a791411192035a0a7c0050112063c065814f03aa1edc8e781cf0036444c0ec868501121a0c83581c88197053c065825722f64f4c7d88707030b0c440d340cb829e0014044818f01961a0c12b872512824f4c370881521bd032e0a780050112063c96e868320d647f437080cb0622056429f8d44829f02240c7814f1232473c0c288c9039e16320a7c22f0112063c0a786850d2a006411e82db0be6141426c87150a9221c408c8959107a1dea16dc01911920bca0a7c0050112063c117814e847b0014044818f045e0a020a7c0191192095c78c872521061ca437086f90af208f414084d90a9204642e486b116562ca45978b33166a0b6c0a7423d839e15a4480422f811207640c7c675000a0d3c0c7822f0f6e15e48e7870b2226478c13192010dee08f41828217115a0854310898e860b1bdc09f8685108226246a0423d893208f44c88acd02922b3a11ec30513ba4be2117c18f045e19d20bdc17b17ed08be3ca822e831f0d3c11e818f0a3e248c10a83371f0a188c19c83f122fa29245208a4d10e21c1c39f890a84f31a1413c451f90a6153c1f8833b0566296c52a851f14c5153e5948b3f166e2cbc8be887110e61cfc41482790d0a23ec84185211665063e11e834f0cea063c4918f190a9308547c2894e831f214c08c8ef902f23c6427685f30a92063c3588b371666254c59a45498d62126659b8b2f04622cc211ec675047a126228fc4710f15063e37b93f3031e1594480825689db1c242ce422f85c608bc4554499817a3be412b8941032a00cc00f803522ae23d21ccc51d130d08f678c93f31156095c45380d3047909fe417827e870f2a6c5198377042a466a13fc26b0bda046c13f4305905e0c121a7c00512cd0c2e18586570f190c2e55f865d17890c168d9833b0caa0ddc52d427f86e221ea133c8ad0426085445c425786220d4211ed2e5123d053619b8516800b001418a814d0403)))) (q (q (ReplayFast.packedGroup 6 0x358c0518e4f01ee393405f8d4302e205cc6ef806f020e142428083630c660aaa075c08301ee393420580ea855b350c39041eb87763922072c40b081e25bc72540a381de03a46d480f71c9a028c72484470106030c06080bb1ac6130471f81eb055a0aac07282090176030c06084c11c7e03dc7268447055a192401e80d906aa16043aa875b1ed21f3c3fb868d06320df496284770e0210dc885910e8b0302ec06180c1098216e401e80d90142066c770455189b61a32155ce3f1c3a1aa47cf91f283d7102c04180e91b5203dc72680eb881e392c209896f1c8d039e26d87ba8147020c07b8e4d076e13d472383c31ca6028c6d480e701d6358c5fe8e3f211e1aac3a681eb1036392c4bc86090112198a051c0a30d350aa622585f28147020c1db8e4701ee39342098d4301860f0c72984f505521aac1e28d6317fa0ab42dc8ec903d6112c7258e5512f2154483a408381ee393406180bf0182394422480830b56393c077849501ea358c6d48e3f0146392415583c3055b03dc72680d91ca6196c35591308557020c0518e49017e030406180f71c9a394424a8da90b56393c20983b71c8d028e05f80c1018603dc7268e51092a36a40518e4b0c4602fc06080c3092a36a407a8e3f0ade02fc06080c301ee393424a8da901de358c01e806701ea38fc2d58e4f0892036442a87550eb63da43a487f70cb619e423b82ad1eca160434680e5879e391a051c0f71c9a03d471f80bf0182030c24a8da901de358c2248359081e028c45987550ea23da43e487bb0af60fd2051c0c10add020e07b8e4d1ca211240418e4901d236a407780f51ac638fc01e80e51c96103c31780a305564762072c0ef1ac600f407a8e3f01ca03dc726844901b21ab423a91d90fe21fd43a9885504f61632356c0f71c9a030c311c40b08264f3c72340e59caa1a6c045806d01ee393406c828f0c460392354cd630fea4f9470e469d8fd63952041c0830d2a1a6e07a8e3e8d2b0a3472246618776358a32dc6910cf1020e041865581d236a2041c0f71c9a394422480d90116020c6fd8069037e20ac3b387ef104211d42058413081e391c72585150a82161c26f8643876e393a041c08b01ee3934728844901b2030c06080bb01de19846b18e3f00ce188404146398772394a041c03d01ee393406c87450fde020c23a869108260ee4723462f9ac6019c04580f71c9a112406c840f08ea188e3f78621801a39122b7c28504f615bc70e4619a4de38f230bd24d1c2518068bf91f304f638742c6d0bb1c79160e1ea8e528adf42e471e446989ee37ea130c2b30426098222bc5830e4a061c2c641e38622078a200cadf067228da17ec22302460bf440e8f8c861316c4184430f98ba0cdc5e442c9930a081c091412d94fe04b4641416b8b86158c98789750ade18040b584010a2a115c38f84690d7a0a841f380f50592074c1878ec288d30bec43e813f098a16a47ed83c70246174c00186cf1b9a37646ee8d4d1bae374c045897b129a2e3407084870556374400687ee8803115c43e813f098a0f7c09180ef21163b0c00f8023232a10042e98dc70d9e377430b8dd688af21f409f84c50d0a030c234846508ae0f7409186490d7a1b3c00185d319e62e3467c8dcd04f621020b5c6010b86158c2b78975261e1e5c0b580c308d202bc09f84c5050619b480081230ba646540018dd91bba375c6e3840f0c2f150c677416ba61e170c2b187970ade25d409f8601098a1c7c35185a902d6269c7ed83d30772048c2e98dd51b9a37646ed8ddd1a9a375c22980e109ba3ae43dd416ba61e170c2b78975027e180426286bd054203d414183bb024605ac97280d682d7074c0e2831502d6373c6f68d4f04ba2672300c6010d7a03d430b80631dc60f9415084690c32074c7454619a306035a30bc6010d7a3b8c1f34601934e08822ffc55512ad105637d8415263d0dd61ba8616811f023c82145f38d4a11da2f6ce371ce60a146df45eb83aa035a2e9cd350ba62c7c9d58b408bbb24f429f45d396362c7c5e345c594a649e22cec65d11dd15de2c984a921ee236439c90e10c5d134e2698fba8abf05943218162822b1bcc0fd81151125100e925840303124aca2aed317120e19b42ec932107c10b6e16d933f180a08445bb4201a74e081c2f0822101960c541004553803209ca21ec093013210f22a7cd2f192a08cc586454984421bd433e88150a3f00646dd4505867229fa276c21315c5130e637832b17c912d65ac833717c903e629e80f88957121c5cb926681db016c0768ff523f9121e222840d10ed106e3b987d509d2114c6b0924685d3106c17442af890e268c15c82af1365126e24d82b905662dba24dcb99055e3322243c2b3055e279a1b4c3690985110622088ed19a90b3e27380d101ea0b3a23dc627272d113e3408ea488830ae44b4442f80ce01b46ba43ff8e161b443db43fd943e26d2122ce4908a639420afc393070a14440af82e70eca0912173c71105cd0e6611b823f0cd20ec437a85eb262a21fc28843978e2621c439f85d283d317fc300806303d10e1e361866e86f30854936437580061ea41428de286df26541bb8996842f085c4c78215133d0a4682a829085cf0b9c863434f8272113a1a3c79d09690c5e1858b41065a2fe2185c33708810bae385929e842f085c9fe42918e160a4216dc5e11099) (ReplayFast.packedGroup 6 0x4b2c67b4037801a391c03082e725ca03a401b821d19ee09ac5be40e980c20c2205bc00d1c8e36a40088e3f09fe358c01e80e9033608e4727817102e6377c8e0831b0556394c5fe86ab016d0c6e26d892f06be392c91d8e48855703a4008800d1c8e13fc6b182391c9e05cc6ef81712382401c38884db020e066c6d4803d0772392491d8e4b126602646a1850d0c660aac205896e847303a40cd8da90022003472384ff1ac600f471f82391c3a1fd48018f9f27b108e6074819b1b5200440068e4709fe358c71f8063079e196c3a387530c5604567d38e3c81d300347238e3f01d21aac72983cf022908760838224822b004427f81151ac503a6008800d1c8e13fc6b180e91ca60f3c08ace4f02e205cc8d08dde81d300440068e4709fe192471f800d1c8e36a4045846d0022358c44d803d27b202dc3a78f2d076e1fdc12293bd0b52077c0da80e8816f358c2368e4f02e20f940b982391bbe394405b91c0812f252c399405581be4d6c050401d807a4f643a3875301be02848ec819b0b52077a006cda908260dc4236801d00aa025c72281111ac6019c20980df0116004408a819b1c2e1d443ad87c90fee11dc35182cd12820a1c14e82a11056003471e8e55037a06e472886711bf6384c725810f1146422208ace450222358c033841301be022c008934f022a1fc43f787f70fc61d4c70b821d06360b34143829d054220ac0068e3d1caa06f40dc8e510ce237ec709876b1c950c6e0e9811101be022c2368d43068a0c6c72a829b105600340de81b91ca237ec709859126090c6e38e83a50b7a05aa10ecd431c8a358c033808b1fc2481c0da81c51282384c3b38171033a0a6c6ef8e5509960e9208ac87708ee16a43518544812f391404a809701324fcc7098e3d08720c6c4964055803a358c6d48e3f022a1f3c00e8d631c7e36a402a811588261d543f9885523e64b1413d8e1d0b1a395202ace3f1ac6019c209804906e2022c7b487490cf2196c84787f504b201546ef805f022a0874724831d2382140c27d91da863b0f0c0b8421d9bbe0d5422383a300521a341be87010976136c2e3813d238244240d18dfb1076384c0db87ab086d04566ef806701f6041c0848dfb02e2384c0db87ab078639241aa844707461a341be87010ba217a421b405582e605b47278dfb00aa0f0c724405586aa1a341be84db0bc24a4495e401d9b52104c024810b003a007c02a80531c3a377c08a8e530bca0c7471f8f8723e608743aa801708450c76209804902220c741b18e490f9e0f141c084bf1c9d0d8e20980df0eaa1fcc70b8475033606742d481e11c250c762098049073a0d5421d837d0c161f2c38e87d51ca21a3427484db05ff4af46fd411587b60f1c727925d1c91044622584491caa1c74728410b80223b0a07bc4130811020e7fc8da88023004404140e98d2a1b32072c11109f64af206cc41311a6385a051c3c51c91004600880a30dde1bac05f8d4301de358c0858e4701b201946fd817102da16e46ef84cd0a7d03660858e470176030c06084c11c7e02fc24a8da901de358c07b8e4d01ca19ec3a38753007a028c37586f101b2030405d8d4322fe47cc050827b01d238740cd8e3d1c2607e4031901704de06742ac83890eee377a085c0bb018603042608e3f017e12546d480ef1ac6028c37586f101ee393406c8d430826045470982ff20a645fc0ce82851bbe3874085805f0c66405c1a985e124250bfe08a8e13017e030406184951b5203bc6b180bb098238fc00880a30dde1bac6a180651bf605c40b681b70b72377c722828d05fe0a1413d8e1d1c7a147c76f42ff81ee3934209808b00ce1eac72a80a30dd602fc3778d4300ca37ec01e885505fe1d7c3aa8e491c961d244bc86250cb5045605f80c1018612546d480f71c9a104c05d84c11c7e03bc6b18011014603a442a917f0ea203ac3e485b913260db42a0811481d7393c1b1817081d3028c37786eb0de203046a1827b01d1004607b8e4d09b6004472380eb01de358c91487450faa1dcc3e4868d1c92141c6fd862d1c8a384c91c8ddf054a15042aa8115a4ce392a075c0ef0022391c07b8e4d1ac602dc72480eb09ee393c92e865481d7136c0088e4701ee39346b180b71c921a343eb875301461bac37880c3017e030428984951b52104c2c040b789ea141c0b8401189b603dc7268011016e02d42238e4907720edc2838e4f1bf60eec72980a30dde1bac37880f71c9a036406180bf018202ec6a18d63092a13046d48e3f17fa00f4355880b12be040c13d8e1301d30c7471e401189b6028c37786eb0de203dc72680c3018202ec6a18e4501d236a407784c11ac638fc14680111c9e03ac0dc81bd1c2637ec2838e4906c619ec3a287d50c8e1eec1a98e4b0bfe045420582aa86c705cc8448ddf05c641f2075cd63007a38fc04580a301b222ec34887f503f2449a008ce450176030c06084c11c7e0a340748da901de358c01e80670116136c05180d909ea13dc7248dfb037a00443b388bb02da1f7c3fa8ddf0f7607e408588931c95028e32a80ef1ac6028c727808301ee393405f83631c8e03ac0b8817324ba377c724850700dd03ae07580bb0186020c06084c11c7e03bc2848d6286c703ac05d80c3010603042608e3f01de358c1b185098ade45fa280c4451c950d8e07580bb0186020c06084c101de)) (q (ReplayFast.packedGroup 6 0x15345c88bab052601f6075855b0a2a384c1178e4a808f00dc6b1804b02e2393c0b98ddf2382401c3888107038a00346d480db000e393400881df0336068c7228b911c261e3c275891b1c7a40e4023913b1c39012e0068da9006e358c06d80670116001c72680110b82012c0ef8f2d036a07147288e451bf60ef41e48e49048a391c274835507423da43ec829b051a0a4c72a8e3f0d7e0862025c00d1b5200dc6b1803d000e39341ea83bd0792012c351807d0d7e38fc5fe8e45051a257c049c27b050a38f42a48e1c80fb001c72684851c8e3924729819b001a36a401b8d63007a036c72a93810fae1f7c3a9874f014219e42088a991c96157449493208097001c72683c91c8e0ef4724835507aa394c972819b0b8200346d480371ac6036c045801100fa196c71f82cf009608640e78e451c260a4c05c81a31caa377c144816d038237ec0818e5080fb00346d480371ac600f406d80071c9a00443a287470faa1d4c88e80a11caa102c22f849680974b94724800d1b5200dc6b180db0116001c72682cf039e391405c81b91caa182c14d8866806f001c72683d7000e393401b85bb1ca2393c1e68e4707b20f047298e490cd61f5c3d98f911fee377c0258e1c806f00dc7c88dde80e704fc09d810d09a100de72780071c9a0f347238011023605bc6fd81c51d8e2d1c46e80370aea01cc7258099112a116447f834506a101ce727800d1b5210443ae8528806f046c727816f1bf63b1c5a3800d20da06cc0be9088801b001c7268037086200340d782ac806f00340d58ddf2186358c0b68dfb02e6393c0038e4d02060714049803701721ca201bc0071c9a00340d58ddf2186358c0b98e4f077a39241e48e4706aa0f54729816d1bf6040c12281a51c2603940e2803f011a03fc0498e3f17fa038445b88bb212a0a1c413860a801b001c72680111ff2358c00681df0b82393c0b88173006e377a006cff91ac607140398dfa800f01f400880b7000e00340ee4007800e3fe40e28dfb00fa358c0b8816d1bbe031629e813e801b02dc2d4807d001a3924223800703a61e446b180e31e4e0bec7d58ddf0816007c02e816d08ea391c6fd87f306aa05947b484db074102de0038ff9002201f40ef81c51bf6001c6b1807382da01ca03ec00d1c92111c0368007033606ac0d281af1bbe384c07f807d1ac6038c0b681731bf6393c0e280b701ca031472383550206394472281450742136c0b48b9109ae14fa0a2c08d0fae3da43c187d9251e06041438e550a8612542328e4a82170ffc0b4410389ee0ffc1cf40e583723912062cd430e42004421a40b7800e06bc0088d430e4202dc21a8e46816f001c0d28e130356377c03e8d6302e6393c2dc8e510b5202dc7258543095502de00381af1a861c8403e8d6301c606ac6ef81a51c2603fc0cd800d1c92111c03692b91c7a3d0c722407d9ff2001a006c0071ff2001c00680739e4e377a01bc0591f5d00761499234801b358c0068e4701c605b40b98dfb1c9e13ec95e8a01006a384c1e18e53003a41644bc89771ca2392c72a8543081a499c5cb82a8803b358c0b68dfb038a05cc72784fb02d24af400883af02b900360038d43001a377c0b98642801b10cc1514007801a391c00e807d1ac605c41db800d1c8e007403e8d6302e20f3c6d480070386384c0e38e5100fa00746fd800d1c8e358c0b8816d1bbe13340818e45016e0314088806901be022c6a18e53006e04fc0cd81ad039e3d0c1d280731c7901f60068e4700af004427f4007803a37ec05b800d1c8e36a40038e4f02e2358c1e98e530776391472484e125ca044403480df011606f402b8e510e3a3954305928f1ed2220a02bce4901be022c2d580370752392c2078eba806f395430586a50391001e0068e47016e00746fd80691b52037c00883d11ac605b46ef80611c8a00dc0ee84e700fa066c2dc8e131ca2040c22480071e86392c71e8361053a148c1394037801a391c00e8dfb07a2358c0b68ddf099a018401b81d9028900de05b801d1bf600440068e4707a2358c0b68ddf1c8a06f40348da901be077c0cd81a31c26040c01b8e5108923d0c71e829d0aa500de06f808b00220edc72484471e8638f414e801b03e23954725829b1e9e44f200ec03700ae00746b14057838a059400f810a803b015c72480372382377c6d48a011c26067405b81c502ca00b4088804502d20034723801102e6393c1e78e5300e2007472582390c161904187401d881e0af400e865300a9015e01b91c11bbe003472383b701c900de0e2800d1c8e00dc79d8ddf00ae13ec072ce4f02e6198202bcda9038a00dc05b8163005a044406f8e4900da071479d8ddf2112384c0ce816301f600d400f80331c8a3d0c71e829d0a4609ba01bc20325ca36a40068e47016e00dc0c9819b1bbe011417384db038a1534172826b06be03941848e4f00ae05cc6b1426b9ca64b940088e492476392c369889300ae35646b190930c1608e615084651ff5080e6d4800d1c8e02dc01b81930336377c02284db01be022c1e98d6300ce05cc72784fb09e613dc7248e51048a48ec725809906c2080c722830903820a4c031882b0bce44e2101c7111a860a74101929f04dd064e6ef82e705e2071400881dd06960bac722854d03260b94709819d16f238f414e91e481d3358c01e806109b60d841af8e4b1c92) (q (ReplayFast.packedGroup 6 0x15c72380b9019a393c0238029028e136c0ac4047800e112c223846f022239547248e3f07720eec7298d630d761d1c3a98601008d051e0008e51038e015c72380611c9a001c008835f0776119c6b192e501c6035c14391691c26042483e826d0071034e3ea8773074200540ab40b9800e47ea000c029000237ec0838057017100067268449019a393c2d580571c8e034c6b1816f0001034e0668e4f09be051c72685ab0af2015c72380070776143c504400189be001c00080d30c7239220b7c4df037e001c3b988170fc2161c70985410549034e07184490b561d143f78807010e11e432e85328003038c0df800108364a1a02bc01101a605cc72880cd1c9e393402b8dfb09be11242d5800703761f840b7877d1c9220842c385410a8633ec725405780220714425805682e73e4400881c71c9a015e6b1805703bd05be3d2868c828b00442058413053236a2075c4db0a7d029e0538da8819b39340148007002203ac723806107a20edc6b18e49028a3cb409e8ec11ca203ec6fd84e9019a491a0a2ce4d1ac6038c7248007033606ac0d18da91c2600f433d87450e8e1e043a980a1227a102c7258225043a03ec6fd81b7083606047048e5081d703ac09ccf911ac503ae014813f00af001c0cd81ab00ad034e70981a3259101be014813e80af414c6d4404ba5a6384a01bc00701023b5c31682a51c2500a60148e4f0096393425d803700ae034c72390ff02723924089806f01d636a209cc007078e358c914874f0fee04dc2438e4b12f21454312840b1caa112c43b40eb8052034c87f8e4700ae00dc727804b1c9a12ec00380eb1c920f1c6b192290e961f3429781378b5639442338ec881d7034c72380291c9e012c72684bb000e0e7434683df0fb61f3429785ab1ca2071c0d591f881a7015c01b80291c9e012c72684bb07160e0c1e983b91ac639240a980cf8226001c33d874b0f9a1d143b9807d0a5e392c2d58e51238217fc0818dfa80af00dc0148e4f0096393425d80071a86136c81c80571c92034c09c813725360f4c1c18d6301023b5c3e6852f0b56394415181c7034636a4709807d0c5a392c6fd8099080e033c2af40d3809600a401b80571c9240e426d8e4f1c9a12ec0038011053236a40378e4707a6358c04087cd0a5e16ac72881c703bd01d63168dfa80df1a34024841304f1015e81c8e4d0976001c00883c70772358c72390ff2536010c914851505321d1c72588cf0f66051201bce5325ca00a4727804b1c9a001c008807501d60e3c02b816f077600dc1d7806f0b5639440e381e50e0e227a037ca17143a195c1008904806f394c72780070b161ff401b80d31ca201bc26f8dfa82df394c0148e4f000e392408980891425044e26e84e11ca2044c6fd416d881e05b202bc029009601d4075838f1ca63934003805707ca26a40b793171c96103c0a940578052012c03a805701d505be4f889f50c9a27ca075ce4f1c9a001c72383e721fe0f7428a8e4b081a27bc2d58e51038e119c2d3929b23f101d672992e50052393c02580070ae21ef481c838b072a0e4417b8e4707ce26ac0758e1d1dc607dc71f8e3d04f601d46d440eb8bca08141fe40298096393425d8011099a131c723853901d6102c01481639f8a358a014c0071a86038c02192290e8e1d3c3d987f700520dec1c08e4906a60d5c1e18e4b1ca602644bc82a90bca395470e90770c6a18ca075c4cd1c8e012c72684bb000e058c724835502de05c46b1804301d648a20b8c0111f8905be2668e470826054a0b1c4cd1c8e0f0c7298163081a05b698b8e4a82c7001c04489f482bb48a4206835701d7482c3a3404b81d60574725816d02c643fc7278e470096001c0b781711b5210444f7852113e905c6025805921f505be9f18a0682db391c1ab84bb000e136c9e481b11b520124208837b0f961f4c3ea874f0f7619ec72483c11ac5058e0758e4702ba392c1ab804b0976001c1eb83d51ac6394c15f8e1d1c96001c6a1808913ea288c20883ef1b5203b450a415d80964c840ae8e4f07ae358c00384bb01d6391c025801108b20f5472983bd1c920d5415f8e1d00be125c2ae902682bb012c075851921fe303a075c41901d5054e1518da881d7012c00883b51c92392c1ac83cb1ca6133472784cf0976001c04480eb092e117422f8e511caa137488e811ba56a14c2075cd4301d61adc39040eb9ca619043058089061d012e02580eb09e243fc37484a7023505161ab837a82373b2c39341038c5a384a075c42b20e102de270807da4d619ea025c40b0976001c1eb84cd1ac6391c02183bd1c9200a43e9874f0cf6011e7938da8806f2834006c1751425001e0038e4d016e16ec72884830b52011c71f80371ac6012c0b88e4f02e6377c8e084db200e041c0e2800d1b52036c0338e450a9a2e445d5828d00f902de00880071c9a00346d480371ac6012c0b881c51c9e05cc6ef80471c7e02dc8e090070e22041c0ef81e50336068c1a58e131c8a2e44349878f1c7a246c42c90391caa44ec70e87f502a502e65be8e46816f123c1a881e4808f00dc6b1804b1c9e05cc6ef8171038a001c72680111a86011c24786c5222a077a023c0371ac6012c0b881c5000e39340088047090611fc27580071c9a16ec72885a9006e358c02581711c9e05cc6ef91c109b6401c08381c5001a36a406d80671c8a) (ReplayFast.packedGroup 6 0x29a030c0611c2601ac72780010b52001c00884df0fc21df476b880d0e9614bc25d81630052001c33d806fa6ee36a2030c00d00d600a415290ff027d0126006806b1c9e00a400085a9000e012425d856b09a204340308dfb09c237dc40387d50ee6106c3dd862d1ca2185c72540618002012400680598a6e4702024c04900220004035800d073a120c7e283de8093004401482991b520124726839d000201846fd80590b760912030c0491c9a01ac727800d1c8e00a4000800724e6358c33d87450faa19ac0044059805201ac727800d1c8e00042d4800709c240dc3ed8ed70f9a18b42998e13098a042493d404980d6393c0068e47005200042d48011088e051406f805708ea358c3f9884b1ed2223c6fd400d80d6003472683cd1ac600a431f8da900de39240308e4f000e19ec3a2874b0ee61f3402484bb0286041c0848dfb1c261384316404980d6393c00085a9000e37dc2978dfb09b64702006c06f1c9200a40038011001a1fcc3a4807b1c9601246d4867b02c501262128298801b01bc724800d010e01ac727844708da018401480010b52001c0b88d6301c6012423a8da9081619ec1cd874b07ca1f342fd84c500b214ca043c0290eed01ee0358e4f1ed201643dd400d9c9201ac2238029000216a4008808706c201ec725909f1b52037c207807508ea358c3f9800d1ed2039a043c4bb1c9200a40038011010e00346b180930fe61d2433d8da907160a62049c0e300d6393c22380010b52012423a8da90816033a006c4bb1c9201ac7278447000216a400381130a5e0f4c1c788071ca61f5400683a6810f132425d8e4900d6393c22380010b52001c26d852f100e20243ea87f30f76392c94e858f08c6255c8e9840b1b52037c23a406f8cc201bc1da8e4c80df01bc6d48075081605b203ac0070cf61d3c3fb87470ea6036c00085a908ea112c2228e551c96026430081111c7d01be01480070c7e39341dd8d6301c601243f987491d9a021c70e8f7107722ff2024c0290c7e39340088299000216a4071804880d7000401480c480af00a400085a9000e05149148fc710ed00a6014805680970f346b1404988161094280847480533e446b1803d0052391c0cd8001000e068c70980491bf6470426d8fcf0096393407480370816103c2038e4a8097036c03385a9000e16ec75a8e511c9601f411785431c920a1c44c845b07d5012600381b7009216ec2e08e511c9e1f843ba87831cae15042a18eb51c9501266b180db00ce022c2d48e4d0092394c035804b088e0ee4724406b9ac6001c3a2867a809706dc00387730f0220ac7a4913306823912024c1b7007a036c00380370cf6102c20787450e9e392c3c087f71cae15048e88797088639543528478805300a406d81388053066c00085a90052393c02483d7078a3934724844701b101260cd80071ac6414c2e08e4c808f1d2433d4029833600440148dfb0346011c28c80490002001c01b90530d6a102c7268e4b08b216ec80391c10e2238847e785150a19011e4258d62805300a426f8e510346384c00081d90092066c003804701421d443c0927d2265011e20985bb1c9900a600080490336001c02387db0eae00a40508e490816104472585150a82068c70981b700d5011e0038ed70c5a068c7094029911e19ac72680098b763942000cd43000200241748028806f19ec06d904e805301bc0cd8001001211640038011092e012c6d4802907b21b1c6b18e3f0126218a014c001001211640088497009636a403780371c8e00a40038d43034606b40238f9108b2004424b8e4f1a86411470980071ac60f8c5fe867b0a2a21743a284db220a141c3b98074808f41141eb855d17fa011a025c04b0001016626d8112808f0dbc4cc4009806e391c00080290022392c00481071096358c0238e4f07aa394c066813d00b2017c0758da8819b00dc72380110012212c6b180431c96001c0cd81ab1b5219ec06d8411209d011e00080471b52012e02c8ff503620ab2023c0471ca600440148009109600dc6b18e471c960d5c00386b501b610440cd92130bca387402f8ec0808f0044004884b1ac600dc7238e4b06ae000400383bf1c9211340238da90cf6104403e874509b613743e48e5107ea11740e6924e808f06ac02c80291d8200267258001000e00446fd804707aa0efc1ec8e4f1c92358c27080cd00fa1eec6d487db05323b5c205862d0f32384c2a081c30011011e6fd8e4b006e391c72980471c9e012c02c805300be36a46b180eb9c3a35642f29020808f00dc7238001000e0f5c1de8d631c921134075807d0f761e7c6d487db17fa356476b80471ee103ae01480ea8097012c26d802902b1012e6fd8e4b0002001c02583c11c921eec3ed8ed70c5a384c0d1800700020f0472487bb0fb63b5c3168e1300524b4a025cdfb1c9600dc7238029000e358c02180cd02061d143b9862d0095040e6b18007010a19ec5fe8d591ee236a2066c0371c8e001c0cd86b500af06ac6d440378002001c1e483cd076a393c6b18e49006e37ec27084191c9601f43dd8da90fb618fc76b80478352040a01bc0292675000601480571c8e018499a92e51bf639340668e4f0002394402b8e47000e011c72484e1028e0f4c6b180370102150476b862d1c261554725879900fa102c0a941479bf6033402389d0817311ac06b40479c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x377c6b1803f00ce001c0318e4d0b5611247dd8d270e8a1d2c3a787d50f9a1fdc23a840b00ca015c02a4065902e1f5422485ab1c96001c23084651c92395426e86a51106184c32385330d161c542c2835b0fce3bfa02bce4f00c639342d58d630892001c0008ddf007e3eec3a787f708ea102c8e885411ac6393c72680011bbe001c01f8fbb0e8a1dcc3398dfb038a1d3c3fb88170b56112402b8e4909ba161202bc0570c71018e0008ddf1ac600fc00380631f761d143ea84191c9e015602a8e4680c7350c17440558cd64c5c7244015a4d63eea005c007002a0194031806b1ac6002c71f805517fa02848974055801638fc0358d63002a019403180070bf6218c13d8618801701ac6b1801500ca018c0008ddf00aa03fc709809501fa37ec00580fb1c9a037c0228007002200dc33d840b081e1d2472583610da617fc0fb8e511c7a112411c8e551c8a0704047406b802a01940318ec480cb00549df806b012e358c003886280ab005403580011bbe0114003806500aa358c01b867b10c6102c3a38f33026612ec03f8097044e17ec1f2407f8002377c022800700fe01546b18f39006d028613d8114812f026c00880c50432179a02ac0150776393400a80651c9e01fc0008ddf008a001c72480550816025c0998771101a25bc72884dd0b5614ba04bce4d00d6019403f801506c2015420583d3012e394c05086a50d3902867268e49088e037c0008ddf008a001c23c87f320521fc204bc4bb1c9e16a4238809680ab39347248447002a0194727807f01be00046ef8045000e004405080550eaa1d6c7b4876d0fee04cc23a85ab0a3639441d381f107a6394c355860b054238fa03fc0651c9a037c0008ddf008a001c725840f01421d543b68133002a001c0008ddf008a39347278e4b081e00dc6b180df01421d6c3fb844508ea146c91d81ea80cb01fc6b18e4d01be00046ef80450136001c269806510c501fe1e880159c9a391c70b87550eda3da400390531ac600046ef804500fe393c00a84bd01ce04c40518e170eaa1f3c7b487510826022c03680d906aa1a3418c837d0e5a1c04107864b05b23dca073c0011bbe03f407f8dfb1c26478450085511c91005670b87550eda037c02280f7002a04ca03fce170eaa1db406f84bf203e005407b406b9c9a037c0008ddf008a001c0358e4f01ce391c25f8e1701ee1d5400a807e81cf1a8c72680011bbe01140738e4b081e111402a40e781ce01ac72786a31c9a00046ef8045000e03a472885ab0892349c33040e981ce0d7c33080cf8002377c02280070cf600dc20585150bfe033a073c06b0d4639340008ddf008a392422380550816103c72583610312393472484471c9e1a8c00380111ca216ac69384ff1ac5036622380e680d701ac05186a31c9a00046ef8045088e036472380e78826015206cc3d100d71a8c72680df0002377c02280071ac6414c723867b006e1d143a7840b081e1fdc7258081076e392422384790b5201ac728836d1c0a033e709854100f501ae003841b1bf64af4087806a819b00046ef800709b613ec9678dfa818b358c70e80071c7e1fd436c40a7884a00448b9408189b60264003801101160edc1e883c9079e39246b1842f1c9a394c071867b088e1d143ea83a70c1602042328dfb09ee39447fd82870c41020600380811dae00046ef8093a4723912043c08b0002377c003801101fa06fc7aa8287114101ee0008ddf033a03fc3a2878100eb03940c0406f8002377c709819d1ac6036c07f80070022391c829824f1c9a393c22c83bd0b82125c72483d506aa19ec72987450faa1e0488e80e51caa060435b86bf0a8232c2035c4131c8e037c0008ddf1c26067407f8045000e004427f8d6310c63eec032c7471e66416a030c5411d6901660008ddf01fe114c00384dd0f8a150475a8e47009319ac5c0901e801300241dd80091c9a358c07180011bbe00fc2d4800700220ee41db8fbb1ca61d143a792e50ee61fdc02480570886112c80e80d71caa1a5c04482a11ca638fc5fe86ab164d015e972801108f24ef43528e3f02b63952024ce4f0002377c0e38e510ce607146fd40098012391c2d48e4d0b7239442248049078a358a024c007245200a43a78e4b0fee3ce443b4043853e01c45fe899c805348a47e38486801300046ef80091bf603f47238e4d1c9e001c0148d632452038c3a386db1e660ce409a40299c8e393c0008ddf097e001c1e38e53001b02245024009838a3c840e28e471c9a16a40038d431ac648a43a783e70fee121c72589790c52187c0324001800200a40068e47001237ec08380431c9a051402c92731ac601d40374043809239240068e470052015c1e083bf1ac6010c08140578e8e1ecc0248e49001a391c014800100220f04241848f077e358c14c8e53008636a402b835306ce0eac725841119ea0df202bc0491c920efc72992e50002120c1e080091bf6041c0068e470052350c02b86f10dd61bbc3198e1d1ab2180c26285e51635015e0248e49001237ec8e090070a160c0a004c0491c920034723806b1c9e00a4000800700c2042470981711ac6010c02b8e4d077e040c3a287730fc2002202bc1711ac601840848e13009239240068e47000e350c02b922908961d1472a877320ee136c3164061801a391c01480010022018472885bb1c9a05147c88d6300ea) (ReplayFast.packedGroup 6 0x392c22680072452038c3a2874f211a1f243fb861d24ce256c022c6870a82462c72a40438b72071c72480091c96004422e8ecb092e0f542a08e530d1e4b943f287591ed2182c6e040358002377c6fd80fd0012392c724844d000e00446a1840b006a39340218e47082236a40228d630046394422e85bb092e012c26d84e11d92393c07683d51c3a21f47298d590bca022458d404b809a40dc024c7db0fbe3b5c3a7830d1a1d01160008ddf01fa0024725844d000e0144845863707ae066c7098e4f036e138480f80d30ed1010e6fd80351c9a39240218da9009600247258007079202dc7274043806a39346a1863f00ba00de7fa8364806b102c0048e4b0022103c2068da922e6391a00dc0ff1c25003697280110d561a9471f87051ca900260008ddf001a391c0268009000e00446a180351b5200dc22c841f0b820ef424b8e4907ae0f540368d631ca6006c14380451caa4b5c305938108aa237c84680b10085011620f84590d6e0d943a140439ac6001c7b487df0fb21d3c07080851c7e25ac54c401b801200dc22c83bd1c92003472380990002377c003801103e220947fd8e51048a384c6fd84e901fe006c9234037801a391c0048099000e00447268045006e358c03380e324521d143c0804900aa3924230836712f20f0c72980431bf6015c06b81f1114206d47288e1322ee391422487e70682123202bc011000e02640048e4d008a00dc02a8e4908c225e41e18e53008637ec0068e471ac648a43a687b10e92038c033828700ae38fc5fe86ab05860ccc3d7405781a2004408884eb1c8a213c71e4043838a05a40218ffa80ab001c0068e47006e358c914874f0fee1d143ea874901c6019c02280351b520c6402a8dfb257a28040e2801f1c2602340728447013200443ec828701ae119472a868b051e105c71f840b05a101562238009008a0124003800d1c8e00dc6b192290e8a1dcc3a480e300ce00449238e510b720db40f88e13050e02340db87d8809300046ef80fb01fa0bfa022c00d1c8e001c0228745245200dc6b1404589b6003472380090faa1dcc3468e4909ea03347284037810600d60068e47001200046ef803509b600dc0228e4907ae393400580df08261a34223819b033a3da470987f31fba0782022c037078a002201bc035013600347238009000e358c06d803709ea39440668ed700f100de6b184db001a391c00480011bbe001c72484d30e8a1f543b99037016a09146878468806b0004004800d1bbe00d4709819d00160f5c6b18e47009a001c01b840b00dd00d60068e47001200046ef8007140237ec07e81551ca200d40228e49048a008a022c3bd001100d60048a011bf6055472881bf0002377c07e806901160034723804d000e0044726800b01be066c01a84491c92118445083c507860a1c7a58102806b111c011d24709d2006e3be87df206d003600480011bbe001c0538da901020edc724800d1c9a002c06f819d1c260f446b184d30e8a28046fd841b02aa3942006c3c90013011402480090776391a004c0090336011400d8e13004639440008ddf01fe00346d48e4f000e407c01a8768801301240068da9008a01440118e511c9e00046ef8007002202a420f84251eb2393472385ab097e015429784db09be00247638dfa80ab00046ef8807006b1dcc3398034809300346d4804500a2008c7288e4f0002377c0088e4909ba0124054840b083e10947268e470d1a49842bf4049804639447278e490002377c00d8e1301fe00346d48007033601240538e46808b008c728801b1c2600346d48e4f07d200446a18d6300aa01140708e4d1c7e116420f934d12d6392402b819b035e0164822926480af13740008ddf000e18fc2628e47097e046c33540358f5a37ea011c023001a36a421484270559008e01a8023031100d64b78e4708c600046ef801b1c2603fc0068da91c9e001c00880a90336407c3b48781080a150403a401b80ae394400d819b249a00d415b401b80363934727800d1b52015c72884630aaa474c72380011bbe001c0308dfb01fa407c3b487d5111e457c724406180ae39440e58555021e066482582e31999015e0068da9034a015c0068da907d2006c72680451c9e16ac2bc80011bbe422c21284271c8e3d6425f85c31529015e00d8e4d001a36a40cd83e90f2201166b180e300a9006e008800d1b52107c22c8743001a06946d4400d9c9e00046ef8007001a358c06d867b0036384c0ce824f00f6002c0308e46803700346b180071c9e006c724867b0e961f343a387b30e8a1f541f480571ca200046ef855500ca3ad47658e4709b612fc1aa9037250a14c41bf84550c9a105200dc3e9001a015c7288d630036457c709401b86ce00046ef819d019d003600683c1001a118472780011bbe3934005819b033a384c0318dfb0036457c728401b81be112426f8086801b392472780011bbe001c03283cd07b2391c72984bf003637ec0068e5109ba19ac3eb87db1e661f3492085311c2601c4844400d8b763b1c46e800c803739241aa80011bbe12fc03680450116001c00880fd09c201ac72881c700fe40dc94280b50c16343c360801b0eea1df471e87b3101a07b41bf8f850a6101fe3eb8f330342407a035c6731db219aa032c0011bbe0684005406383861dac763810f235e170a02bcd6301b601567278e4b0002)) (q (ReplayFast.packedGroup 6 0x5200dc1d900321362003c1d5000e15d406a8187219a19fc0ec80d72282006c758866f162a00742cd8023239e095c7ef831102d2482469e8e3480470a9c7d88d551d860d3c29f81590499007639487b71f62095a00dc32509b1005e00d8ac4800f3ac41104003803a08dc00880090dea0bc4173800125ca005c00380711e460c3c307803500522b7c0118dad1a9636d47f3802d1e8e00e43a2803b00be021432f800302522bf201ac01d00221c440fb929f04e9008e00e8009046e001c0388ac500020c3c307860d05e217840118d751ad635ec1d68fe704f61e6c6b6883f20563ec2011c007003a000411b8071061e183c30692e505e2178433280230d46399473083ad1f6239740be885a805b1c440fc871703f5001e00b801d00020bc40048d790052001c6de80231cc5005e004801d00224b9417387110dea016c4438f23043e16c40fd8307189a140c1f28c7507c5001e01480091af2007411b801125ca000417885e103ee3ea40af8dbd1d0200f433c812f20421d143a38e711d1a3d1c3d9828b047608d400b837d0816157498b9283000d00a60148161003a4b94173802d06ba1532016c01d046e002406e8bfc805300741804023a02a19e200ed2e50dea00742eb801103ea0cf40048bfb260e24dc1d885110202199c1f0845f12350076008928d22f245d41a8911309f1004600e80111f5a176c33e8e97001219144938d591aaa477c9728345062900761a18005158a0d0c002801b866e2b7a008c343000a0044562833b146e415456f80190615004697286f500221c3449b891104aa175c11b82a7070a006c2578011046e1e2412a86f50bae0d0c00292e50e1a24dc1538911070a006c37884b1047e1c7c3c2800920aa007407a80bf0966209c4d482250622008c09180190f7d008e6e78de504b2353a00ec70d0b45006e44691ca80231144004801b1aaa00444b182a70e223faa00dc343000a00249e98fb104d23bc49499113062d0046008801b1afe096471d401b84be096c6af4015854e3faa008ce771ae609747164009a5ca002400883d1079a005427f80c101860c441cc86a1239d004600483151fee0d0c00286030bb61bbc0778ec30022007c13a92b70c4e2ecc23d907f23f100267fb8009277e180c48886e70bb6302c39240099ff200547fb8343000a08dc18780091d8613fc30186070e3e4cac029801b1f0e26745928b2715fa2b1456f8687025217b477a837480371b9c16593d3113d002618780c1018603cc07886a11f0e002457a83bb262e233a00acff710fa0e4c7624011863e0c5a006c1d90ce9002e016803310fd002600a800791f211f2000c00d08160044723800b076a39340048e4b081e36a4057835f00ba001c00a8d630002377c01f80e31f761d1c799819b0c6e384c07f8133097624941cd400d800e00546b180011bbe00fc00580111c8e0ed472680e31f761d3c3fb80091c9611141dc8e53003a393c23a84770b5639440e3800c8023007472780011bbe00546b1803f0016002472580071a860d5c25f815d1c9a0efc72982bf1c3a00443a3867b020636a402d8036802300046ef801d1c9e12fc00380151ac600247258357001600fc0ae8e4d077e394c15f8e1d00221ecc799837b081610446d4932f0336069400d901e803b00046ef80151ac600fc00580091c96024400383bd07860edc7268e531c8e038c9148029081a0d5c90987450e9e17943e487f71c3a499c4ad82510a82196471f812f1dba3944722857d0039005600583bb0046393c00a8e4d0016002472580011bbe001c723804d06ae103425f837b23ae1f442a087cd078e394c04485350a6216a426d813680470f1400540158782002e0048e4b0002377c0038e49089a008c01a80150336002c02183cd1c8e0f5c72788dd097e40dc1ec87d71ca63ccc502901f00e23df2021cd630002377c01f800b002a066c01a80091c9639241ac806d0122001c6a1807d0f7602cc6d487df1e6606943a78e13010a03fc398813104160d9470e805b1fe9002e00a819b001636a47268023008a038c02140458012392c01a8e490f761f7c3a780150336002c6d480230002377c0038c8900871eb46b14015806a008c72480091c9600046ef8007008a39340218ec71ac600fc07180148087011472680351c92002472585a900861e446d480df081e496a021c0451c9a00247258e49089a010c6b14045804601142e085bb0b7e394402381c50012392c0008ddf000e05a484490e520fe384c2a180aa808f01142dd87b6808b008c0e2801103bd010e0048e4b0002377c003803f01c600a47dd8e470e9e1fdc23a840b081e02bc6d4403589b6008c0e2810a804739240088dfb004600d427484e11ca2393c796819b1ff236a41eb800a806b37ec0048e4b1c921eec0008ddf000e1f6c76b8092804737ec72480091c9600046ef80071ac600fc01180490f75008e0118d63006a37ec72484db09d213847288e4f0b72071c0008ddf007e00247258e4906b2113400380431c9a038c7dd87450e9e1f543e487f71b821a3c1fb804508ed010e72480091c96001c76580430a8210b43478da9008e1f92011c0011bbe358c01f80351bf603f40048e4b1c920d6422680071c8e008c0258e5109b6138472785b900a2393476585410d1e1f947b487490f9e3704042837d0c9e160a028c1c70012) (q (ReplayFast.packedGroup 6 0x12640338f0703b2259a033ce6700ce17f488388790dd21bc4256805f0276076403b84f900eb09f4193407380e6046419b89b10a4a2e92039c49900e61a8c2f0814d014a1a0c7334073893217240a68519011215ac0398c8d0e2a3aa44358869105e0ca4176802c80e7081c28c890f0e16262c1938675119207f2030c0610dc201cc91e866e80e7018438586e101f248f458a807303b20052030c72700c215b4241836b0b2e16e4337858b1ff203bc27f88db0505018603086e52479018603085b90e4d01ce18882c91bd901862b6848306d600f42e188230b2e01cc38d843d00ea162c33788a903b6075c03040759ff203bc27f81e680e7120c2b685c30b2e0dac1b4923d0cde483c2c5406f8662012a036c337009501ae038871480d31e1c00e40678f260012005c01f001501962ef8914805b00b463140638e0e18c2030c67f02490176378880480b714741f6405983b2050202bc23d122101564ef8c9a80a7098c18f40518dea053c188404b93c200640094047a5260d4201ec795007a011603b942a807b02f4006403b8c2a318a01bc5c500320c5a014c03d16b1008e00c89d2803b006c00e840b0051006e01189c70036273a011c023139a19b401189cd139e001433e899f1aba00ec196831f1371008e4e789bd006e012c4df8119004641544e08517246e21ac3fd8811133e0cec19686b902fe270a011c037137a012c4e49055137e270428b8022806f00dc13f89bd138a02242d68718806f011c01b897c8053273c00d8045138d006e4cf8207005204642f089cf0112473c889868504c6006c420404d862a0a42025c047000a1bd42b590250a6d011e4e086fd0112012c4c8899f11de011c38a404b93821bf44de89c5280616b43894049871e15ac873853d00be01ca023c86b10221a144de90551382011c1c7853d233e15dc37489c30e4e15e48c68118808f41544e089bd137e145c0119299139101164de8681008a4c1c1c689c90df6011c0248397023101264de8045260e272437d80470e2621ac42287fb0bc2222444285670ae215d44e189bf12fe12747828f970256047c2e888610d46046417e91bb07e607cc5de4047808e14641c693070d02500c2b6848303ce3fe419a4047a072415413f40458ca2195c4e49307138d010e4da8337139d01060968be4807f19f4020866d0d9200fc87840418dea19f475b403f8b7a16d40b5403b83ee00ea00dc217003500f62768c9c807709c48ab92da806f15cc995402d8926063c044803b005a1bd42278947006e30ac01d8c45093a41542a58c391026147497d403b87e2124c01d8c4f0ac600f40168005031a3b9c15d8593060900f62b3802d0d0243c2016d401005a00f461c80371856147491b886b0ff600fc6278223221900b601b8c2b007a30e428e8c57246e21ac3fd931d005a306a01fc03d187200dc615851d246e21ac3fd89cd236e0764535403d80764154627403b8b52063a01bc18f006e42f42cc4037806e311429e8576806f00dc01d8a6b217a30e424f803d102621b44cd403d9836150408c89471d46152c0bd403b83b2309201bc3f10436063a016cb3f03a2120200ec9cd139e0074016859513921bec08c866d1322271c358899e803b00747e8402d803a095c016401d803a26dc78c899125260c444e480358466000200ec01d139d00b603b89ce803b222c78c89c90df601c408c85cf0e2a21ac422801d058e1edc8e7899f11221a14473867704ca26e2014c32d1371008e984865110d621c43fd88450e7e3ba44988118803b12444dd401585960884612801d002a0cdc01183151c4d008e15a82b315950056011942b002a3094783801d103e088416583151c6a389c15c82af11962cb45ba88cd0a5a1b5c0948719106638cc093811d10d617342e583d5233638c42388eee804750ac00e881f04420b2c0118029062a389c719849b0a560aba014c023044250ac6128f07003a207c16583151c4e38cc15c82af165a149436b87790881008e00e8c25002a50ac110853d0a321c64435881f0596509c29d83151c4e0ae422082af12c22cb200ecc2505b6007415c881e803b0b6c198881f1e0e00a4011801d0a7622b410988c128563c1c61280150052146438c88710e7e4bfc43a87c710e620a494482db059611cc29c8315042e0de473885890c3619bc1e1834d03821824736829b10dd00a601182db184a3c1ca1580150052007440f8213118600b49938b190df61bfc59d8d3d147e13e420e905504cd00b67838023005200740169055115900b6783881f0426008c165942b184a00a400e8471165e40e41bc8527062a39ba014c33105b5008ea1582cb1e0e008ca158015184a3c1c37e8b190842112c38a886b09b60b2c18a82171ce219bc1ed83cf078618246b68e6b1cda10bc02085e306aa0e8c3eb87df0e9e4f6410a8213041a2304398814b094238044308a01020a3852011c315042e1494737401d95a2084c599401b935a271c1088998802b067ca1540078aea3ac4003906b23fa1b8c867843f01aa061c00a81d503b2035c39391410b3619bc58a853f02b2351a00ac6e30aea10fc8678456800f19fc003801522f60b5a00ac01b1d6219fc003871b03b2006411086e90ec612dc25484af0de21bb42ba81d5039e469429f8159002a12e48f382530622217c39e8f870aae275200ac7251226) (ReplayFast.packedGroup 6 0x400886748003075400d80010322001c1108bb1002a16842cf801101ae01b427f82571316473c153866f1255006e5d880150b3600bc3d34015802200043db8031022d00469f9872f005e00440078310802300bc0d34001802a1bd401e8027000215a475891fd039e018c2fc8089003218ec89d80230a7e059401a80110056006a01ac0270dea00048fe8089002a15a403185f9007a3ac4011853f0ec1000633a872f00a2000444e40278dea00d40024015802a129400240158aca1bd401e80150e4217f43a08019228d005600a838f0e81008e308818a802b00547588f2320fa0bca00ad3a11d5d003e171800e80230cac44b800310d61ed4104832b0ff6015c03486dd271a1fa2007d3a9122d000e0138011217a003c008800320720642007c003001e0052008d05500e20a5438c400f801e01c402e400f80e21c6403586fb0046009c48c898b0b2a477c007852d002201ac37d8072801f012c4b885eb001d008e011802780e200e2011c049004601c438c806b0df63c6419888e08047000c03887190a3201ac37c84a7004e015429690390046131202ac06f0093000c03887190092300c296820113c5012603883730e31009e37b81fb106e3c0c26a40258e124f5c77c872f003220642d2801d832a4dac004400b803a235c97b8049001609240128027048d002e124800b17662322005c0551232262c005405580624de2027c061014a04fa024c04919424c42024c0770092444c171870b1e3245e4563404999b6311200ec049066e0072024c04927220072024c01d004e2ecc124402786560cdc5b04021803e00640a7401da6de311c013801d15a60084344919120aa21ac61787fb0a4a012453091b7014a3082024cad31d6230fc59a88e30231008659a8021187e3ac41244027988e2b4c32e8c13003a0124025852d0e3221c4439873f1052011c0134049988e2b4c02a801d0196082432e8903217a15ac29e8c2f067e1494620804f187e07640244055803a30846098c4715a619742958719019621c4439873f105201d45ec805500b6235203acc470cba1c64439882910e21cfc38591cf004e1a14115859d166901566238ad30cba3084295871910e620a4438873f029230fc178831100aa30bc02dc709004e415402540558dea136c0a8805b05c2381c0ff853f0bf22052023c70b002f1c2400b40358ace4012017c70b002f0c44000d2e50dc21ba41a880f5002e000401782c500ea159c20180550e52158434c88a0805f000400b803d0e0e0d4407a86e10dd600bc39082cd27a61a0414e831f062e032c79185fd0bf20ecc452402f8ad203d437582cd053a0c7c33a4001802e1c1c385804700020d4407a86e1005e00d403d87210ace02b411080cb061e174c119897b1b4901ee01780170e0e1c2c023835125ca1b8438f838700ea2c5446a920880eb0b141d2872900ab167c260403581ea1c1c38592e50dc21ba40c391fd11aa0e1c9048b150eb222bc1a2402f802e1c2c375802f2166130c0188bdd065631a2017c70b006a1c2c02a40178e0e1c2c023835125ca005c0ec81d311aa229c0178b150cde482401a8055806216da01ac50517c900be1a880170e0e1c2c97281d3114e076402380f50dd600bc187803514fe0b34197829d063e31ba01ac035080100be00b925306a21c1c38592e503a6229c0ec80f5008e032c10c8ff7001203d438382cd27a63c8c150840507661ca40338ecb0b72300200bc70b0e0e011c0008017005e00c41a885790e520a8407a92e50dce411c16686990eb22284901860500ce0224748824b0bba0a5c009402f861e153c02a857b00e9005e01780170e0e1c2c0238001005e01ec03e8233096900be383870b00f61394383870b008e01ec03e807f000208cc017407f8e161c1c03d84e500961c1c385807b09ca2af203ec707061e01f40258277188101f6383830f276209dc9da407b808e01ec5d18337186901ee000807b15720cdc568407b84662d2c19b8bd680eb323c01a8b0680db450416f80d6803f1c2c17180748013065c0ca801f001101961bb90f92861018e01e851902b2027c93f80032111017e60e8a6d013a2d0202ec71920aa019a01cc0670e3100ae7fb85d480430fe4018806d00e20cdc8e78685023217240088719106621ac4229338802314b400e400b839e17aa004c8f504860c8a001c0090192031c8e780030d4219b48c2801080071bd433482370016000c17c806280130194004887d12221c2c01586110d4e444c0bb8eb1000a0c5a004c0210dde176c2eb85f50be200243858349124e16cc5634009804217c42ec85d70dde01948e787b70d96507c27b800907c5008603280390042017c27e91cf0f6e15e437a805d0a3213bc86a82d305c601ec025831700e2487a03dc20900ae1ee443a831700e21c6202ec2090dea002c605805d21aa0b8c18b82e305a601c414a871910d621cc3da882900ae16bc025405786560bbc3f4812900d100e679186f517f61c2c2d8805700710196032838d00f60014a15407b80f616cc1a4407b87260e142d880650e161bd400886690bde1bcc8e7891900ba0a9c350406587260e142d887110dea17f42fd85f703d2015e37981f500b9002e38886f50762015c334930700160e141c9806500123b4c28889a901763c6424b4079838e02e2039c337135d019e039814d0a32)))) (q (q (ReplayFast.packedGroup 4 0x31646238119003200b400d81d9183a0fbc5a0805f0c7a0054032401b809e19fc40a40198e16003c0048c590e0e0c3c5f2864b1682098456f40178e160112004c009002200fc9e6802c8013002492980108013005c5e58011007a005c384848b0e0e0c3c38586f900122f946238c1d05ea2b7a004c5cf007a00245ac4017802200f4384848b0e0e0c3c01f870b0df21bac19b8be5188e00ec08c85cf24a630741f781210c7a00560bc832117f1004e9cf8001284d00463858037001f000403b400d8b8e173c69c400985aa21244308847107646ec2718488800b4fcc002803d03b2076c00487270e4a206403c4009800a007c00b4005804a00143db80170e4d001600280078e16003a002c00500b2005c3924005a406078a000c00700023ac40024001800200240064005801219d2000c0090cea000400380050012011c8c28f231a4a004c3db8579030600442b988b105760fea009c007000a4614023818480230224118921f00250026023889d000e1bd40108310800f002401880110502001a008c1d9000d002600381d90012000c43988290f6e15e4003801900260a542d740098e1600040c890391161001e33a8001000e45041608ef903960072003c0011df206440038009032a0ac4019827100c21a9a003cef903961edc01889668003) (ReplayFast.packedGroup 3 0x360008a81001e000402640098e161c1c0078009002e2c540098011007a005c00a870b001e1c1c1878009001a1c2424586f90dd60064007804323120cac3ff87f910864d540f78c9f18de014ca084019991e34a46918b951751005e00a870b001e1c1c1878009001a004401e870909161be4370801b0016005c69c8c9d1a4625cc16a9437259a204c2a5873a802f004400b870b001e00f437087070012006c00a87090916004c00c802903de31f41a381d900810066370870700361c2c007830f001a4d54116882d0ba62c948a78af4802b005c385800f0e0e0c3c004800d0e12004401e848b00261be437086eb17ca)) (q (ReplayFast.packedGroup 2 0xc4358811002241543db91e30af205e400580090026151c785849d1a0d004e008905523c61edc2bc803d000621ac40881790016002400692f680130024392868502f2000c438873f10d62044038803d00020ccc35782410a8e2baa005c00b0ede151a008c00109f10036007803f001a0004114806711d1) (q (ReplayFast.packedGroup 1 0xc5a001d42b0003000400184f907f214f485e8009000e42f434f831302ce0b8416e4003800600041fc40038006003a004d40b066e128a001c00d007a) (ReplayFast.packedGroup 0 0x2001400140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33344 : (runProg 6 (evenMask 217) (s33344,get4 s33344 0) p33344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h80 h84 h86 h90 h95 h100 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R (R Z4864 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R Z5344 u90 90),Z1919,Z1919⟩,⟨Z2608,(R Z7238 u28 28),Z2608,Z2608⟩⟩,⟨⟨(R Z163 u36 36),(R Z3974 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u30 Z1084 30),Z4966,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u100 Z2062 100),Z5466,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z2815 126),(R Z7746 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4283 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1388 u95 95),(R Z5159 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2228,Z5755,Z2228,Z2228⟩,(R u57 Z3032 57)⟩,⟨⟨Z621,(R Z4737 u76 76),Z621,Z621⟩,⟨(R Z1738 u36 36),(R Z5258 u86 86),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2408,Z6884,Z2408,Z2408⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4896 u76 76) u124 124),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1955,(R Z5374 u90 90),Z1955,Z1955⟩,⟨Z2643,Z7499,Z2643,Z2643⟩⟩,⟨⟨Z269,(R Z4058 u90 90),Z269,Z269⟩,⟨(R u71 Z1165 71),Z5021,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),Z5513,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z2874 u117 117)⟩,⟨⟨Z450,Z4342,Z450,Z450⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z5185 u84 84) u124 124),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2248,(R Z5800 u124 124),Z2248,Z2248⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u30 Z669 30),(R (R Z4770 u76 76) u86 86),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1787 u36 36),(R Z5279 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2443 127),Z6910,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z961,(R Z4926 u86 86),Z961,Z961⟩,⟨Z1976,(R Z5392 u90 90),Z1976,Z1976⟩,⟨Z2662,Z7584,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4191 u86 86) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1206,(R (R (R Z5069 u84 84) u86 86) u117 117),Z1206,Z1206⟩,⟨(R (R Z2157 u46 46) u58 58),Z5609,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z2916⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4450,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1564,(R (R (R Z5206 u86 86) u90 90) u124 124),Z1564,Z1564⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,Z3337⟩,⟨⟨(R u7 Z725 7),(R (R Z4790 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1851 100),(R Z5298 u86 86),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u80 Z2498 80),Z7017,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z992 u28 28),(R Z4944 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2016 71),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2690 u36 36),(R Z7645 u28 28),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4246 u86 86) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1256,(R Z5097 u84 84),Z1256,Z1256⟩,⟨Z2198,(R Z5639 u117 117),Z2198,Z2198⟩,(R u121 Z2949 121)⟩,⟨⟨Z538,Z4602,Z538,Z538⟩,⟨(R u65 Z1692 65),(R Z5227 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),Z6807,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3385⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4831 u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u100 Z1867 100),(R (R Z5323 u90 90) u117 117),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2560,Z7103,Z2560,Z2560⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3727,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z4869 u76 76),Z864,Z864⟩,⟨(R Z1923 u117 117),(R (R Z5348 u90 90) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2613,Z7265,Z2613,Z2613⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3987 u76 76) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z4976,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,Z5475,Z2070,Z2070⟩,⟨Z2828,(R Z7754 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),(R Z4294 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1392 u95 95),(R Z5167 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2234,(R Z5759 u124 124),Z2234,Z2234⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z631,(R (R Z4747 u76 76) u117 117),Z631,Z631⟩,⟨Z1746,(R (R Z5264 u86 86) u117 117),Z1746,Z1746⟩,⟨(R Z2425 u63 63),Z6889,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z4905 u84 84) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1960,(R (R Z5378 u90 90) u117 117),Z1960,Z1960⟩,⟨Z2647,Z7518,Z2647,Z2647⟩⟩,⟨⟨Z295,(R (R Z4122 u84 84) u86 86),Z295,Z295⟩,⟨Z1182,Z5044,Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z5544,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2888⟩,⟨⟨Z456,(R Z4362 u124 124),Z456,Z456⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5193 u86 86) u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2255,(R (R Z5812 u117 117) u124 124),Z2255,Z2255⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨Z683,(R (R Z4776 u76 76) u86 86),Z683,Z683⟩,⟨Z1791,(R (R Z5283 u86 86) u124 124),Z1791,Z1791⟩,⟨Z2454,(R Z6961 u28 28),Z2454,Z2454⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R Z4930 u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5397 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2666,(R Z7590 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z326 71),(R Z4200 u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z5074 u84 84) u90 90),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2171,Z5614,Z2171,Z2171⟩,(R Z2925 u128 128)⟩,⟨⟨Z496,Z4518,Z496,Z496⟩,⟨(R Z1579 u63 63),(R Z5212 u86 86),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6713,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3353⟩,⟨⟨(R u71 Z742 71),(R (R Z4794 u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1855 100),(R (R Z5305 u86 86) u124 124),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2512 57),(R Z7058 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z4948 u90 90) u117 117),Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z5425,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u100 Z2695 100),Z7683,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4260 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1279 121),(R Z5112 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z5708,Z2207,Z2207⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z544 u76 76),Z4630,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1700 65),(R (R Z5231 u86 86) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2384 126),Z6817,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3412⟩,⟨⟨Z811,(R (R Z4836 u76 76) u124 124),Z811,Z811⟩,⟨Z1871,(R Z5329 u90 90),Z1871,Z1871⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7131 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z875,(R Z4873 u76 76),Z875,Z875⟩,⟨Z1931,(R Z5364 u90 90),Z1931,Z1931⟩,⟨Z2629,Z7288,Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4006 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5012,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2074 100),Z5482,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2850 u63 63),(R Z7764 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4305 u90 90) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5175 u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2238,Z5771,Z2238,Z2238⟩,(R u121 Z3060 121)⟩,⟨⟨Z644,(R (R (R Z4752 u76 76) u84 84) u90 90),Z644,Z644⟩,⟨(R u100 Z1753 100),(R Z5269 u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2429,Z6893,Z2429,Z2429⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z922,(R Z4916 u84 84),Z922,Z922⟩,⟨Z1966,(R Z5383 u90 90),Z1966,Z1966⟩,⟨Z2652,(R Z7526 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z304 7),(R Z4150 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1194,(R (R (R Z5057 u84 84) u86 86) u90 90),Z1194,Z1194⟩,⟨(R u121 Z2123 121),Z5556,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z461,Z4386,Z461,Z461⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5198 u86 86) u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2266 u36 36),(R Z5845 u124 124),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3319⟩,⟨⟨Z696,(R (R (R Z4780 u76 76) u86 86) u117 117),Z696,Z696⟩,⟨(R u100 Z1799 100),(R (R Z5288 u86 86) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6990,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z974,(R Z4934 u86 86),Z974,Z974⟩,⟨(R u7 Z1993 7),(R (R Z5401 u90 90) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2671,(R Z7594 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z330 71),(R Z4211 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z5079 u84 84) u90 90),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2183,Z5619,Z2183,Z2183⟩,(R Z2930 u128 128)⟩,⟨⟨Z503,Z4554,Z503,Z503⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5216 u86 86),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2332,(R Z6754 u28 28),Z2332,Z2332⟩,Z3372⟩,⟨⟨(R u80 Z788 80),(R Z4800 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u100 Z1859 100),(R Z5314 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2521 57),(R Z7086 u95 95),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1072 u86 86) u117 117),Z4956,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2044,Z5433,Z2044,Z2044⟩,⟨Z2735,(R Z7695 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),(R Z4272 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R (R Z5125 u84 84) u124 124),Z1341,Z1341⟩,⟨Z2217,(R Z5736 u124 124),Z2217,Z2217⟩,(R u121 Z2963 121)⟩,⟨⟨Z555,Z4656,Z555,Z555⟩,⟨Z1712,(R Z5238 u86 86),Z1712,Z1712⟩,⟨(R u126 Z2391 126),Z6837,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3420⟩,⟨⟨(R u1 Z823 1),(R Z4853 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R Z5334 u90 90),Z1885,Z1885⟩,⟨Z2590,Z7147,Z2590,Z2590⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3752,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,(R Z4884 u76 76),Z883,Z883⟩,⟨Z1951,(R (R Z5369 u90 90) u117 117),Z1951,Z1951⟩,⟨Z2637,(R Z7360 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4020 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5016,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5489,Z2083,Z2083⟩,(R u127 Z2859 127)⟩,⟨⟨Z436,Z4318,Z436,Z436⟩,⟨Z1458,(R Z5180 u84 84),Z1458,Z1458⟩,⟨Z2242,Z5791,Z2242,Z2242⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z651,(R (R Z4762 u76 76) u84 84),Z651,Z651⟩,⟨Z1758,(R Z5274 u86 86),Z1758,Z1758⟩,⟨(R u127 Z2437 127),Z6897,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R (R Z4921 u86 86) u90 90),Z941,Z941⟩,⟨Z1972,(R Z5387 u90 90),Z1972,Z1972⟩,⟨Z2658,Z7562,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z317 7),(R Z4179 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1200,(R (R Z5064 u84 84) u86 86),Z1200,Z1200⟩,⟨Z2131,Z5572,Z2131,Z2131⟩,Z2908⟩,⟨⟨Z484,(R Z4408 u117 117),Z484,Z484⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5202 u86 86) u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u100 Z2270 100),(R (R Z5858 u117 117) u124 124),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3326⟩,⟨⟨(R u7 Z719 7),(R (R Z4785 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1847 100),(R Z5293 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u80 Z2487 80),(R Z6996 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,(R Z4939 u90 90),Z982,Z982⟩,⟨(R u71 Z2007 71),(R (R Z5406 u90 90) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2679,Z7628,Z2679,Z2679⟩⟩,⟨⟨Z334,(R Z4218 u86 86),Z334,Z334⟩,⟨(R u57 Z1244 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2188,Z5626,Z2188,Z2188⟩,(R u57 Z2945 57)⟩,⟨⟨Z518,(R Z4582 u124 124),Z518,Z518⟩,⟨(R u1 Z1672 1),(R (R Z5220 u86 86) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2342 u125 125),(R Z6796 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3378⟩,⟨⟨(R u80 Z800 80),(R Z4819 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1863 100),(R Z5319 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2541 121),Z7090,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3645⟩⟩,⟨⟨⟨Z153,Z3868,Z153,Z153⟩,⟨(R u30 Z1078 30),Z4961,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2055 u36 36),Z5437,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7737 u28 28) u95 95),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4278 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1369,(R Z5150 u84 84),Z1369,Z1369⟩,⟨Z2223,(R (R Z5748 u117 117) u124 124),Z2223,Z2223⟩,Z3018⟩,⟨⟨Z599,(R Z4702 u124 124),Z599,Z599⟩,⟨Z1732,(R Z5242 u86 86),Z1732,Z1732⟩,⟨Z2401,(R Z6846 u28 28),Z2401,Z2401⟩,Z3427⟩,⟨⟨(R u65 Z845 65),(R Z4860 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R (R Z5338 u90 90) u124 124),Z1897,Z1897⟩,⟨Z2599,Z7208,Z2599,Z2599⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4865 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),(R Z5345 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2610,(R Z7251 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z3982 u76 76) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u30 Z1087 30),Z4970,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u100 Z2067 100),(R Z5471 u124 124),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2821 u86 86) u117 117),(R Z7750 u28 28),(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4284 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u95 95),(R Z5160 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2230,Z5756,Z2230,Z2230⟩,(R u57 Z3033 57)⟩,⟨⟨Z625,(R Z4743 u76 76),Z625,Z625⟩,⟨(R u100 Z1740 100),(R Z5259 u86 86),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2412,Z6885,Z2412,Z2412⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4899 u76 76) u117 117) u124 124),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1956,(R Z5375 u90 90),Z1956,Z1956⟩,⟨Z2644,Z7500,Z2644,Z2644⟩⟩,⟨⟨Z270,Z4062,Z270,Z270⟩,⟨(R u71 Z1167 71),Z5037,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),Z5537,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2878⟩,⟨⟨Z452,Z4350,Z452,Z452⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z5187 u84 84) u117 117),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2249,(R Z5805 u124 124),Z2249,Z2249⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u80 Z679 80),(R (R Z4771 u76 76) u86 86),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1788 u36 36),(R Z5280 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2444 127),Z6913,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z4927 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,(R (R Z5393 u90 90) u117 117),Z1977,Z1977⟩,⟨Z2663,Z7586,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4192 u86 86) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1207,(R (R Z5070 u84 84) u86 86),Z1207,Z1207⟩,⟨(R (R Z2159 u46 46) u58 58),Z5610,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z2917⟩,⟨⟨(R Z491 u90 90),(R Z4454 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1574,(R Z5208 u86 86),Z1574,Z1574⟩,⟨Z2310,(R Z6410 u28 28),Z2310,Z2310⟩,Z3339⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4791 u76 76) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1852 100),(R (R Z5299 u86 86) u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2501 u128 128),Z7032,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z4945 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R Z5415 u90 90) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2691 u36 36),(R Z7650 u28 28),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4248 u86 86) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R (R Z5100 u84 84) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2200,Z5640,Z2200,Z2200⟩,(R u121 Z2952 121)⟩,⟨⟨(R Z540 u76 76),(R Z4606 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5228 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2377 126),(R Z6808 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3386⟩,⟨⟨(R u80 Z808 80),(R Z4832 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 Z1868 100),(R Z5324 u90 90),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2570,Z7107,Z2570,Z2570⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z866,(R Z4870 u76 76),Z866,Z866⟩,⟨Z1924,(R Z5349 u90 90),Z1924,Z1924⟩,⟨Z2619,Z7273,Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3988 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z4984,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z5476,Z2071,Z2071⟩,⟨Z2832,(R Z7755 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z421 65),(R Z4295 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1393 u95 95),(R Z5169 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2235,(R Z5766 u124 124),Z2235,Z2235⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z632,(R Z4748 u76 76),Z632,Z632⟩,⟨(R u100 Z1749 100),(R Z5265 u86 86),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2426 u63 63),Z6890,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z4907 u84 84),Z917,Z917⟩,⟨Z1962,(R Z5379 u90 90),Z1962,Z1962⟩,⟨Z2648,Z7520,Z2648,Z2648⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4126 u84 84) u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1183,(R Z5047 u117 117),Z1183,Z1183⟩,⟨(R u121 Z2117 121),Z5551,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2897⟩,⟨⟨Z458,Z4370,Z458,Z458⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5194 u86 86) u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2258,Z5818,Z2258,Z2258⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨(R u80 Z689 80),(R (R Z4777 u76 76) u86 86),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u100 Z1794 100),(R Z5285 u86 86),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2459,Z6969,Z2459,Z2459⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R Z4931 u86 86),Z969,Z969⟩,⟨(R u7 Z1987 7),(R Z5398 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2667,(R Z7591 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z327 71),(R Z4201 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z5075 u84 84) u90 90),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2175,(R Z5615 u124 124),Z2175,Z2175⟩,(R Z2926 u128 128)⟩,⟨⟨Z497,Z4526,Z497,Z497⟩,⟨Z1606,(R Z5213 u86 86),Z1606,Z1606⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6721 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3355⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1856 100),(R (R (R Z5308 u86 86) u117 117) u124 124),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2515 57),Z7083,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z4949 u90 90),Z1049,Z1049⟩,⟨(R u71 Z2023 71),Z5426,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u100 Z2698 100),(R Z7689 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4262 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R Z5119 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z5710,Z2212,Z2212⟩,(R u121 Z2957 121)⟩,⟨⟨Z545,(R Z4642 u124 124),Z545,Z545⟩,⟨(R u65 Z1701 65),(R Z5232 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2386 126),(R Z6819 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3413⟩,⟨⟨(R u1 Z814 1),(R Z4849 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1873,(R Z5330 u90 90),Z1873,Z1873⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7133 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z877,(R (R Z4874 u76 76) u124 124),Z877,Z877⟩,⟨Z1937,(R Z5365 u90 90),Z1937,Z1937⟩,⟨Z2630,(R Z7322 u28 28),Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z5013,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2075 100),Z5483,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2851 u63 63),(R Z7765 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4306 u90 90) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5176 u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2239,(R Z5772 u124 124),Z2239,Z2239⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z646,(R (R Z4754 u76 76) u84 84),Z646,Z646⟩,⟨(R u100 Z1754 100),(R Z5270 u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u127 Z2430 127),Z6894,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R Z4917 u84 84) u117 117),Z926,Z926⟩,⟨Z1968,(R Z5384 u90 90),Z1968,Z1968⟩,⟨Z2655,(R Z7527 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),(R Z4154 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1195,(R (R Z5059 u84 84) u86 86),Z1195,Z1195⟩,⟨(R u121 Z2125 121),Z5560,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z462,Z4390,Z462,Z462⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5199 u86 86) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2267 u36 36),(R Z5850 u124 124),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3321⟩,⟨⟨(R Z703 u94 94),(R (R Z4781 u76 76) u86 86),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1817,(R Z5289 u86 86),Z1817,Z1817⟩,⟨Z2481,(R Z6993 u28 28),Z2481,Z2481⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R (R Z4935 u86 86) u124 124),Z976,Z976⟩,⟨(R u7 Z1995 7),(R Z5403 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2673,(R Z7595 u28 28),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z331 71),(R Z4213 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5080 u84 84) u90 90),Z1235,Z1235⟩,⟨Z2185,(R Z5621 u117 117),Z2185,Z2185⟩,(R u57 Z2939 57)⟩,⟨⟨Z509,Z4562,Z509,Z509⟩,⟨Z1659,(R Z5217 u86 86),Z1659,Z1659⟩,⟨Z2334,Z6757,Z2334,Z2334⟩,Z3373⟩,⟨⟨(R u80 Z794 80),(R Z4813 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u100 Z1860 100),(R Z5316 u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u57 Z2522 57),Z7087,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1073 u86 86) u117 117),Z4957,(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨Z2050,Z5434,Z2050,Z2050⟩,⟨Z2738,(R Z7696 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z367 71),(R Z4274 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,(R Z5143 u84 84),Z1358,Z1358⟩,⟨Z2219,(R Z5741 u124 124),Z2219,Z2219⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z561,(R Z4658 u117 117),Z561,Z561⟩,⟨Z1718,(R Z5239 u86 86),Z1718,Z1718⟩,⟨(R u126 Z2393 126),Z6838,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3422⟩,⟨⟨(R u1 Z828 1),(R Z4854 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1888,(R Z5335 u90 90),Z1888,Z1888⟩,⟨Z2592,Z7158,Z2592,Z2592⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z885,(R Z4886 u76 76),Z885,Z885⟩,⟨Z1952,(R Z5370 u90 90),Z1952,Z1952⟩,⟨Z2638,Z7490,Z2638,Z2638⟩⟩,⟨⟨Z247,(R Z4028 u76 76),Z247,Z247⟩,⟨(R u7 Z1149 7),(R Z5017 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5492 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 Z2860 127)⟩,⟨⟨Z440,Z4330,Z440,Z440⟩,⟨Z1461,(R (R Z5181 u84 84) u124 124),Z1461,Z1461⟩,⟨Z2243,(R Z5794 u124 124),Z2243,Z2243⟩,(R u126 Z3204 126)⟩,⟨⟨Z652,(R (R Z4765 u76 76) u84 84),Z652,Z652⟩,⟨Z1763,(R (R Z5275 u86 86) u124 124),Z1763,Z1763⟩,⟨(R u127 Z2439 127),Z6898,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3786,Z35,Z35⟩,⟨Z942,(R Z4922 u86 86),Z942,Z942⟩,⟨Z1973,(R (R Z5388 u90 90) u124 124),Z1973,Z1973⟩,⟨Z2659,Z7566,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4182 u84 84) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1201,(R (R Z5065 u84 84) u86 86),Z1201,Z1201⟩,⟨Z2136,(R Z5575 u124 124),Z2136,Z2136⟩,Z2910⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4414 u124 124),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5203 u86 86) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u100 Z2273 100),(R Z5860 u124 124),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3327⟩,⟨⟨(R u7 Z720 7),(R (R Z4786 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1848 100),(R (R Z5294 u86 86) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u80 Z2489 80),(R Z6997 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z983,(R Z4941 u90 90),Z983,Z983⟩,⟨(R u71 Z2010 71),(R (R Z5408 u90 90) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2681,Z7632,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z335 7),(R Z4222 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z5629,Z2189,Z2189⟩,(R u57 Z2946 57)⟩,⟨⟨Z519,Z4590,Z519,Z519⟩,⟨(R u1 Z1674 1),(R Z5222 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2344 u125 125),Z6802,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3380⟩,⟨⟨(R u80 Z804 80),(R Z4821 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 Z1864 100),(R Z5320 u90 90),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2542 121),Z7091,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3647⟩⟩,⟨⟨⟨Z155,Z3875,Z155,Z155⟩,⟨Z1079,(R Z4962 u117 117),Z1079,Z1079⟩,⟨(R u100 Z2057 100),(R Z5439 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7739 u28 28) u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z4279 u90 90),Z387,Z387⟩,⟨Z1370,(R Z5154 u84 84),Z1370,Z1370⟩,⟨Z2224,(R Z5750 u124 124),Z2224,Z2224⟩,(R u57 Z3020 57)⟩,⟨⟨Z609,(R (R Z4733 u76 76) u84 84),Z609,Z609⟩,⟨(R Z1734 u36 36),(R (R Z5243 u86 86) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2402,(R Z6847 u28 28),Z2402,Z2402⟩,Z3428⟩,⟨⟨(R u65 Z847 65),(R Z4861 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R Z5341 u90 90),Z1898,Z1898⟩,⟨Z2602,(R Z7217 u28 28),Z2602,Z2602⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z4866 u76 76) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),(R Z5346 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2611,(R Z7253 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R Z165 u36 36),(R (R Z3985 u76 76) u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1088,Z4974,Z1088,Z1088⟩,⟨(R u100 Z2068 100),Z5473,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2825,(R Z7752 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z404 1),(R Z4286 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1390 u95 95),(R Z5162 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2232,(R Z5757 u117 117),Z2232,Z2232⟩,(R u57 Z3034 57)⟩,⟨⟨Z628,(R Z4745 u76 76),Z628,Z628⟩,⟨(R u100 Z1741 100),(R Z5261 u86 86),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2422 u63 63),Z6887,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4901 u76 76) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,(R Z5376 u90 90),Z1957,Z1957⟩,⟨Z2645,Z7510,Z2645,Z2645⟩⟩,⟨⟨Z288,Z4086,Z288,Z288⟩,⟨(R u71 Z1171 71),(R Z5038 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2102 57),(R Z5538 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z2884⟩,⟨⟨Z453,(R Z4354 u117 117),Z453,Z453⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5188 u84 84) u117 117) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2252,Z5808,Z2252,Z2252⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u80 Z680 80),(R (R Z4774 u76 76) u86 86),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1789 u36 36),(R (R Z5281 u86 86) u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2446 127),(R Z6949 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3803,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z4928 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5394 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2664,(R (R Z7588 u28 28) u95 95),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z324 71),(R Z4194 u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,(R (R (R Z5071 u84 84) u86 86) u124 124),Z1217,Z1217⟩,⟨(R (R Z2161 u46 46) u58 58),Z5611,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z2920⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4458,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1577 u63 63),(R Z5209 u86 86),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6554 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3351⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4792 u76 76) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1853 100),(R Z5300 u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2507,(R Z7043 u28 28),Z2507,Z2507⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨Z1032,(R Z4946 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z5420,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2692 u36 36),(R Z7651 u28 28),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4254 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5109 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,(R Z5643 u117 117),Z2204,Z2204⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z541 u76 76),(R Z4614 u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5229 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2380 126),Z6814,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3388⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4834 u76 76) u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u100 Z1869 100),(R (R Z5325 u90 90) u124 124),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2576,(R Z7118 u28 28),Z2576,Z2576⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z868,(R Z4871 u76 76),Z868,Z868⟩,⟨Z1925,(R (R Z5350 u90 90) u124 124),Z1925,Z1925⟩,⟨Z2620,Z7279,Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3990 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4987 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2072,Z5478,Z2072,Z2072⟩,⟨Z2848,(R Z7757 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4298 u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5170 u84 84) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2236,Z5769,Z2236,Z2236⟩,(R u121 Z3058 121)⟩,⟨⟨Z635,(R (R Z4749 u76 76) u124 124),Z635,Z635⟩,⟨(R u100 Z1750 100),(R (R Z5266 u86 86) u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2427 u63 63),(R Z6891 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z919,(R Z4914 u84 84),Z919,Z919⟩,⟨Z1963,(R (R Z5380 u90 90) u124 124),Z1963,Z1963⟩,⟨Z2649,Z7521,Z2649,Z2649⟩⟩,⟨⟨(R Z297 u86 86),(R Z4131 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1189,(R Z5049 u124 124),Z1189,Z1189⟩,⟨(R u121 Z2119 121),Z5552,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z459,Z4380,Z459,Z459⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5195 u86 86) u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2261,(R Z5826 u124 124),Z2261,Z2261⟩,Z3317⟩,⟨⟨(R u80 Z691 80),(R (R Z4778 u76 76) u86 86),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u100 Z1796 100),(R Z5286 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6972 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R Z4932 u86 86),Z971,Z971⟩,⟨(R u7 Z1990 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2668,(R Z7592 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z328 71),(R Z4203 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5077 u84 84) u90 90),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2177,Z5617,Z2177,Z2177⟩,(R Z2928 u128 128)⟩,⟨⟨Z499,(R Z4545 u124 124),Z499,Z499⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5214 u86 86),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2323,Z6734,Z2323,Z2323⟩,Z3357⟩,⟨⟨(R u71 Z749 71),(R (R Z4796 u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1857 100),(R (R Z5310 u86 86) u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2516 57),Z7084,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R (R Z4950 u90 90) u124 124),Z1060,Z1060⟩,⟨Z2030,(R Z5427 u117 117),Z2030,Z2030⟩,⟨(R u100 Z2704 100),(R Z7690 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4264 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1293 30),(R Z5121 u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2213,(R Z5715 u124 124),Z2213,Z2213⟩,(R u121 Z2961 121)⟩,⟨⟨Z548,Z4650,Z548,Z548⟩,⟨(R u65 Z1703 65),(R (R Z5233 u86 86) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2388 126),(R Z6829 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3415⟩,⟨⟨(R u1 Z817 1),(R Z4850 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1876,(R Z5332 u90 90),Z1876,Z1876⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7135 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,(R (R Z4881 u76 76) u124 124),Z879,Z879⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5366 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2632,(R Z7343 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4014 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5014,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,(R Z5486 u124 124),Z2076,Z2076⟩,⟨(R u127 Z2856 127),(R Z7768 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4307 u90 90) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5178 u84 84),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2240,(R Z5781 u124 124),Z2240,Z2240⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z647,(R (R Z4757 u76 76) u84 84),Z647,Z647⟩,⟨Z1755,(R Z5271 u86 86),Z1755,Z1755⟩,⟨(R u127 Z2433 127),Z6895,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z938,(R Z4918 u84 84),Z938,Z938⟩,⟨Z1969,(R Z5385 u90 90),Z1969,Z1969⟩,⟨Z2656,(R Z7529 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z315 7),(R Z4158 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,(R (R Z5060 u84 84) u86 86),Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z5567,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2905⟩,⟨⟨Z464,Z4394,Z464,Z464⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5200 u86 86) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2268 u36 36),Z5854,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3322⟩,⟨⟨Z705,(R (R (R Z4782 u76 76) u86 86) u124 124),Z705,Z705⟩,⟨(R u100 Z1845 100),(R (R Z5290 u86 86) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u80 Z2484 80),(R Z6994 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z977,(R Z4937 u90 90),Z977,Z977⟩,⟨(R u7 Z1996 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2675,(R Z7596 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z332 71),(R Z4214 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z5622,Z2186,Z2186⟩,(R u57 Z2940 57)⟩,⟨⟨Z514,Z4564,Z514,Z514⟩,⟨(R u1 Z1663 1),(R (R Z5218 u86 86) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z6793,Z2336,Z2336⟩,Z3375⟩,⟨⟨(R u80 Z798 80),(R Z4816 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1861 100),(R Z5317 u90 90),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2525 57),Z7088,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1074 u86 86) u117 117),Z4959,(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R Z2052 u36 36),Z5435,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7728,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4276 u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1364 u28 28),(R (R Z5146 u84 84) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2220,Z5744,Z2220,Z2220⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4662,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1720,(R Z5240 u86 86),Z1720,Z1720⟩,⟨(R u126 Z2394 126),(R Z6841 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3424⟩,⟨⟨(R u65 Z840 65),(R (R Z4857 u76 76) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R (R Z5336 u90 90) u117 117),Z1893,Z1893⟩,⟨Z2593,Z7168,Z2593,Z2593⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3755,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z887,(R (R Z4887 u76 76) u124 124),Z887,Z887⟩,⟨Z1953,(R (R Z5371 u90 90) u124 124),Z1953,Z1953⟩,⟨Z2640,(R Z7491 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z267,(R (R Z4042 u76 76) u124 124),Z267,Z267⟩,⟨(R u71 Z1158 71),Z5018,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z5497 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 Z2868 127)⟩,⟨⟨Z443,Z4334,Z443,Z443⟩,⟨Z1490,(R (R Z5183 u84 84) u117 117),Z1490,Z1490⟩,⟨Z2245,Z5796,Z2245,Z2245⟩,(R u126 Z3205 126)⟩,⟨⟨Z657,(R (R (R Z4766 u76 76) u84 84) u124 124),Z657,Z657⟩,⟨Z1765,(R Z5277 u86 86),Z1765,Z1765⟩,⟨Z2440,Z6899,Z2440,Z2440⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z4923 u86 86),Z943,Z943⟩,⟨Z1974,(R Z5390 u90 90),Z1974,Z1974⟩,⟨Z2660,(R Z7568 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4189 u86 86) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1203,(R (R Z5066 u84 84) u86 86),Z1203,Z1203⟩,⟨Z2145,Z5602,Z2145,Z2145⟩,Z2911⟩,⟨⟨(R Z488 u76 76),Z4442,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1554,(R (R (R Z5204 u86 86) u90 90) u117 117),Z1554,Z1554⟩,⟨(R u100 Z2279 100),(R Z5866 u124 124),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3328⟩,⟨⟨(R u7 Z722 7),(R (R Z4788 u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1849 100),(R Z5295 u86 86),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u80 Z2493 80),(R Z6999 u28 28),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,(R Z4942 u90 90),Z986,Z986⟩,⟨(R u71 Z2012 71),(R (R Z5410 u90 90) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2684,(R Z7633 u28 28),Z2684,Z2684⟩⟩,⟨⟨(R u7 Z337 7),(R Z4226 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),(R (R Z5085 u84 84) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2194,(R Z5634 u117 117),Z2194,Z2194⟩,(R u57 Z2947 57)⟩,⟨⟨Z531,Z4594,Z531,Z531⟩,⟨(R u1 Z1675 1),(R Z5224 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2345 u125 125),Z6804,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3382⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4828 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u100 Z1865 100),(R Z5321 u90 90),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2547 121),Z7092,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨(R u30 Z1081 30),Z4963,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2058,(R Z5462 u124 124),Z2058,Z2058⟩,⟨(R u126 Z2809 126),(R Z7742 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4281 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R (R Z5155 u84 84) u124 124),Z1375,Z1375⟩,⟨Z2225,Z5753,Z2225,Z2225⟩,(R u57 Z3021 57)⟩,⟨⟨Z615,(R (R Z4734 u76 76) u86 86),Z615,Z615⟩,⟨(R Z1735 u36 36),(R Z5244 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2405,Z6879,Z2405,Z2405⟩,Z3430⟩,⟨⟨(R u65 Z849 65),(R Z4862 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R Z5342 u90 90),Z1899,Z1899⟩,⟨Z2605,Z7220,Z2605,Z2605⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z4868 u76 76),Z859,Z859⟩,⟨(R Z1922 u117 117),(R Z5347 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2612,(R Z7255 u28 28),Z2612,Z2612⟩⟩,⟨⟨(R Z166 u36 36),(R (R Z3986 u76 76) u90 90),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1129,(R Z4975 u117 117),Z1129,Z1129⟩,⟨(R u100 Z2069 100),Z5474,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2826,(R Z7753 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),(R Z4288 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R (R Z5163 u84 84) u124 124),Z1391,Z1391⟩,⟨Z2233,Z5758,Z2233,Z2233⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z629,(R Z4746 u76 76),Z629,Z629⟩,⟨Z1743,(R Z5263 u86 86),Z1743,Z1743⟩,⟨Z2423,Z6888,Z2423,Z2423⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4904 u84 84) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1959,(R Z5377 u90 90),Z1959,Z1959⟩,⟨Z2646,(R Z7512 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R Z294 u86 86),Z4094,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1174 71),(R Z5043 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z5542,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2885⟩,⟨⟨Z454,Z4358,Z454,Z454⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5190 u84 84) u124 124),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2254,(R Z5809 u124 124),Z2254,Z2254⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u80 Z682 80),(R (R Z4775 u76 76) u86 86),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1790 u36 36),(R Z5282 u86 86),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2449,Z6957,Z2449,Z2449⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3805,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R Z4929 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z5395 u90 90) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2665,(R Z7589 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),(R Z4198 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,(R (R Z5073 u84 84) u90 90),Z1228,Z1228⟩,⟨Z2166,(R Z5613 u117 117),Z2166,Z2166⟩,Z2923⟩,⟨⟨Z493,(R Z4462 u124 124),Z493,Z493⟩,⟨(R Z1578 u63 63),(R Z5211 u86 86),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6694,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3352⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4793 u76 76) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u100 Z1854 100),(R (R Z5301 u86 86) u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2509 57),Z7054,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R Z4947 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z5424,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2693,Z7672,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z361 71),(R Z4258 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5110 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2206,(R Z5650 u124 124),Z2206,Z2206⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z543 u76 76),Z4622,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5230 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2382 126),Z6816,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3390⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4835 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u100 Z1870 100),(R Z5327 u90 90),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7124,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z873,(R (R Z4872 u76 76) u117 117),Z873,Z873⟩,⟨Z1928,(R Z5363 u90 90),Z1928,Z1928⟩,⟨Z2623,Z7283,Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3994 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5008 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2073 100),(R Z5479 u124 124),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2849 u63 63),(R Z7759 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4300 u90 90) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5172 u84 84),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2237,(R Z5770 u117 117),Z2237,Z2237⟩,(R u121 Z3059 121)⟩,⟨⟨Z641,(R (R (R Z4751 u76 76) u84 84) u86 86),Z641,Z641⟩,⟨(R u100 Z1752 100),(R Z5268 u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2428,(R Z6892 u95 95),Z2428,Z2428⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,(R Z4915 u84 84),Z921,Z921⟩,⟨Z1965,(R Z5382 u90 90),Z1965,Z1965⟩,⟨Z2651,(R Z7524 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R Z298 u86 86),(R Z4138 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1193,(R Z5051 u117 117),Z1193,Z1193⟩,⟨(R u121 Z2121 121),Z5553,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z460,Z4382,Z460,Z460⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5197 u86 86) u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2264 u36 36),(R Z5830 u124 124),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3318⟩,⟨⟨(R u80 Z693 80),(R (R Z4779 u76 76) u86 86),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z1797 100),(R Z5287 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6980,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3822,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,(R (R Z4933 u86 86) u117 117),Z973,Z973⟩,⟨(R u7 Z1992 7),(R Z5400 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2670,(R Z7593 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z329 71),(R Z4209 u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1233 u84 84),(R (R Z5078 u84 84) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2180,Z5618,Z2180,Z2180⟩,(R Z2929 u128 128)⟩,⟨⟨Z500,(R Z4546 u124 124),Z500,Z500⟩,⟨(R u80 Z1649 80),(R Z5215 u86 86),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2325,(R Z6738 u28 28),Z2325,Z2325⟩,Z3359⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u100 Z1858 100),(R Z5313 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2518 57),(R Z7085 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u86 86),Z4955,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2032,(R Z5429 u124 124),Z2032,Z2032⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z7693 u28 28),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4270 u90 90),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5124 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2216,(R Z5730 u124 124),Z2216,Z2216⟩,(R u121 Z2962 121)⟩,⟨⟨Z550,Z4654,Z550,Z550⟩,⟨(R u65 Z1704 65),(R Z5237 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2390 126),Z6835,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3417⟩,⟨⟨(R u1 Z819 1),(R Z4852 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1879,(R Z5333 u90 90),Z1879,Z1879⟩,⟨Z2589,Z7146,Z2589,Z2589⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3750,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R Z4883 u76 76),Z882,Z882⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5368 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2635,(R Z7358 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z5015,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2080,Z5488,Z2080,Z2080⟩,Z2858⟩,⟨⟨(R u65 Z431 65),Z4314,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R (R Z5179 u84 84) u117 117),Z1447,Z1447⟩,⟨Z2241,(R Z5786 u124 124),Z2241,Z2241⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z649,(R (R Z4758 u76 76) u84 84),Z649,Z649⟩,⟨Z1756,(R (R Z5273 u86 86) u117 117),Z1756,Z1756⟩,⟨(R u127 Z2435 127),Z6896,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R (R Z4919 u84 84) u124 124),Z940,Z940⟩,⟨Z1971,(R (R Z5386 u90 90) u117 117),Z1971,Z1971⟩,⟨Z2657,(R Z7530 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1198,(R (R Z5062 u84 84) u86 86),Z1198,Z1198⟩,⟨(R u121 Z2128 121),(R Z5568 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2907⟩,⟨⟨Z473,Z4402,Z473,Z473⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5201 u86 86) u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2269,(R Z5855 u124 124),Z2269,Z2269⟩,Z3323⟩,⟨⟨(R u7 Z716 7),(R (R Z4784 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1846 100),(R Z5292 u86 86),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2485,(R Z6995 u28 28),Z2485,Z2485⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,(R Z4938 u90 90),Z980,Z980⟩,⟨(R u7 Z1997 7),(R Z5405 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2677,Z7621,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z333 71),(R Z4215 u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,(R Z5623 u124 124),Z2187,Z2187⟩,(R u57 Z2941 57)⟩,⟨⟨Z515,Z4570,Z515,Z515⟩,⟨(R u1 Z1666 1),(R Z5219 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,Z6795,Z2339,Z2339⟩,Z3376⟩,⟨⟨(R u80 Z799 80),(R Z4817 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1862 100),(R Z5318 u90 90),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2535 121),Z7089,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3644⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1077,Z4960,Z1077,Z1077⟩,⟨(R Z2053 u36 36),Z5436,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7732,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4277 u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1365 u28 28),(R Z5148 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2222,(R Z5745 u124 124),Z2222,Z2222⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4666 u124 124),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1729,(R Z5241 u86 86),Z1729,Z1729⟩,⟨Z2396,(R Z6844 u28 28),Z2396,Z2396⟩,Z3425⟩,⟨⟨(R u65 Z843 65),(R Z4859 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,(R Z5337 u90 90),Z1894,Z1894⟩,⟨Z2596,(R Z7205 u28 28),Z2596,Z2596⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4892 u76 76) u124 124),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1954,(R Z5373 u90 90),Z1954,Z1954⟩,⟨Z2642,Z7497,Z2642,Z2642⟩⟩,⟨⟨Z268,(R Z4054 u86 86),Z268,Z268⟩,⟨(R u71 Z1161 71),(R Z5019 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z5506 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z2869 127)⟩,⟨⟨Z447,Z4338,Z447,Z447⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5184 u84 84),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2246,Z5799,Z2246,Z2246⟩,(R u126 Z3207 126)⟩,⟨⟨(R u30 Z658 30),(R (R (R Z4768 u76 76) u86 86) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1779,(R Z5278 u86 86),Z1779,Z1779⟩,⟨(R u127 Z2441 127),Z6900,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,(R Z4924 u86 86),Z958,Z958⟩,⟨Z1975,(R Z5391 u90 90),Z1975,Z1975⟩,⟨Z2661,(R Z7578 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4190 u86 86) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1205,(R (R Z5067 u84 84) u86 86),Z1205,Z1205⟩,⟨Z2151,Z5608,Z2151,Z2151⟩,Z2914⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4446,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1556,(R (R Z5205 u86 86) u90 90),Z1556,Z1556⟩,⟨(R (R Z2291 u76 76) u124 124),Z6030,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3335⟩,⟨⟨(R u7 Z723 7),(R (R Z4789 u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1850 100),(R (R Z5296 u86 86) u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u80 Z2495 80),(R Z7000 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,(R Z4943 u90 90),Z989,Z989⟩,⟨(R u71 Z2013 71),(R (R Z5412 u90 90) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2689 u36 36),Z7641,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4235 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2196,Z5638,Z2196,Z2196⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z535,Z4598,Z535,Z535⟩,⟨(R u65 Z1689 65),(R Z5225 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u125 125),Z6805,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3384⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4829 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u100 Z1866 100),(R Z5322 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2548 121),(R Z7097 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩⟩,⟨⟨⟨Z162,(R Z3903 u84 84),Z162,Z162⟩,⟨Z1082,(R Z4964 u124 124),Z1082,Z1082⟩,⟨(R u100 Z2061 100),Z5464,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z2812 126),(R Z7743 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4282 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,(R Z5158 u84 84),Z1376,Z1376⟩,⟨Z2226,Z5754,Z2226,Z2226⟩,(R u57 Z3022 57)⟩,⟨⟨Z620,(R (R Z4735 u76 76) u90 90),Z620,Z620⟩,⟨(R Z1736 u36 36),(R (R Z5245 u86 86) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2406,Z6883,Z2406,Z2406⟩,Z3437⟩,⟨⟨(R u65 Z851 65),(R Z4863 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5343 u90 90),Z1902,Z1902⟩,⟨Z2607,Z7231,Z2607,Z2607⟩,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33344 ok33344)
