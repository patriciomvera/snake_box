import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s36668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 828753601639006240) (lf 90117)) (node (lf 106113677893777) (lf 8265096193911231774748) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021381) (lf 100060658876470) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143297191) (lf 1103500665894404116) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 79174032212100) (lf 3489988615) (lf 7305793449980110340134) (lf 79174032212100)) (node (lf 1400875) (lf 1035933474257109032) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 119852807815226) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 1103512765488545886) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 116553870163979) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491159056) (lf 1080958476085575724) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769429) (lf 7896161332227578953792) (lf 66526963769429) (lf 66526963769429)) (node (lf 1148553160883421374) (lf 882806691161735176) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120407060603027) (lf 7822194192156302082076) (lf 120407060603027) (lf 120407060603027)) (node (lf 434221) (lf 981890277923356724) (lf 434221) (lf 434221)) (node (lf 140202699579551) (lf 8855419056655101018196) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522857) (lf 7231817312605183361044) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597573) (lf 3359079) (lf 7305793446681575456800) (lf 1597573)) (node (lf 11476967587) (lf 9372062967922403770396) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 8855301946572114755638) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040681643) (lf 1103478676466827296) (lf 16040681643) (lf 16040681643))) (node (node (lf 95118293049477) (lf 94561490010123) (lf 7305793455477668479024) (lf 95118293049477)) (node (lf 97318390292621) (lf 1035944469373550632) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 981901273039798330) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007253) (lf 6493920521460625080328) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670533) (lf 131950724382778) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 1116987273641525292) (lf 3959873587) (lf 3959873587)) (node (lf 16711950553) (lf 8486529200181396406336) (lf 16711950553) (lf 16711950553)) (node (lf 3178761) (lf 5682263784414951669772) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397517) (lf 1008892084880834588) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372703) (lf 139646433034292) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304993) (lf 9371954913417183887446) (lf 15101304993) (lf 15101304993)) (node (lf 3359031) (lf 999900282278887444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 882806693040783396) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 100059182432296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477229061188665412) (lf 9371900852629469298742) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 69826572574767) (lf 1103500667102363686) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433745) (lf 5100699659) (lf 999917876880851032) (lf 1433745)) (node (lf 7449485359) (lf 1144040757645852712) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1035947767908483130) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 8191029983444245594120) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026205551422750854) (lf 963886874261880843) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 8486529189186280128556) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867162) (lf 1026938369496236104) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 7305604284502109274124) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 85766739279900) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 1117009263874179124) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 9371981942711529554020) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 828753600967917590) (lf 3342661) (lf 3342661)))) (node (node (node (lf 73735) (lf 3408255) (lf 8781623046772594769956) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1026920777309929512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 9150620988537844842550) (lf 6375989323) (lf 6375989323)) (node (lf 24696987758) (lf 134705074077790) (lf 24696987758) (lf 24696987758))) (node (node (lf 11879456909) (lf 139646432870407) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 7084369473998944649260) (lf 16040583343) (lf 16040583343)) (node (lf 135804653068439) (lf 954868679756546112) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007261) (lf 7305649318299359805448) (lf 2007261) (lf 2007261))) (node (node (lf 12416458889) (lf 85765799608348) (lf 12416458889) (lf 12416458889)) (node (lf 9076653868811560468630) (lf 105557411708980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701855) (lf 1035944469373550668) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 828759097855049740) (lf 3277083) (lf 3277083))) (node (node (lf 1318945) (lf 8265006121918684200988) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 1035951066443415604) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 1103466580496564236) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457357) (lf 7305631313796454940698) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 7305676353091263610912) (lf 155655)) (node (lf 15100813457) (lf 9150539909450900865052) (lf 15100813457) (lf 15100813457)) (node (lf 97926681115943859833552900) (lf 1008906378532044854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712081639) (lf 1103478675795738646) (lf 16712081639) (lf 16712081639))) (node (node (lf 614411) (lf 3892641799) (lf 7969885243834116915238) (lf 614411)) (node (lf 10994520702001000833034) (lf 116553870278696) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14430134467) (lf 131948912115770) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 6051162634893771505672) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 119852807700487) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 864785691555921964) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691900407449987498068) (lf 8855392024062220468288) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3227907) (lf 1071957875511640072) (lf 3227907) (lf 3227907))) (node (node (lf 981870491076804746) (lf 8412490002516081475612) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356244535) (lf 1080969471201902644) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621446814) (lf 9371954912317672259668) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3309867) (lf 7305631310497920057364) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3539303) (lf 8191327234213792120864) (lf 1204363)) (node (lf 12013854883) (lf 864785690750451752) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1008906378532159542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130857723052202) (lf 1103500666699710496) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 774704907479523466) (lf 94567328596012) (lf 8191327243009885143088) (lf 774704907479523466)) (node (lf 130304007577765) (lf 1008923970718318632) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 1080980466318344250) (lf 121510599237829) (lf 121510599237829)) (node (lf 8121147479) (lf 7969660047360073564168) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832447049751) (lf 954868683447631936) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187605) (lf 7896161321232462676012) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275530) (lf 9372026958916594040896) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293449) (lf 6272559594774731063308) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 1116978477548339228) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551833775) (lf 123151745384500) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 8412724223781565628506) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 8191237155624174780436) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 1071957877390688292) (lf 4630683653)) (node (lf 125355869642914) (lf 5100699688) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 8486466144289054965814) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332299202606) (lf 1103489672254357546) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433735) (lf 117653515960331) (lf 8191237178713918963774) (lf 1433735)) (node (lf 4228243495) (lf 94562832252972) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 1026943867054456890) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 7305604282303086018568) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563860629) (lf 1117009265149542484) (lf 14563860629) (lf 14563860629)) (node (lf 135802102669463) (lf 864791188308672564) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 1008926169741606984) (lf 15101305051) (lf 15101305051)) (node (lf 3227925) (lf 7305631306099873546252) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 981870486714007580) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 1026938369496236084) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603336999258325028) (lf 1103469878763061256) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 7305703369191469744150) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122439) (lf 85771235328007) (lf 7305703377987562766374) (lf 1122439)) (node (lf 1035923583015338118) (lf 117653516009512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 954868679756480570) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107185) (lf 1103492972534120516) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879587985) (lf 864791188308672519) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622125) (lf 8264961094718503436332) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571222) (lf 1026926274868215872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826438225983) (lf 6494001586253917896712) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 828750302433935496) (lf 963856087935942684) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711688377) (lf 117653516009524) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1026943867054456908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 882806691430170636) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 9150449837458353291292) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 1035953265466703924) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 1103478675124649996) (lf 16040911075) (lf 16040911075)) (node (lf 3424597) (lf 828753601236353050) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3490145) (lf 7969786161343779700768) (lf 286739)) (node (lf 1335331) (lf 9150548916650155622428) (lf 1335331) (lf 1335331)) (node (lf 116561454579844) (lf 1116992771199549494) (lf 116561454579844) (lf 116561454579844)) (node (lf 16108011748) (lf 1103500666028621846) (lf 16108011748) (lf 16108011748))) (node (node (lf 1663115) (lf 116553870016523) (lf 855785095679164458) (lf 1663115)) (node (lf 783720904639398026) (lf 136347495497768) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043744303020015894674) (lf 117653516156986) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 7231754255613330292744) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931262867980292) (lf 123154362794042) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080969475564880044) (lf 8412580083304722071596) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136903762043093) (lf 8265105220901695832128) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293443) (lf 7305793433487435923464) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 819740897712701468) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956079) (lf 116553870278708) (lf 69823350956079) (lf 69823350956079)) (node (lf 193520556818520) (lf 9372062998708729348180) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211569) (lf 7231871355800711905300) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3342703) (lf 7969741127546529169444) (lf 1597587)) (node (lf 1351717) (lf 963864884028997672) (lf 1351717) (lf 1351717)) (node (lf 117661100425350) (lf 1008906378532192310) (lf 117661100425350) (lf 117661100425350)) (node (lf 1941733) (lf 134702523777060) (lf 1941733) (lf 1941733))) (node (node (lf 647185) (lf 100064886702132) (lf 999903583229689918) (lf 647185)) (node (lf 1062946280693907620) (lf 1026940568519524392) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406084) (lf 1008923970718318650) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 5903633718300100444168) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044239291965446) (lf 9060319304) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 9150539918246993887276) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 963886874261880904) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 7231790286609372577804) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 819740898920677404) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1144019871287656606) (lf 136347495530548) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876195) (lf 9150621008329054142554) (lf 1876195) (lf 1876195)) (node (lf 3277119) (lf 7305631311597431685142) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 7969876235535350530084) (lf 13221568645)) (node (lf 125355869642884) (lf 123151745187880) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698504387) (lf 8412697182392592056374) (lf 14698504387) (lf 14698504387)) (node (lf 16175194287) (lf 1103490772168654896) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 123154631229492) (lf 8191246189211708604484) (lf 1140957193)) (node (lf 11879702695) (lf 981879282806980652) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881943) (lf 1144037459110920250) (lf 122610110881943) (lf 122610110881943)) (node (lf 25233924214) (lf 6493974564656153624584) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416376969) (lf 1080981567373705302) (lf 12416376969) (lf 12416376969)) (node (lf 105015642742935) (lf 963870381587218484) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 1035951066443415624) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 7969732107153134878732) (lf 3211543) (lf 3211543))) (node (node (lf 14966595743) (lf 1080949679992553500) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1144031961552699444) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1103489669972656136) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 891813891356016662) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1122313) (lf 85765396856843) (lf 891813892429758502) (lf 1122313)) (node (lf 26940786663461) (lf 131948912001064) (lf 26940786663461) (lf 26940786663461)) (node (lf 1966224) (lf 1026926274868150330) (lf 1966224) (lf 1966224)) (node (lf 1974509) (lf 1103500669249847366) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 105557411708939) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 94562832302124) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 954868679756578880) (lf 1777753) (lf 1777753)) (node (lf 140204310388959) (lf 7305658325498614562824) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 972878685320429704) (lf 1116978477548240924) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11584834533905444192282) (lf 126450682773556) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202833862875) (lf 8043744303011894837332) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 7969876222341210996748) (lf 3211559) (lf 3211559))) (node (node (lf 10805829789) (lf 1008892084880998428) (lf 10805829789) (lf 10805829789)) (node (lf 42336097181763) (lf 1080990361923141684) (lf 42336097181763) (lf 42336097181763)) (node (lf 16040911047) (lf 1103500665357533196) (lf 16040911047) (lf 16040911047)) (node (lf 3408215) (lf 8191327230915257237530) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 972878685319921696) (lf 1106053)) (node (lf 3422871587) (lf 9150593952646429409308) (lf 3422871587) (lf 3422871587)) (node (lf 125358554259588) (lf 7896071254737473241142) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040960203) (lf 1103489671180615706) (lf 16040960203) (lf 16040960203))) (node (node (lf 81000833945388945089052676) (lf 136348502523944) (lf 891813893100847152) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 963886874261880872) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 126450682921018) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 5534689829625983565832) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670547) (lf 125351036928011) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475564863632) (lf 94563100852268) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885015) (lf 8412724209487914467392) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 7969885227341442498568) (lf 3482023) (lf 3482023))) (node (node (lf 2214830101) (lf 85767007666204) (lf 2214830101) (lf 2214830101)) (node (lf 96111964126363120197550110) (lf 125351037042740) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321433) (lf 8855419057754612645974) (lf 15101321433) (lf 15101321433)) (node (lf 3391797) (lf 7305703368091958116372) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3457393) (lf 7231916400593078714404) (lf 872488965)) (node (lf 29140078370853) (lf 1035922479140667432) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 8265096208204882935862) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 1103478676869480486) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 105557411659783) (lf 1071964475802632260) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1117015860944044072) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 1117010363385823290) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114800375) (lf 828744803935240200) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282224791) (lf 136348502523976) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091763) (lf 8412724198492798189612) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245066907) (lf 1117009263874179144) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 8191020978444014092300) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 8412535038512355262492) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1008922871206674484) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 9371972933313251541088) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 7231862349700968775702) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 8191246171619522560036) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 136347495333928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495237412451287052) (lf 9150593966940080570422) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911023) (lf 134702926594110) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473609) (lf 126450682724363) (lf 8781623065464292442182) (lf 3288473609)) (node (lf 12819226795) (lf 1080958476085526572) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631447) (lf 1117019159478976570) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130745) (lf 7969714090555602108424) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416458901) (lf 1117015860944044043) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 1035927976698888244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 1080990361923141704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 7305658327697637818380) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 864776895462899740) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 1080983764853276724) (lf 5570617411) (lf 5570617411)) (node (lf 9003074083391570215076) (lf 1103503963624030216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244363) (lf 7969885235038023893014) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205138888510980100) (lf 954848891969896476) (lf 1071957877524906022) (lf 9740205138888510980100)) (node (lf 1333091880732508196) (lf 963875879145439272) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5839167571) (lf 1144019866924613690) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 1103503968053215306) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 4832313355) (lf 10403094675) (lf 10403094675)) (node (lf 62125695639569) (lf 981879282807029804) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332287348809) (lf 1035933474257207360) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204243271902) (lf 7231916385199915925512) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85231410240267290920763402) (lf 774704901707366428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483357) (lf 105557948629044) (lf 483357) (lf 483357)) (node (lf 140202833862815) (lf 9371909876321398472788) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326247) (lf 6051225691885624573972) (lf 3326247) (lf 3326247))) (node (node (lf 15100813471) (lf 1026906483658948636) (lf 15100813471) (lf 15100813471)) (node (lf 42336097181701) (lf 1144046255204073524) (lf 42336097181701) (lf 42336097181701)) (node (lf 15503777959) (lf 1103478675661520916) (lf 15503777959) (lf 15503777959)) (node (lf 3277145) (lf 7231862355198526914592) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 7231871362397781671968) (lf 155653)) (node (lf 123705863938193) (lf 8412670146501176623132) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926090784102505085681668) (lf 954863182198292534) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 1103469879702585366) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 3489988619) (lf 7969876236634862157862) (lf 106507)) (node (lf 32438747504683) (lf 1116998268757737512) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916739) (lf 123151745351738) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 5460866824533992112136) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 116557561364538) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 1116987273641410604) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865737) (lf 8265096213702441074752) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 891813890416492552) (lf 3162371) (lf 3162371))) (node (node (lf 711654513434574986) (lf 7895981168451274506268) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 434205) (lf 1008911876090232884) (lf 434205) (lf 434205)) (node (lf 1144037465621479638) (lf 9150566961834990714964) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3162411) (lf 7305604288900155785236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3408231) (lf 8191237162221244547104) (lf 1204359)) (node (lf 12013838499) (lf 94561490010152) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 9371810780636921724982) (lf 56630687899719) (lf 56630687899719)) (node (lf 15235375275) (lf 134702523744288) (lf 15235375275) (lf 15235375275))) (node (node (lf 6346382602072256233604) (lf 94567328546860) (lf 7969876242132420296752) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1117009263874179112) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1008922871206674490) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 828743704423596040) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 136347495383051) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388643) (lf 1144008871808401452) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570708) (lf 9371972915721065496640) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211529) (lf 5903624713299868942348) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 1026906483658752028) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117047) (lf 116553870311476) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272225) (lf 9150611998930776129622) (lf 15101272225) (lf 15101272225)) (node (lf 3408183) (lf 1071957876316946452) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 891813892295540772) (lf 2483134469)) (node (lf 125905692565667) (lf 3892740136) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477220814650114056) (lf 8043744286519220420662) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 69826438291535) (lf 1103503965637296166) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302667) (lf 116553870114823) (lf 1071975470918910040) (lf 1302667)) (node (lf 3154468903) (lf 819749693805723692) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 1080983764853276730) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114783959) (lf 5903651732698609958920) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805764245) (lf 963886877818667092) (lf 10805764245) (lf 10805764245)) (node (lf 135802505339063) (lf 9150611975841031946284) (lf 135802505339063) (lf 135802505339063)) (node (lf 999920078253801626) (lf 1080981565829988424) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 7969687071156861091852) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 85767007715356) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 1144030862041055284) (lf 106115691323553) (lf 106115691323553)) (node (lf 55531981545509) (lf 1103463281693196296) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162439) (lf 7231871356900223533078) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3441023) (lf 828755801064947750) (lf 188423)) (node (lf 127005875298467) (lf 1144014369366392872) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 9371981917422762115126) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713584) (lf 134706147819630) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187981) (lf 139646432870411) (lf 1187981) (lf 1187981)) (node (lf 8781505959783715651750) (lf 819749695013699628) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804116066455) (lf 963875879145504832) (lf 135804116066455) (lf 135804116066455)) (node (lf 1941725) (lf 7969732104954111623176) (lf 1941725) (lf 1941725))) (node (node (lf 14563942537) (lf 85766739132444) (lf 14563942537) (lf 14563942537)) (node (lf 12953526455) (lf 4832313396) (lf 12953526455) (lf 12953526455)) (node (lf 52232909938767) (lf 1117009263874179148) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293467) (lf 7231916387398939181068) (lf 3293467) (lf 3293467))) (node (node (lf 35736342749213) (lf 8412580074508629049372) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 1080987063388209204) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 1103469879031496716) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490125) (lf 7969714100451206758426) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 828759099197227040) (lf 155659)) (node (lf 15101075617) (lf 9371900838335818137628) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 1026920777309962294) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081637) (lf 134702523662358) (lf 16712081637) (lf 16712081637))) (node (node (lf 1155211) (lf 9328607272) (lf 8781650069469870669862) (lf 1155211)) (node (lf 10994520702000933650442) (lf 117653516124200) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14430134419) (lf 136347495497786) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 6124949611188743929864) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 119852807700491) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 7822284272944942678060) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900403601495457864) (lf 9150539929242110165056) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3252619) (lf 7231979435594699227144) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 8486276978811053899804) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956091) (lf 1116998268757737524) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144036915530088606) (lf 8486529211176512684116) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326251) (lf 828752501322055700) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3162479) (lf 828753601907441700) (lf 1335435)) (node (lf 15235080355) (lf 94562832187432) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 1035927976699035702) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129757540335786) (lf 1103503965234642976) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 774704907278172292) (lf 864785690750451719) (lf 882809992917844030) (lf 774704907278172292)) (node (lf 130304007577741) (lf 1026938369496236072) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237781) (lf 1117009263874179130) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147447) (lf 8191020976244990836744) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 963875882433953856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557072917) (lf 8265096202707324796972) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 9372062987713613070400) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326217) (lf 6493920523659648335884) (lf 3326217) (lf 3326217))) (node (node (lf 720662262378037388) (lf 1144000075715215388) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200551833759) (lf 125351037075508) (lf 140200551833759) (lf 140200551833759)) (node (lf 6778806307) (lf 8486529214475047567450) (lf 6778806307) (lf 6778806307)) (node (lf 3391803) (lf 7969885233938512265236) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 7305766427282834440228) (lf 9463472261)) (node (lf 1026915284114751620) (lf 116553870114856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 9150548930943806783542) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503584176538181550126) (lf 1103512761998884906) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433759) (lf 119852807651339) (lf 7969885257028256448574) (lf 1433759)) (node (lf 7449468967) (lf 94563100688428) (lf 7449468967) (lf 7449468967)) (node (lf 103367511405016791359471638) (lf 1035951066443415610) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577650871) (lf 7969687068957837836296) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805764233) (lf 1008923973335646294) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841255) (lf 100060390408244) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853205) (lf 1035947767908483144) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 7969714092754625363980) (lf 3277077) (lf 3277077))) (node (node (lf 10805829787) (lf 1008892084880883740) (lf 10805829787) (lf 10805829787)) (node (lf 106115624272032) (lf 1035945568885194804) (lf 106115624272032) (lf 106115624272032)) (node (lf 195719848296484) (lf 1103473177297993736) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293511) (lf 7969786155846221561878) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1237127) (lf 85770966892555) (lf 7969786164642314584102) (lf 1237127)) (node (lf 1035927981061849222) (lf 119852807700520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079569) (lf 963875879145439290) (lf 16175079569) (lf 16175079569)) (node (lf 1974511) (lf 1103500669115629636) (lf 1974511) (lf 1974511))) (node (node (lf 1319057) (lf 954863185889493046) (lf 1319057) (lf 1319057)) (node (lf 35737416622121) (lf 8412535047308448284716) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076770979996205891734) (lf 1035933474257174592) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640414) (lf 828753600028393480) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 972865490509791368) (lf 981870486713860124) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 136352328261814) (lf 119852807700532) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658228184424395685918) (lf 1117015860944044108) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277089) (lf 891813890684928012) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808796176) (lf 9371810766343270563868) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 1080989262411497524) (lf 15235375299) (lf 15235375299)) (node (lf 15504007367) (lf 134702523580428) (lf 15504007367) (lf 15504007367)) (node (lf 3473749) (lf 828759098794573850) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 855785095008075808) (lf 548883)) (node (lf 2617548835) (lf 9150566931048665137180) (lf 2617548835) (lf 2617548835)) (node (lf 125357547602052) (lf 864791188845625398) (lf 125357547602052) (lf 125357547602052)) (node (lf 16644882660) (lf 1103503964563554326) (lf 16644882660) (lf 16644882660))) (node (node (lf 1155085) (lf 117656804573224) (lf 972878685991010346) (lf 1155085)) (node (lf 1417261) (lf 116553870311464) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 119852807847994) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 7305541231908302716936) (lf 2023603) (lf 2023603))) (node (node (lf 10182981046450943836164) (lf 123151745237003) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080961229026328720) (lf 8486367059599694495788) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384981) (lf 9371909865326282195008) (lf 14564384981) (lf 14564384981)) (node (lf 3318163) (lf 7969876220142187741192) (lf 3318163) (lf 3318163))) (node (node (lf 2214830107) (lf 85765799706652) (lf 2214830107) (lf 2214830107)) (node (lf 69823350956063) (lf 117653516124212) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457315872) (lf 8265123247394833252438) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244337) (lf 7305658332095684329492) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3375473) (lf 828755800930730020) (lf 1597603)) (node (lf 29139809902627) (lf 981879282806915112) (lf 29139809902627) (lf 29139809902627)) (node (lf 126457193447558) (lf 1116992771199696950) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941677) (lf 1103489671851704356) (lf 1941677) (lf 1941677))) (node (node (lf 253963) (lf 9060171828) (lf 891820490707484740) (lf 253963)) (node (lf 1062946280693907596) (lf 1117012562409111592) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406036) (lf 1026938369496236090) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 6051207670890045292552) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517546408279781031942) (lf 9328754760) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 9371900847131911159852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510733439179) (lf 981901273039798344) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260685) (lf 7305577262904345001996) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489035404) (lf 7822239228152575868956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1144019871287591070) (lf 139646433067060) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15369789635) (lf 9372063002007264231514) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 6125057705276382412822) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 8781532974780047196196) (lf 10000375941)) (node (lf 1368103) (lf 125351036878888) (lf 1368103) (lf 1368103)) (node (lf 119860392116362) (lf 8855419040162426601526) (lf 119860392116362) (lf 119860392116362)) (node (lf 140203907735783) (lf 1103500667773452336) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214731789) (lf 125351036878855) (lf 8191327254005001420868) (lf 2214731789)) (node (lf 12819243183) (lf 1008900880973856812) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415303) (lf 1080989262411497530) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307161176) (lf 828750301493461000) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563860617) (lf 1117010364392734806) (lf 14563860617) (lf 14563860617)) (node (lf 135802505322663) (lf 981884780365135924) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803997) (lf 1117015860944044104) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 6272640659568023879692) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 1116978477548388380) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1008926169741606964) (lf 4765294659) (lf 4765294659)) (node (lf 15906676901) (lf 1103490769484300296) (lf 15906676901) (lf 15906676901)) (node (lf 3490121) (lf 972878684648833046) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40134925950981) (lf 85771235524636) (lf 909828290939273254) (lf 40134925950981)) (node (lf 22542605918217) (lf 136347495383080) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107962512) (lf 1035933474257109050) (lf 16107962512) (lf 16107962512)) (node (lf 16175177905) (lf 1103503967784779846) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812111379) (lf 105562444922938) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 94563100737580) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348821) (lf 963875879145537600) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310388927) (lf 7969741112153366380552) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972878685320413320) (lf 1144000075715117084) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 532539) (lf 131948912001076) (lf 532539) (lf 532539)) (node (lf 123710025195679) (lf 8265105231896812109908) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 7969885229540465754124) (lf 3227943) (lf 3227943))) (node (node (lf 106113677910173) (lf 1035913683047874588) (lf 106113677910173) (lf 106113677910173)) (node (lf 46734143692867) (lf 1117019159478976564) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911015) (lf 1103469879568367636) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 6125057710773940551712) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 7231979448788838760480) (lf 1138821)) (node (lf 6644097059) (lf 9371954881531346681884) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 8265006136212335362102) (lf 1630279) (lf 1630279)) (node (lf 16040960171) (lf 1103500666297057306) (lf 16040960171) (lf 16040960171))) (node (node (lf 81000834017446539126980612) (lf 136348770959400) (lf 972878686393663536) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 981901273039798312) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 136347495530554) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1108019663920054450) (lf 5682263782215928414216) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10537312389) (lf 126452897726522) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 954857684640268332) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 8486511185782886891584) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 8191246156226359771144) (lf 3514795) (lf 3514795))) (node (node (lf 2214830093) (lf 954848888547082268) (lf 2214830093) (lf 2214830093)) (node (lf 96114251527134608588390430) (lf 126450682888244) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025179297) (lf 9150566962934502342742) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473717) (lf 855785094202769428) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 7305703376888051138596) (lf 1409359877)) (node (lf 55528357437477) (lf 1080958476085461032) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 8412670160794827784246) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 134702523793446) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 105557411659787) (lf 972886383511928902) (lf 1187979)) (node (lf 3288719403) (lf 1035953265466703912) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 1144031961552699450) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 7231799291609604079624) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429708439) (lf 116557292929100) (lf 14429708439) (lf 14429708439)) (node (lf 101717107957927) (lf 8486511174787770613804) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 1144030862041055304) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 8781316788803793485836) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 8486322014807327686684) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 1026937269984591924) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 8855473106447699329120) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 7305649325995941199894) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 8781541981979301953572) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 139646432870440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182524098199564) (lf 9371954895824997842998) (lf 182524098199564) (lf 182524098199564)) (node (lf 17114718383) (lf 134703329247300) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 131948911951883) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1116987273641361452) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 1144040757645852730) (lf 118211661586583) (lf 118211661586583)) (node (lf 16711884985) (lf 6125057697579801018376) (lf 16711884985) (lf 16711884985))) (node (node (lf 12416360585) (lf 1117015862219309152) (lf 12416360585) (lf 12416360585)) (node (lf 9076653869361651925142) (lf 1080963973643681844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 1144040757645852744) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 7969741114352389636108) (lf 3162395) (lf 3162395))) (node (node (lf 14966579351) (lf 7822284264148849655836) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 1117012562409111604) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1103512759717183496) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 8191246163922941165590) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760605864921497911300) (lf 963856091224653852) (lf 7231979452087373643814) (lf 79791760605864921497911300)) (node (lf 1333088032240467976) (lf 981890277923356712) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107603027) (lf 5100863546) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 1103512764146368586) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 9328721978) (lf 12013707411) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 1008900880973905964) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769431) (lf 1080969471202000960) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243271870) (lf 7305703361494888349704) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 85232590831888008332066826) (lf 7084324429206577840156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532533) (lf 105558217064500) (lf 532533) (lf 532533)) (node (lf 140202699612375) (lf 8265123246295321624660) (lf 140202699612375) (lf 140202699612375)) (node (lf 3408169) (lf 6125012668180596998164) (lf 3408169) (lf 3408169))) (node (node (lf 10805813393) (lf 1035913683047907356) (lf 10805813393) (lf 10805813393)) (node (lf 55531042054213) (lf 1144050653250650164) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 134702523645972) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342681) (lf 7305649331493499338784) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 7305658338692754096160) (lf 286725)) (node (lf 123708011454621) (lf 8486457122796149047324) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681079912863791333380) (lf 963870381587251254) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175128805) (lf 1103472078725873686) (lf 16175128805) (lf 16175128805))) (node (node (lf 221195) (lf 9328558120) (lf 8191237165519779430438) (lf 221195)) (node (lf 90067113590792198824411146) (lf 1144019866924613672) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 125351037042746) (lf 14295916691) (lf 14295916691)) (node (lf 1666396739890462770) (lf 5682227753418909384712) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 117653516009479) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849709) (lf 1144008871808286764) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 8412670166292385923136) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 972878683709308936) (lf 3187075) (lf 3187075))) (node (node (lf 8043492070650799079562) (lf 8043555121041219354652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 368669) (lf 1026926274868150324) (lf 368669) (lf 368669)) (node (lf 1008928926708973726) (lf 8412724220483030745172) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195179) (lf 828750302298767380) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3424615) (lf 8781532972581023940640) (lf 1335431)) (node (lf 15235063971) (lf 819749693805658152) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 100060658991158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857723248842) (lf 1103489671583268896) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 702640716170477700) (lf 94567060160556) (lf 8191237171017337569328) (lf 702640716170477700)) (node (lf 130303739125925) (lf 1144030862041055272) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510330785989) (lf 1026937269984591930) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523817079) (lf 7231790284410349322248) (lf 8523817079) (lf 8523817079))) (node (node (lf 1237015) (lf 136348770959418) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 963864884029259820) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 8855473088855513284672) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 6051198665889813790732) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 1035913683047710748) (lf 121506840682645) (lf 121506840682645)) (node (lf 140200686117039) (lf 117653516156980) (lf 140200686117039) (lf 140200686117039)) (node (lf 1013431976714764448) (lf 9371972927815693402198) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424567) (lf 7305793440084505690132) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3506547) (lf 972878685588357156) (lf 4630618117)) (node (lf 125905692565637) (lf 105557411659816) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061188665352) (lf 8265105215404137693238) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 13503521126143398363182) (lf 1103512761730449446) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433739) (lf 116553870114827) (lf 7305793463174249873470) (lf 1433739)) (node (lf 4228243499) (lf 94561892728876) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470487) (lf 1117012562409111610) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783927) (lf 6051225685288554807304) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659209) (lf 1008922874092453972) (lf 10134659209) (lf 10134659209)) (node (lf 101717107859607) (lf 9371972904725949218860) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 1117010363385823304) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178773) (lf 828750301761896460) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 954848888547131420) (lf 4228112407) (lf 4228112407)) (node (lf 106115288670369) (lf 981902372551442484) (lf 106115288670369) (lf 106115288670369)) (node (lf 195719848542276) (lf 1103464381204840456) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 7305658333195195957270) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 3473791) (lf 828759099599880230) (lf 319495)) (node (lf 127005875364007) (lf 105557411708968) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 105557948629050) (lf 6375989319) (lf 6375989319)) (node (lf 24696987696) (lf 1103500668712976446) (lf 24696987696) (lf 24696987696))) (node (node (lf 11879456905) (lf 100059450884107) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 819749695282135084) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 981890277923422272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16376496348) (lf 8191093033839028895752) (lf 16376496348) (lf 16376496348))) (node (node (lf 14564139169) (lf 85767007567900) (lf 14564139169) (lf 14564139169)) (node (lf 136902151184567) (lf 5100748852) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 1008926169741606988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178785) (lf 7969786150348663422988) (lf 3178785) (lf 3178785))) (node (node (lf 53328528793629) (lf 8486367050803601473564) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 1117015860944044084) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 1103472078054785036) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375445) (lf 6125057707475405668378) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3408225) (lf 7231916398394055458848) (lf 286731)) (node (lf 123708011454609) (lf 8265105201110486532124) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 1035927976698921014) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355549855972) (lf 1103489670912180246) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1269899) (lf 9060286504) (lf 828759099868315690) (lf 1269899)) (node (lf 11745468587) (lf 125351037042728) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 139646433034298) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 6493884492663606050824) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 119856096297018) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 8043645201829859950636) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449987498056) (lf 9371900858127027437632) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260675) (lf 7305766411889671651336) (lf 3260675) (lf 3260675))) (node (node (lf 1286173) (lf 9150359765465805717532) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 1144019866924613684) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 9150611997831264501844) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 7231862348601457147924) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7231871364596804927524) (lf 1597579)) (node (lf 12013887651) (lf 94563100622888) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1116992771199664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857051963562) (lf 1103512761327796256) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 139275) (lf 1026915282369413164) (lf 891817192172601406) (lf 139275)) (node (lf 130303739076749) (lf 1117010363385823272) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 1144030862041055290) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 8781316786604770230280) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777031044682629126) (lf 1008911878976176192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1387137825643986964) (lf 8412670155297269645356) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558295504352788506) (lf 126450682921032) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 828743704692031500) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084564) (lf 819740897981153308) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 864796144030826654) (lf 126450682921012) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024035) (lf 9371972930014716657754) (lf 6913024035) (lf 6913024035)) (node (lf 3162431) (lf 8191246162823429537812) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 7969849213937586257956) (lf 10000343173)) (node (lf 125355399856260) (lf 117653515960360) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175202411205714526218) (lf 9371909859828724056118) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175194343) (lf 134702523875376) (lf 16175194343) (lf 16175194343))) (node (node (lf 783713206245867654) (lf 119856096297012) (lf 8191327250706466537534) (lf 783713206245867654)) (node (lf 7449600047) (lf 954857684640104492) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748167) (lf 1080987063388209210) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 6051252706886319079432) (lf 2039929) (lf 2039929))) (node (node (lf 12416458903) (lf 1008923973604081750) (lf 12416458903) (lf 12416458903)) (node (lf 105015642841239) (lf 100060658843700) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 1117012562409111624) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 828752500785184780) (lf 3293461) (lf 3293461))) (node (node (lf 10805829783) (lf 1026906483658801180) (lf 10805829783) (lf 10805829783)) (node (lf 106115624206496) (lf 1080981565829988404) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369789637) (lf 1103478674856214536) (lf 15369789637) (lf 15369789637)) (node (lf 3342663) (lf 855785094336987158) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 9060319243) (lf 855785095410728998) (lf 1368199)) (node (lf 1035927981531652230) (lf 123151745237032) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1966304) (lf 981890277923356730) (lf 1966304) (lf 1966304)) (node (lf 16175194289) (lf 1103503967650562116) (lf 16175194289) (lf 16175194289))) (node (node (lf 1450129) (lf 963870384875814966) (lf 1450129) (lf 1450129)) (node (lf 62125695688745) (lf 9371765739143089799212) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061472918) (lf 1116998268757803072) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563640382) (lf 7010510420318724866056) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 972878685320429716) (lf 1008892084880736284) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 3959775259) (lf 123151745237044) (lf 3959775259) (lf 3959775259)) (node (lf 105785658223678075989245982) (lf 1035953265466703948) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195173) (lf 1071957875780075532) (lf 3195173) (lf 3195173))) (node (node (lf 10625756950164884652048) (lf 85767007830044) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 1117018059967332404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007335) (lf 1103489670241091596) (lf 15504007335) (lf 15504007335)) (node (lf 3490133) (lf 855785094605422618) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 882806692772347936) (lf 548899)) (node (lf 2885984291) (lf 8412724189696705167388) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 864791189114060854) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16644964582) (lf 1103469879971020826) (lf 16644964582) (lf 16644964582))) (node (node (lf 42334217805837) (lf 123154362794024) (lf 855785096081817648) (lf 42334217805837)) (node (lf 26941055131685) (lf 125351037075496) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369429) (lf 123151745384506) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859795) (lf 7969624018563054534664) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645083369476) (lf 123154631229498) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8855301943827497320592) (lf 8855301941074556616748) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930391) (lf 8855419045659984740416) (lf 136904298930391) (lf 136904298930391)) (node (lf 3350935) (lf 8191237149027105013768) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 864776894657495068) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 119852807815220) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556769312) (lf 8412697199984778100822) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260721) (lf 8781397857995132813332) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7969759141945038684196) (lf 7158066364012550996100)) (node (lf 55528088969251) (lf 1008900880973791272) (lf 55528088969251) (lf 55528088969251)) (node (lf 126458200121478) (lf 1144014369366573110) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175177957) (lf 1103490771363348516) (lf 16175177957) (lf 16175177957))) (node (node (lf 647199) (lf 3892740107) (lf 972885284000301124) (lf 647199)) (node (lf 1062944631225090188) (lf 1026943867054456872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 1035945568885194810) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798647) (lf 6124994647185017716744) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 116553870278663) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 8412679162496524402732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733373595) (lf 1008922871206674504) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293453) (lf 7453151215494289850380) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 7896026204447548293148) (lf 1302559) (lf 1302559)) (node (lf 9371810785588483047582) (lf 963886874261880884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789603) (lf 8486529217773582450784) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 7453376408669798318116) (lf 11074117765)) (node (lf 30239724216359) (lf 126450682724392) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 9150566945342316298294) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735727) (lf 1103503966308384816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473613) (lf 125351036878859) (lf 7969903275824812474438) (lf 3288473613)) (node (lf 16040468655) (lf 1026915279751774252) (lf 16040468655) (lf 16040468655)) (node (lf 119311441649815) (lf 1117018059967332410) (lf 119311441649815) (lf 119311441649815)) (node (lf 25233924184) (lf 7231844327605877866504) (lf 25233924184) (lf 25233924184))) (node (node (lf 14564139159) (lf 1117010364661170262) (lf 14564139159) (lf 14564139159)) (node (lf 135802505322647) (lf 1008906378532012084) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008927827197329564) (lf 1144037459110920264) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277079) (lf 828753600296828940) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 1144000075715264540) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1026940568519524404) (lf 5033730115) (lf 5033730115)) (node (lf 15369543845) (lf 1103492968507588616) (lf 15369543845) (lf 15369543845)) (node (lf 3162443) (lf 7969849206241004863510) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134926016521) (lf 85765799510027) (lf 972878685722574886) (lf 40134926016521)) (node (lf 26940786663433) (lf 139646432919592) (lf 26940786663433) (lf 26940786663433)) (node (lf 16107962512) (lf 1080969471201902650) (lf 16107962512) (lf 16107962512)) (node (lf 16175177905) (lf 1103512763877933126) (lf 16175177905) (lf 16175177905))) (node (node (lf 1812127763) (lf 4832313351) (lf 1812127763) (lf 1812127763)) (node (lf 35737416572945) (lf 954857684640153644) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106603593) (lf 1008911876090331200) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310257855) (lf 8781397851398063046664) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1269787) (lf 774704901304713244) (lf 1269787) (lf 1269787)) (node (lf 483381) (lf 136347495383092) (lf 483381) (lf 483381)) (node (lf 140202833862871) (lf 8412679184486756958292) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260711) (lf 8191327223218675843084) (lf 3260711) (lf 3260711))) (node (node (lf 123705863954589) (lf 1116978477548503068) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412161093) (lf 1144040757645852724) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 1103472078591655956) (lf 16577781959) (lf 16577781959)) (node (lf 3178841) (lf 6493992592248802672672) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 7305766425083811184672) (lf 1204357)) (node (lf 6644129827) (lf 9371972895929856196636) (lf 6644129827) (lf 6644129827)) (node (lf 47833655337027) (lf 8412580088802280210486) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040878283) (lf 1103472079396962336) (lf 16040878283) (lf 16040878283))) (node (node (lf 95117487743109) (lf 139647037456424) (lf 1071957878195994672) (lf 95117487743109)) (node (lf 11068262641749675245580) (lf 1008922871206674472) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531272257522515988) (lf 139646433067066) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2040053) (lf 5903624711100845686792) (lf 2040053) (lf 2040053))) (node (node (lf 14295474325) (lf 126450682773515) (lf 14295474325) (lf 14295474325)) (node (lf 3691421747) (lf 1008900880974020652) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 9150593972437638709312) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 8191327221019652587528) (lf 3547567) (lf 3547567))) (node (node (lf 1946329101) (lf 963856087936040988) (lf 1946329101) (lf 1946329101)) (node (lf 96114251522628260181950494) (lf 131948912115764) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321377) (lf 8412724221582542372950) (lf 15101321377) (lf 15101321377)) (node (lf 3506485) (lf 882806691967041556) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 7969786163542802956324) (lf 2483101701)) (node (lf 55528894308389) (lf 1116987273641295912) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 8486457137089800208438) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574823) (lf 1103489671985922086) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187975) (lf 9060286516) (lf 999907981276201030) (lf 1187975)) (node (lf 3288719399) (lf 1117018059967332392) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1008926169741606970) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 7305586267904576503816) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 125353386082380) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957911) (lf 8855446056262632734764) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 981902372551442504) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 9371765730346996776988) (lf 6375612447) (lf 6375612447)) (node (lf 4362477601) (lf 1035944469373550644) (lf 4362477601) (lf 4362477601)) (node (lf 1859779) (lf 9371981940512506298464) (lf 1859779) (lf 1859779)) (node (lf 3260741) (lf 7969732112650693017622) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 7969903257133114802212) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 100059450884136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 182524098150412) (lf 8486529194683838267446) (lf 182524098150412) (lf 182524098150412)) (node (lf 1144046262788341934) (lf 134703463465030) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9731940489) (lf 136347495333899) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 1144008871808237612) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068487) (lf 1117024657037197370) (lf 135804653068487) (lf 135804653068487)) (node (lf 1121531563521802424) (lf 828752500516749320) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563844233) (lf 774704900767809564) (lf 14563844233) (lf 14563844233)) (node (lf 9076626847213796245654) (lf 1116992771199516724) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 1144050653250650184) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195163) (lf 828755799320117260) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 7896071240443822080028) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1144034160575987764) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 1103463281961631756) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342667) (lf 828750302701420570) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205152082650513412) (lf 1116978478555529244) (lf 7969849215037097885734) (lf 9740205152082650513412)) (node (lf 1333091880732508168) (lf 1008911876090232872) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6107619411) (lf 116553870278714) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 1103503968992739416) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 5100748811) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 1026915279751823404) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882121) (lf 1116998268757835840) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243140798) (lf 7969786148149640167432) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85232590957989897410068490) (lf 774704902646890524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532525) (lf 954868679756480564) (lf 532525) (lf 532525)) (node (lf 122610245099679) (lf 8412697198885266473044) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424553) (lf 6493947549655459119124) (lf 3424553) (lf 3424553))) (node (node (lf 12953329821) (lf 1116978477548535836) (lf 12953329821) (lf 12953329821)) (node (lf 46734143692805) (lf 864791188308705334) (lf 46734143692805) (lf 46734143692805)) (node (lf 127008828350631) (lf 1103489670777962516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 7969732118148251156512) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 7969741125347505913888) (lf 548869)) (node (lf 12953329809) (lf 8855392004271011168284) (lf 12953329809) (lf 12953329809)) (node (lf 97926681115941660810297348) (lf 981884780365168694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16711999717) (lf 1103473178237517846) (lf 16711999717) (lf 16711999717))) (node (node (lf 352267) (lf 100059182333963) (lf 8781532975879558823974) (lf 352267)) (node (lf 10994466657705893576714) (lf 5100863528) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698602707) (lf 126450682888250) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 5903588682303826657288) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 117653516009483) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607919) (lf 864785691287486508) (lf 132504104607919) (lf 132504104607919)) (node (lf 12691792317210438565960) (lf 8486457142587358347328) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195139) (lf 999900281473581064) (lf 3195139) (lf 3195139))) (node (node (lf 981871590655615114) (lf 8264916049926136627228) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564735) (lf 1035933474257109044) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479582) (lf 9150593983432754987092) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244331) (lf 7231844334202947633172) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3457383) (lf 7969885240535582031904) (lf 1597575)) (node (lf 11476983971) (lf 94561892663336) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 954863182198407222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857723248810) (lf 1103490771094913056) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 774698310208405636) (lf 94561892663307) (lf 7969885249331675054128) (lf 774698310208405636)) (node (lf 97318390243469) (lf 981902372551442472) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 1035944469373550650) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 7305577260705321746440) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832446984211) (lf 139646432919563) (lf 47832446984211) (lf 47832446984211)) (node (lf 100067571941522) (lf 1026915279751970860) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909840411) (lf 9371981922920320254016) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 6124985642184786214924) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 1080949679992504348) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200686117023) (lf 119852807847988) (lf 140200686117023) (lf 140200686117023)) (node (lf 1859683) (lf 9150621006130030886998) (lf 1859683) (lf 1859683)) (node (lf 3473719) (lf 7969876226739257507860) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 999900283352629284) (lf 2483200005)) (node (lf 94569074278532) (lf 4832264232) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061188648968) (lf 8412679167994082541622) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 13503584177088541343790) (lf 1103478677137915946) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1302663) (lf 116557561364532) (lf 7969876249829001691198) (lf 1302663)) (node (lf 7449468971) (lf 864785690750517292) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 1144034160575987770) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 828747002958528520) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416376981) (lf 1026937272333533268) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669479) (lf 100059450884148) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 1144031961552699464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195157) (lf 7231844329804901122060) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 963856087936090140) (lf 6375596055) (lf 6375596055)) (node (lf 869299194036617376) (lf 1008923970718318644) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 195719848542244) (lf 1103466580228128776) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227975) (lf 828759098526138390) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 3506559) (lf 7231916401692590342182) (lf 581639)) (node (lf 819750800901554310) (lf 4832313384) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 105558217064506) (lf 7449731143) (lf 7449731143)) (node (lf 16175194349) (lf 1103490773510832196) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187977) (lf 100064886734902) (lf 1187977) (lf 1187977)) (node (lf 26941189365801) (lf 7896026213243641315372) (lf 26941189365801) (lf 26941189365801)) (node (lf 8191327264458147414166) (lf 1008911876090298432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 8781388844198808289288) (lf 2089087) (lf 2089087))) (node (node (lf 14564139145) (lf 954848888546983964) (lf 14564139145) (lf 14564139145)) (node (lf 16711622839) (lf 116553870164020) (lf 16711622839) (lf 16711622839)) (node (lf 69825364418639) (lf 1117012562409111628) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 855785093665898508) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777233) (lf 8855301932278463594524) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 1144037459110920244) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012120989734) (lf 1103473177566429196) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391829) (lf 6493992588950267789338) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3440993) (lf 7305703374689027883040) (lf 548875)) (node (lf 8265006124671624773776) (lf 8412679153700431380508) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125358554259650) (lf 1080963973643714614) (lf 125358554259650) (lf 125358554259650)) (node (lf 136355549855972) (lf 1103490770423824406) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1400971) (lf 9328721960) (lf 7969786166841337839658) (lf 1400971)) (node (lf 11611234467) (lf 126450682888232) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 116553870311482) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 828739306377019400) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122309) (lf 123151745236999) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607889) (lf 8265006130714777223212) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709622509781) (lf 8043744292016778559552) (lf 123709622509781) (lf 123709622509781)) (node (lf 3285391) (lf 7969849198544423469064) (lf 3285391) (lf 3285391))) (node (node (lf 18143888236565) (lf 9371720694350722990108) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 5100863540) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 9371981933915436531796) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 828753600833699860) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3309935) (lf 7305658340891777351716) (lf 1335443)) (node (lf 15235113123) (lf 954857684640038952) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 1144014369366540342) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974509) (lf 1103478676735262756) (lf 1974509) (lf 1974509))) (node (node (lf 253969) (lf 100059182432267) (lf 972881985465417790) (lf 253969)) (node (lf 792728653582860428) (lf 1008926169741606952) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510330671253) (lf 981902372551442490) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800663) (lf 5682272789415183171592) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777044238822162438) (lf 1116998270033264704) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 8486457131592242069548) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 136347495530568) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 7010429357724455305228) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084556) (lf 7084369465202851627036) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1144019871287656622) (lf 131948912148532) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15504023779) (lf 8855473103149164445786) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 8191327227616722354196) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 7305793448880598712356) (lf 11074084997)) (node (lf 1026915284114751620) (lf 119852807651368) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 8265123229802647207990) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114734831) (lf 1103489672657010736) (lf 17114734831) (lf 17114734831))) (node (node (lf 1187857) (lf 123154362794036) (lf 7969885260326791331908) (lf 1187857)) (node (lf 11879702699) (lf 963864884029063212) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881991) (lf 1117015860944044090) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161176) (lf 6125039683181291503624) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14563942551) (lf 1035945571099918422) (lf 14563942551) (lf 14563942551)) (node (lf 100617327796375) (lf 954863182198259764) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 1144034160575987784) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 7231862344203410636812) (lf 3162391) (lf 3162391))) (node (node (lf 12819112095) (lf 1035913683047759900) (lf 12819112095) (lf 12819112095)) (node (lf 106115221553312) (lf 1117010363385823284) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789605) (lf 134702523547656) (lf 15369789605) (lf 15369789605)) (node (lf 3408201) (lf 882806692101259286) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1630343) (lf 85770967089180) (lf 882806693175001126) (lf 1630343)) (node (lf 8486322024707295297670) (lf 125351036928040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1835152) (lf 1008911876090232890) (lf 1835152) (lf 1835152)) (node (lf 16175194289) (lf 1103512763743715396) (lf 16175194289) (lf 16175194289))) (node (node (lf 1204243) (lf 1008906381418037302) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 864785690750566444) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798001593970114710) (lf 1144019866924679232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563509310) (lf 7231871349203642138632) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 972878684649324680) (lf 1026906483658653724) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638576050203) (lf 125351036928052) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195735) (lf 1117018059967332428) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162407) (lf 7305793435686459179020) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516225552) (lf 954848888547246108) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 1144039658134208564) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 1103490769752735756) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 972878684917268506) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 891813892027105312) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8486511165991677591580) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 7822284278442500816950) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16644964580) (lf 1103472078994309146) (lf 16644964580) (lf 16644964580))) (node (node (lf 80999653353768227677749252) (lf 126452897726504) (lf 882806693846089776) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 136347495530536) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 125351037075514) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 8781280757807751200776) (lf 1859763) (lf 1859763))) (node (node (lf 14295408787) (lf 125351036928007) (lf 14295408787) (lf 14295408787)) (node (lf 1080969475564880016) (lf 9371810775139363586092) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101272279) (lf 9150566950839874437184) (lf 15101272279) (lf 15101272279)) (node (lf 3449251) (lf 8781532959386884407304) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 85766739230748) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705567) (lf 123151745351732) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321437) (lf 8486484176279750525014) (lf 15101321437) (lf 15101321437)) (node (lf 3309873) (lf 7231916391796985692180) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3441009) (lf 828759099465662500) (lf 1089541)) (node (lf 55528894275619) (lf 1026915279751708712) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035945575395639430) (lf 7896161326730020814902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177901) (lf 1103500666968145956) (lf 16175177901) (lf 16175177901))) (node (node (lf 647215) (lf 9328607284) (lf 999906881764573252) (lf 647215)) (node (lf 1062946280693858444) (lf 1035951066443415592) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002017000365523092) (lf 1080981565829988410) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 6493929528659879837704) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 125353386082376) (lf 14429642899) (lf 14429642899)) (node (lf 11437512780695877238806) (lf 9371909854331165917228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 1035944469373550664) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 7969660049559096819724) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 8264961085922410414108) (lf 2214846491) (lf 2214846491)) (node (lf 1144019320927797406) (lf 981901273039798324) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892579) (lf 9150612004428334268512) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 828752501456273430) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 7969885242734605287460) (lf 13221601413)) (node (lf 56628540153895) (lf 131948911951912) (lf 56628540153895) (lf 56628540153895)) (node (lf 182524098199620) (lf 8412724203990356328502) (lf 182524098199620) (lf 182524098199620)) (node (lf 17114718439) (lf 1103512762401538096) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731785) (lf 125353654517812) (lf 8191327255104513048646) (lf 2214731785)) (node (lf 11745452199) (lf 1035922479140732972) (lf 11745452199) (lf 11745452199)) (node (lf 122609976631495) (lf 1144039658134208570) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130777) (lf 7305631303900850290696) (lf 16712130777) (lf 16712130777))) (node (node (lf 10805747849) (lf 1035951068658057312) (lf 10805747849) (lf 10805747849)) (node (lf 7010591510958326464662) (lf 1026920777309929524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1117018059967332424) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 7231871351402665394188) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 864776895194464284) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1035947767908483124) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 1103500665089097736) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195211) (lf 7969876227838769135638) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740061023700435124228) (lf 85771235573788) (lf 999900283486847014) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 105557948629032) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 1116998268757737530) (lf 1728595) (lf 1728595)) (node (lf 1974449) (lf 1103500669518282826) (lf 1974449) (lf 1974449))) (node (node (lf 10134659219) (lf 9060286522) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 963864884029112364) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426882133) (lf 1026926274868248640) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203773386943) (lf 828759097586614280) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 50031738724379) (lf 6715389547731715719196) (lf 50031738724379) (lf 50031738724379)) (node (lf 483373) (lf 139646432919604) (lf 483373) (lf 483373)) (node (lf 123710025162911) (lf 9150548947436481200212) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309863) (lf 7231799298206673846292) (lf 3309863) (lf 3309863))) (node (node (lf 12953329823) (lf 1144000075715379228) (lf 12953329823) (lf 12953329823)) (node (lf 55530505183301) (lf 1117024657037197364) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781927) (lf 1103473178103300116) (lf 16577781927) (lf 16577781927)) (node (lf 3227993) (lf 828752502127362080) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 7969849211738563002400) (lf 1335429)) (node (lf 11208532131) (lf 9371981903129110954012) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 8486367065097252634678) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040878251) (lf 1103473178908606496) (lf 16040878251) (lf 16040878251))) (node (node (lf 95118293082253) (lf 139646432772107) (lf 7969849220534656024624) (lf 95118293082253)) (node (lf 97318390292645) (lf 1026937269984591912) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 963886874261880890) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007269) (lf 6124985639985762959368) (lf 2007269) (lf 2007269))) (node (node (lf 14295408773) (lf 126453166161978) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 1035922479140896812) (lf 3959857203) (lf 3959857203)) (node (lf 16711885013) (lf 9371954901322555981888) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 5534689831825006821388) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397525) (lf 981870486713958428) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691372719) (lf 136347495497780) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305049) (lf 9150593984532266614870) (lf 15101305049) (lf 15101305049)) (node (lf 3522869) (lf 891813891221798932) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 855785095276511268) (lf 4630585349)) (node (lf 55528894341157) (lf 1144008871808172072) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 9150539923744552026166) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574799) (lf 1103490771497566246) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302673) (lf 4832264203) (lf 1071965575314260038) (lf 1302673)) (node (lf 4228259887) (lf 1144039658134208552) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 1026940568519524410) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130743) (lf 7969669054559328321544) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985488019) (lf 963886877550231636) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 9150593961442522431532) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867210) (lf 1008923970718318664) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 7231817308207136849932) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 864776894657544220) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 1080980466318344244) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 9372063005305799114848) (lf 1859747) (lf 1859747)) (node (lf 3293509) (lf 6494001593950499291158) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3383707) (lf 8191327236412815376420) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 864791188308672552) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 9371972910223507357750) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 134704671424600) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 136348770959412) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 819749694074175532) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 105558217130048) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007277) (lf 7231862342004387381256) (lf 2007277) (lf 2007277))) (node (node (lf 14564139157) (lf 85765396955164) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651826838) (lf 1144014369366392884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701903) (lf 1008922871206674508) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244315) (lf 7969759128750899150860) (lf 3244315) (lf 3244315))) (node (node (lf 8191210140627843104918) (lf 8043645193033766928412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 1026943867054456884) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1103464381473275916) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 7231844337501482516506) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205152083120300038) (lf 94567328481320) (lf 8191210143922015158310) (lf 9740205152083120300038)) (node (lf 1333091880732491784) (lf 1026926274868150312) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14430150867) (lf 117653516124218) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 1103512765085892696) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 9328754746) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 1035922479140782124) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287332425) (lf 1144019866924712000) (lf 53332287332425) (lf 53332287332425)) (node (lf 140203706269886) (lf 855785093397463048) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 120407194837147) (lf 774704902915325980) (lf 120407194837147) (lf 120407194837147)) (node (lf 532509) (lf 963875879145439284) (lf 532509) (lf 532509)) (node (lf 140202699612319) (lf 8486484175180238897236) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457321) (lf 828747003763834900) (lf 3457321) (lf 3457321))) (node (node (lf 15100813469) (lf 7896161312436369653788) (lf 15100813469) (lf 15100813469)) (node (lf 55531042086981) (lf 100060390441014) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 1103490770289606676) (lf 135805726941383) (lf 135805726941383)) (node (lf 3391835) (lf 6494001599448057430048) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p36668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e639f80b88103009400f80808edf1dbc04d522d935a0e3c4df521b85aa486a3a5c82d0e951d4e0fe83ce8e7b018405c80610e7a211c3a9922d025549661dd81eaa4af17cc1345255810e474a929c0cd01c203a40d952518f861c828fbc06d23ed493e1eb844ea35f46bc05c51878586461a926c0ed2491492e3e287d790b21f5a924c08f059e0332923c30d019946c605c91b1025949161a883b6a48703b4920c06d05a2033291fc0ed019948f61988776a4770cc48e95239819e033291bc32f076d48ce91980b8a46b038c15b52338e7a1c9403d52318b1a11ba3a1c743017148be030812ca45b0cbc133470b80c21c2a39cc739017148ae33b847484a3094412d47b18f6202e2420c85b10821a1252ec38b14b948a60308273007a01da913c7250f25489606b8275057a1dda8e1c3bb060146560da80bf01961ba4324839b0cbe0ee418b477780c2470c404877704b200440029194a38701843948757238546be8d7825e8f631cfc41687b0a44719dc189522185a6479a90fd1b30ebd467600b80b9233a1c1a3c4c8090f11487611082b28f9b1ed43e6521b8cda0c5a90cc37513811dbe3b780b8a42f015415192158442091a39dc73b0171484e8ea81eaa423087c8d2520f80c2034404b8079241b1c94398520b81ea04aa142c36f050948265d083751919481e663837517b9481623e85590a55480e2ac8db8a40311ec24d51ff810e0a128fec37b16c547ee3bf88508f57216c3d551f980c2035c0dc81eb025646cc3b447358f12202439a51f78bf210d28fac677062d47ce2fc90fea3e30b44133477f90761dfa8f7c7ff0a551c6e38d87eca3db44e42c9512b90c21ffe42d87fe909b213c42647418e8202e23f3c85b0fcd1e0e3c1912b05f547ae10283cca3d31abc2ae86eea3cf07541db485d90be21748b447478e8e216439151e592ea478e1ba8978a3c3019439f87750172190c1304785817246743c251df90ae1e0a8eec37515b9476e2cc84eaa3b3077406651d7842e177c1304773908e1dca8eac7690e4b211c39251d180ca09d48e851d380c602e48d88132a3731e148dc82fca3a300ec03b472f90b21cba8c5c685231620528e7c8590f0946be8d78772a39b08141e751c780ca471a8d5c1b7032202e404c876f8e72215c396471581aa0a6c17e47138f9a02e438a87428e0b1dbc3bb87050e261c843e591aa8f8f1cf405c470b81721ce439e87050e161c843e391aba35601ea8e5c8470f8d47263bb88090f95471e10b825aa38b0f5c263842ca38701dc001812aa383013c88651ada35a02e28dfc0eb019946f604b82fb23771cbc8dcc8590f2146de04880cca36b46c405c470f8e1e02e28d9c8470ea546c63a991af908e1cf2387c70f0e7d46b63a082ff0f2f1c4c3cb51ab800e109a3a7c8570e9d46a6031803d01ae469e03b91838172460c39051a585ba01b419f82668ec320b43b04755809643f2387c70f0eaa04aa8c8d1910edd468e0df812aa343215c3b7475d90b21d723e1c8570f85467e05c875d233b216439d519b8eca07b28ccc0db03d602e48c18764830f02340c351978eaa20b43ba5195825601dc8c9c74f2323215c390518f8ece463642c8746a317217c41f51898e261dda128c77701721c4c3a042498492007c128418b811a062a8c3c21704b1062e07f818aa30b0bec05c878f2307215c39c5181817e03041db517f80da0b7410f82669073219433187198e3220e28bec0ed06251c5e367884d0e2e20dc330517b8d4a1c7c3765179804200cc123517780a243f28bac08d031543c635290f087631a9436843af8762032c1d751738ca61bea3d4c6cb06c604f4191835a8e3b1c743d451718d42144436e516f845208ac34d516d893a45ae3f686d30e371c6c429471f8e3e21728b4c6a50ddd459e425879990b61e6238fc71f10921b4a8b2c6b3084613228b1c6bf0d3a0d9436e516195fa0dd456a515f8d4a1b4a8aed11f0069456e11080550495456635886ee8f43217c3d051578b221f9c42d880ca2ab04740d651538d4211fc2898553023a12ca8a8c37b15a9453e23d849ca29b0c7412b83329087210c34247e9909e1fa28a5c6b90df5452602c824a8ffb1ff442f8848a28f1c5c3d28334a28b13243f287ef90be1fba187c3cd060f0c3c18380cca2870b6414851418dd6198489fc85d10be20ca89ec6cf2277164489cc84d109e203a89bc6b1071e0cca89ac4f5226711e424d5131803a00c42084f719ee20a6c851512f89be135c084512d87c6114a895c8570f1d44a60ed84df0b091eb642b87ac886301bc21986c70861449e3e49125905a1d52891c06f086644862f585f50d35447e11182250d3544760378430a2371ae435e8582a23303f4248511783a21612401c8571005445634e86b90db9444e2ce8474a223032c107510f80d20394040510d80d20202885c0e9078a0c5a884c6b90d821832276c2d50cb9114e048845289cf13b434884e6a20f168437251058b2e1b92881c0bf0b0d440604883dd08a543fe03783db086543f603480e7010143ee0e8859d0b0d43e60348432a1ef089c14850f58da2171c879c84b102f216c40b50f18da21bb442490ef90be2172876c107030943ae28286d4a1d31aac36950e78906121401a50e5844e0b5c13750e38ab2438623e8528a1bf13e486d50dd84ae09e286dc4230881) (ReplayFast.packedGroup 6 0x14b623d852ca3cf0b648f3534380ca1f2c8e5918926831f1c006825aa67f02242318738a67b022c06f80cca6770074123533987b64472965c1eb2596025a99bc05701494cd602c824ca5c703ac9715333884e494403d533183a246fa41dc04100c6034c997883b0e9e1cb2997c197012d4cb634f824ca65716dc312532981aa1154022809a8edf035422a80450edd4c9e2a881b2a64b00fc21d842724a201e2991d323214e10fc8505323887610f485153218096029298fc1d301fe060a98ec53921d94c6e2db929ea6331b0c37d5317812e4b2c0f6531581ca4c4e028910ca6230714198812aa61f1754209530d890e15242b7853e833f03e40e5819f03054c2e1ed930989be4472962c63125894c1e0c18187020e14fa8dcc295042a46e2982c59f0dc949ce2df92728bff17ec2ff869aa6071a843725301811606c297fc5530dc94bf636286f8a5f70f9c1f2869a8f0b021c162836f0f094be60d380a4a5ef201c2b552f585a60efc8fa52f3842648a48c88258a3eb03b48fa52f180d6076406652ef8d8615d437e520d80f2483404c52ed877e0eb28cdc74f23354bae0ec82d3077e0d041d652e98c5e4b9e3278628a4c30b54930525d80d64972972c67708e119d633a86e4a5c7167410752e183ba0eb20bcc36f038205e296fc63705694b7616981dd247d4b6e0ee9276a5b3197496bc5b70c554b561e98424a5a718cc15a52d181ee0502967c1d900d649da966c1ed01324b2e3978766a5930d541a6869aa58f137c21a52c58b6218aa961c09702224b063a48730a57f465c12f52bd8c5e18aa95dc6f7253d4ae63ad817aa49f1c943a491b3249e01e239ac0db032e010439a52b78cbe184239ac2970e694ad601c8076a56704b48cb8260a5634abc06f8470a55f19c437252ad81c606a405252ab865e0daa954c03308254a9e34e86e4a54b04b43a78744a547131c09952a18e72466a94fc2e10cb94a7624c8112a5371bdc1db521f825a487c0bd5291a5220eb294cc6f7075d4a5e0128246a52b085c8d08259065e0eb2156c2ad0dc94a4e88f824ea5230b8437c528f8d861be2946c633056146e615d91b9050d4a2e37b82e107694a261dc836aa50f0ee41d651c9812e472439852858e4a01fa941c0e3014d49961ed84148e6b025c39a82868f07021c14a82150f05493e08984f5025948be0d386e4a44b0f841ef869aa41f015415680a6a3c301dc8c991a2a3af1b0c2ba86f8a3931c9403b51c5902216428e1c0eb08dd46f623d91af87ea126a1afc37502210d5e1ab869306bd46ae8e484268e7b01b439e519588d246521cec1c907391e0e15d8782a353020c8de476f81061dba128c06504a1217e03291ae90b70b2c8f0485981a646aa382c0670e09215e0dc91a8850b021c142484f857e470a423c089249d211603391d6908711848e2483f8106483a41dc1b924c920c6037923e905f06e4917482d83724892415c059048d01ee030807a80ef018403b407d80c201f203cc06100f101fe030807e82f302140bc425980ca096204dc08301350a1e043828682f702140bd417d810a05f2214c0670851109e0338426812f020c04b444d81121132212c067084910b6033842c8857019c215425d80ca0972130c06504c1096e032825a84bf019412f413380c604ca096c063025904be031812e8263018c098412b80c604aa225c0890895026604180988517021c145444f8112113a144c0870511209642788429033213c41247f3909e1fca3d2c84f0f491df6427877c9027213c40c47df90b61f7a384c8470e111fde42387f68e93211c3a4473990ae1ce2381c8570e051f5642b882a8f6f215c3ea479f8f6e1e7a3c0c7b70f01204640988108fdb204c3f647e390261f8a3e9c8130fa5209e41d88268fc320ec3f047d190761f4240dc83b10351c4642f87109043217c41047b58f6a20c2405c7b510151fee3da87fa8f831ed43e04809901220ba403c82d100d1fe641687f88ed720b43b5470790b21c1a3ddc8590f751db642c876c8d0b21143424711907e1a1200bc711002d1c3638680168e131c2400b47078e0e005a381c703002d484e06b806124250e661b781c1058a0e62940c061036e036413a803b031e484a8c3c065230d468e07a8063234549d60db9274a3e301b48f851718d7a45c28a1c08f228549fe0738474a22703ac88940ab811602aa053c08b014d099e036826684df01b4137426b80da09aa134c06d04d109b6036826c8523023c14850f7811e43da259c6a1096510ce0378432828301ac0a040a581160292051c08b014502a604580a88bb31a7c2ec44b98d4212e225ac6a1096912c635084b0896f1a8425b46dd8d3a1b72876c08d21d906160468184830702340c14189811a062221ac06f086949f61f1911ca4f7013c887527981ce4702872c06d21c949de17080cc8f071e0c1435213a42601da93ac08501e6063c0bc52738b7a00d28e8c0d923a1482e15f80db07760bea3d8c1c100ca0cc490545638b3a445a1cec5650ac61ec41ce52718b4611d221bc06f086d49be2c38589090e1512936c633056549ae32786fea4d303ac23847b390121eca3eec7b50fb91d6e42b875aa4cf020c06a829b0086025a932c0f10255498e04681d7247d49863368312a4bf0b7c92bc06d24ad49760e680cca4b7087c12647858f0a0a2a39fc58d03dd)) (q (ReplayFast.packedGroup 6 0x2da42ae88251166264c1c28ac5274a0f24185939516e620cc31e93b6a74b264c1c28ac50aba0e1c8f4886510ce1c644089395079e07842c984f916c54e56172830b16e6488631e8662916715740fe83cb070e47a443388111165209643786bd16d215742ee83690d764e6c35f86b90d461a1c37293ad158a0e144c981fd07960f3c91081ac8bbb1aec437939b0d7e1af435c86a30d0e4ebc2ee837d06fe0dec562899316d22d1c1c7882516da15748f4886710224eb437288b38aa6246c5b3482590de17741bd837f13260df456286b9275e1aec9cd86a30d0e15440ff891f0dca155c9d645dd8d7221bc9d78b610bba22cc63745dd87022bbc1c189bf0d7e2ff418e86bd18d61aec9cd86a30d0e15742ee86eb10ce20449ca86e50c6e4e9463a45dd8d7a31ac2ae86a30d1e1a1c31d863d18ea18dc31286e50892154c2a68c6918da11e427990e310021fcc2ee8824a72b154c634891b89e61642459c86f16c20e045778383137e1ae49d786bb27361a1c2a886e50c6e4eca437c6bd0d721a8c085891b10de22cc9d7939527620e0c1bd89bf18d631d408e863d18d24ee49da8c6ea7734e7c2ae87e5276f43bc37553b592361ae443788b3275e4e549d8837b276731d431e8383137e1a8c0ff891f0aae45029d8d3950d7221bc45993af1236042c35f86bd0d461a1c5b48b4716e62d841c7863d06fa0dfc3768ac51326218408e87e716ce4e7c23c8b6d093e1544372863916ca0ffc5b753958d7221bc45993af02161afc35e868727622da45a38b61071e0df41bf8ac5132618dc08e86e516ce15449ca8b6ca7631ae443788b3275e246c08586bf0d7a1a8c343838307020dec4df8aef17fa31ac08e8637063a31a437284790a9a15446368c6f0ab24e7c27987e521de1fbc38886eb0bbb177426453af98f20dec5bb53a396ee0e04582511b96da0e0457d48b3916607f41b483cb0d7e1ae41e782d3076e076405f811b0dae44340b848b386d221bc48d810b0d7a1ae4351868711660e0c1c089c713aa25e49d489cb0aba4e8c4e2851f138213e49d289d10c6e1b942a5911b21814ea61b493a891670da4437810b0d7a1ae45bb8b6913260e1456288b316ce4e8c5b693a984160f3c9c0c309061611c2459c86f0d7a2da435c8b77116e22cc1b4891b0d461a1c28f938116da15749d486e5275b18dc9d28b72a7531af45b486b916ee2db42ae854b095e446c5b2908b16de2d8c27c83f721a5422e305846c90df246c35f86bd0d721a8c347837906ea0ddc9d483692116047428f8975135621cc4ce899110de0e541909381134215748f488610ffe4eb4371854b133e11f48718841089216a44d186250c1618ec8a089a6a75b1a1c20c53818416153c9c0508b92364ea41b4837706ea0de408586bf0d7a1ae48458975135626744c8899b072a4e544d0852104160f2c1e782d306120edc0ec93ab82e24a7e026910ca117246c9d4836906ee0dd408586bf0d7a1ae435181fd07960f3c1c382d305ca0edc0ee891f253e0c2c9d7908b169e2d7c9ca8b50a1171ae435e837506ee0e1c845929f95a62b3c566939515b9422e17282d3070e1afc35e86b90d761a8c185929f04da422c5e893ad1799422e35193af2756422a9d7cbe717c64eb631e88390dd94eae9ca939f17f24df43f5508b97862ee45df8a4b0aba422a9d4c37706ea0de41b9810b0d7e1af435c86a30d0e2b1c5a48995171a2dfc1ca811d16fa4e545c185210aa207fc37285a50c6e155c9d3cb89274b18f48a053a3a72a13cc2ae939f070e1f9c1e5880d03c2164a9d0c5a90b8d4e7e23c84f30939422e12b863d21154e764108814a72b11e49ca4bf58b52205c2e3491b8d7e1af435c86bb17ea246a9cbc81110cd2fd61ba837906e6042c5c38bf5179626945ac836903fa04741ca83cb079e2ef41698479076e077448f8be1272b13cc8f4849d139f1fa4431491f8a4215442d2491b8d762dc41c1837b139e31cc1b4891b0d761af465a86b919b6042c35181fd023a0f2c653838708f212743f587e50fc243bc9cb86ee92371aec48d891f09e24e545b88ccb07060dec4e78c7303fa15441b49380a7371afc35c8b7107060e041bd89cf15fe31cc9ccc1fd06d20f2c1e782d306120edc0ea81d9035605a4050910ca72f1af465a86b919b61a442ab85650aba330466585490a7e11246438c9907ea115a9cad39719b2140427d8ca7196a454c9ca539789e21af465a84f3194e4e5c08e9394a72f1a442598553272b2dc41c189cea727153c37253918a9e12c29c7c4870a814e3607c8182a717120425853898a364de29c3c3690db94e161f18432a70718dc30853818b4a4dfe1e792dd0795106631986e4881f103c0108418a6fb1c64332537b80ae0f7420853798a96120425953779096457a9bac7e7102e171433f849aa6e711e43f3849aa6e31a7c372536f890212da9b6c13d0d9613ba9b5c47f09694da62ab86eaa6cf11fc25953658d9604f41ad53638b6218929b0c20507954d7e3f3855d26bb20342c8535b8d9604f428984e8a6b30b641d9535790961b4a9aac5b50b6600d29a9c1e10b294d46240853ea48f0c14923534f8caa4d12101c655019907d610181f501994d3608e84b28c331864372534b86160f3248ec15f0359236646c837512394d26044808308b54d1e9028801109a1b4a9a2c46b0199) (q (ReplayFast.packedGroup 6 0x514e10994518596096aa27c021004e00b401990e7096951362db862ca89717e49eb524585ba4912a24c6c50df5511e16080d50f8d511629c9174a88745bc13354418a4e05f2a1fc1bf01ea04caa1ec3eb0d3550ee05e80bb07ba016c01a54398a7644b2a1bc2c304c150d60e28132a43f06fc07a818f243d4b9e9738644a8670dec5b95431835e4c9c07c9174a7e3143c9f2887702864fc2a17c06b00d2082c0b5542d80da09a401580cca857212c40b85c4a853194ca13c6c10df1509623f94238d961a6aa10c4830825507609e86cb2839507e36283a30df95076243853f270a13ba8b3c3f70b8919f633e881b0b8e19e434086d122ce0cb233ec79b10a20cb433e86d0a83712042ce85a30a82067c9bc5419839e4ea2a0bc4ff282b0fec9ba5413906a1992a08c1af035a014c053540f8fc62072a06c5b1051a189aa05c6cb09c950262ad8528a80f14749bc540580ae02aa96bc091011e4b5aa01d0b91e1210ec85f53ff8122023c96293fea8033bac837843b20e14ffe451892f0c2122de085832c9153147c36e48a3914622dc45453fd84160f2a8b9c6c122e53d7614d8f5ca7f708ec2e553f9812202342a68542a7ef49841e753f58cd611d29f9c3270d35228e1bb88a2a7e311fc2ba86c309d14fbe10583cea7db43bc37648ef8c5e23ba342c68522db1fb424d4f858c6a1b927bfcf851efe06447964f7d8a9245b27bccf7d04e23de2451c37511454df6368937d10a14fae045801b011e00ac12682b4a7d3022c04782b3055e18e4494492f8116023c185892ea7cf1b8c1595147811602348a348b7870222da9f2c54f0a1e4d9a9f0c46327bb1924973c8090e8145b6048808d0ae2150a8a3c551040a06ba849c091011a152c2408544a1231b8c0d74fef803600ac12345e98bd21a6a7f6c08b0036023c01586e5265a0ad2497c637056524b640d85c49253006c015824c921b215436848f3890e15ec2a348ef8122023c97348b18d5622c2475c20b10ed237e8a3886291a3215419a48b1866a1b4c42ac71d10a921de2ba85a490e722c443b837906ea21ca458c8770052030c0a093e111e6237c475890d11be00a4061814122a621dc062808b011a0eb40fe88ef035606bc085854d11a20dd445848d18122023c19086ab06ea231c46888cd08f6140424e87e50e22169c31548eb91d624960fe83ca921b022c04686e3035e050c0d848eb921a454c047808d11de23ac848836d1fd923be045808d0aa207fc0d748eb91de1404494838911d523be496838911dd2436047808d1fde424c1b790ae91e7022c046814d11cf051c0d548df8052030c9f0814110ee237c0fe814d27c60dcc49748df8052030c9f08141011602340d5814727c60dd446f48778052030c0a093dd10ee4f84479814711ce4f8c49248e7a7ba21dc01480c311e6050c085814122a6240c473808b011a1aac0d7854d0aa2243448a847b0a0245b2479d3dd10ee022c04681ab03fa23cc1bd88b6a7c71af436e53e1811602340a4814f03554f7e35e85190db94f761c188b69e9706547a5519385ae089c1344a9fa32604aa549c057014d2a2654f8a9307ee2a229edc6790cfe1322116c22d045e1a6a9ecc08705761d029ebc21f04d14f5622f83d7085a492c22753d38b3616229e8c06504261c0a9e7c46307ae177c21653cd81ea46c29e5c08908c21ce29e4c0d501b63a1a9e3c1d503054f1635686eca78703a49e0c1cf01994efe33b83c506214ef607493bb83a203329dcc2cf27670a7c879c2210521217642e8848927b172c87986d0926f01ac9d94931926e24c41fd893c926f0ffc1fa8936a76f1c64428512ba25614aa9dac4530c594ece03784e69f2b0af41608f948bf7133c1f386f90bf610ca9d8c52708954ebe3da878aa75b0b741d6529d80924a729d4c08f05b203329d3c2dd04cd1d1e21f84990e8e01e29d2c0f101ea3c823a3c747022546c603191b0a73701742ea824ca733017401a53958b724dfe364869aa36b0aec10a8295050d25e604082689237074c07f8140914b133c21a486f837246d4098486583aa0b641d645dd85560c6607080a686230c640608310834b0f2c0d286e48b271ae435f886f0bba0de41ba83770b2621944bc89a127322b4a432c37706ea0de41b98687132a2b1c5c188258aa210622c9c6b90d7e21bc2ee837306f20dd41bb88250d7a1aec35186870b262e1c5bf899516922b1c2ae839523d2219c40888650dca18dc9d348658aa6246c5be459386ee0dd41bc83690b264e544ba459386d20dcc1bc837506ee20949cc89a5133a26442ae839523d221944338719102222941e781e10b2613e44cb48a585ca0c2c91089a6904b2e3456e93991355177643786bf0d7217749bf83830702229441289d527322c129bfc6b90d7e21bc2ee897916ee20945b6497986d21484105816d07960f3c0ec82d3076d22962ee886f0d7e1ae41c188a527324ea44e548a587020e0c1b488a51152446c4bc820b26fe247a459d2dd079d20962ee836910de1afc35c882507060e044598979272b07f41e583cf05a60edc05f81d503b206ac0b4804b014d22ce41283830bba0da435d886f27361afc35e86b92732271c2ae88b3079e0f240f0838723d2219c408859309f22702459c9ad06160c0c4e8896104da18f412b84ed20f120962ee83690d7621bc9cd86bd0d46) (ReplayFast.packedGroup 6 0x225421d843d1dd2251a44ac95300de01b444a9089087e3e648404895817a01bc03588951c1e251a44ac93b00de22547288fae912b254c13a821b12763f4444a8557126e3a340378fd91f5522562ab8937017a01bc23a88951f2639c49574f938aae24dc44a80bd08ea10ec77492ae9297036413a82bd0e7246c4390800300ed23b63908076912b10f4476843d00de01b403584bf09f23f2444a8fc491db01bc036894b11da163c7c9815920093f464a9806f1276086c2ab893700da01ac7e890bb1fa641d484d90d1898e09d44494fd180de086c2ab893700da01ac21e8fd120e25184746c4bf1125254e037806b00d2254c7818f051b9e10e478094711d1a51924a9d4650436254c2ab8fd982b216927cccf151f5d254e0348fd891db02f423a894b0cbe14144a9836711d924ee034893b1f323f666e18fae9f3324ec7cc843b28f63eba7ccc0c900de01ac0348f9f02d60f148fa493b817a01bc035806912763f647818f051b9e10e433a8f011f3211d27ecc0bd00de01ac034867708ea3f6485d8e5d087e3e648594fd980d601a421d843d1dd242d47ccd4711d1b441c0b8493b8436155c05e81590b4a48aa44bce71087e399a10dc21b28ca24ec44b8e8d087610f47cc8fd8a04f02f49724f999f32165c8694fd9912e3a3449d8ef49e2f085c1284ef5887610f47d78ee99e2a39aa74fc2c3238d3a3644b893b00de3a7ca32821b1d1a167481380d71ce201b48448597291e0094774922920ae20aca3593349dd301ac0378fd90b3a409c0dc80d700da422406480c700be009c39087270ed607bc1dc91f5214e0af441683bb065e432c1da928b0ae2436499f845321a93b5613992f29d3f225c21f9465043624ec74685971d2e01bc74f8e67255d3a7e78a92ae9d2f02f42384e8d817a01bc86b8e73087e43447cc89469d1721741d848978436519449d8e9f00d601a42ce817128ca086c49d8e9f291e527c05e84710b2e01bc0348ed5112e5264a4e8e9308723a4244bc0bd08e201bc0368069004e00640128f15082652747498e8b0cee19aca4086051d1a3a5c44b8e889dab527c05e84710cbe1674037806d00d601a402f8027003200940418ed51de23ad476784390cee19ac26081b901a63bbc7748ef50826520416084670c163b6c437829b065e4a248d64ed5a93e02f42388ed51e2a51c48824ed58b3a01bc03486770cd63b5498e8f110bbe3c5a98ec06f00d210e498e8efa9dab167403780690cee19ac76a8ef908723bea76ac093010601bc035806900be0af49e4931d1e223aec76a8f17098206e423391b12922004c216531d80d2024c9e4806f00d6009421c80451d7a3b5c0dc931d262e0a4c14d882b1dc14c76063806f00d2008c00c818d0322048c764931d2721527e05e84710b2e01a46eb92aea93b0064941949b8c6e1b92a4cc06f00d2375c6e984391ba1525e1389458a92706e40f750c98fa2111a852c6570df53c5601380190d421a7c20a4e9f80de01a478e8f1b08723c5474f8f99804e006425784109d3f01a46ec8fae928f4abc238493ba8ca086c0348e9f0b32057c7834931926224ec1fb89469d3f519410d8f991d3d3ebe3728fad817a3ea633884709f3310ec03785991f313a7ea32821b0b323a7a7ccc15f21793a7e28e8e9e9d5b432497a90a49d3f255c0af90b692af009c00c8410843701a4037821b1f5a01ac4ab948f043601a40378ea700da3e4c05e84750cee22547cc421b8436519244ac2751129086e10d843b087a3a7c7d78fa9004e0064755c51d08213a7e034806b12af16642ce816a8437523c0348eab2926255c10d8ea292af01ac034859d0a2e05aa10dc4bb00d201b474f806f00d64fd47508ead1d3a177c0b289570d8e180c34a84ea8433086c10c8710a92b1b3c3888848a92701a4755806b1d323a8ca4794931d3a059475484c10b3a252aa49c0691d5601ac0f08f9582d61664a324ea180d601a474c81b9017a11d40368e9f00de3a9c02f867727ea3a847568f9501b6119c2ef9491085a003c00991b0a9231f248e591250f8e002c096548f8b1a5192a46c6950d1e13aaa45c7d310a5522630b86150b5e1762a43c0c9017a19cc30b8639062521660428858a90b1f5c3b85483859248f2a40c5d5266951fea3f827304ee19dc835547fa06209d433b903ca8fb44ec36a547b804e0064350869f082a37f2a2ecf2303723c7a960c5d528b93f860cb92c09e833d047f081951e913d060cb818f1e811c6e36a871b226951e635286eaa8ef0cc4164886e8e271c4c21651eda3da1b52a3ac4a30a4551ce1eb844aa79b177c3244e9b837e4f32743c54b0dc93a167428e9d1d06064474d4e859d0a3a1c0ca8ec29d0b065c0c78e84a8e3009c00c85d18ba2104a960c0992582044aa37c2cb057a3c243368ef6a66700540029332a8db16a42e2516588f245924a8c30b079d23de1ba88f691db254430488eca8d718e4372494f863a253a7d9c4c11f654c961e99324a05f40bc13b9068a8d309c41398efca8cf489c17e494f8b524e8435a918a912f177c138889691db253c47682571125519605e846ea38b1bbc8e288669223153437248cf92220dd4467546384ea09cc81b546180de01a4781945f84ea4262a2ec019004a0932a2dd41726b94fd605e93f4a8b30af412847058e0a096aa2bc54d036551561e984390849)))) (q (q (ReplayFast.packedGroup 6 0x173405e805f12ae3a4c74e84750cee02f471f84751c9e4aba74ec0d701e2032401380190b1a166428e8e9d082206e40788ea923661da40f681ef032e0ee48fa8f629d3b16340dc80d7017a006471f8e9d1d5308649888eac9c7f3c5471f49578372035c051843b043621ec078806d28ca166428e89571d5208647218e3f21093aa62c680d7017a006474ed1b30ed207b40c680a492af21ec2cc858d0372086c07880a300da255c7ab9085032e466c10c4e938372035c07891d104ea0af439087250e9e46844178423083e4d026e5c09706fa07aa43dc21b021601ac034887b02d524ae0cb818f1e8521eea3285a101463bd410d8e93014613040858dcb28ca1674a1781ff126e24ac1bf887a9b97042c6e54e938436042c035806902d6028c10d80bd08de03c406380bd00d2008c00c858d0b3a24dc78e81c708ca131c10c875903fe202c43d85690a4a06147658195014a3a52226c7d7089938fea3880bd08de3a743724953855221f6982847490f33aac23745cd90f202f42e680690436042c035816e8433071c263812c814702f405182190b9b168c2374219843601ac10c8069021605ba10cc87d0432173410d493fa202225e9bc84108b9b042c05e8027003251c42388411082619ac9bc85cd2202189243ec165014521b614d80968433028c49f80bd1f5208621f8c3fb09ea433a10cc06f02ca225c05e910708dd028e49f821b00de086480b80a3201e0fc443682ab017a0064052806f1c4e1b942a8846e90db02f400c80a687e301bc0358fb101e201b4802803b00be009c00c8f4901060344436887d0e62025c04c82931d7a3fec91482130e461c1c8c683f102264084249841090fb01bc0358fb101e201b480291b326224bd480e486d80de031c011818d10f9028e10d806f043224fc063802310da0634051887d83063d02051c21b127e0864037886d031a01b480291d10e521e5c15e827501b202f400c80a305260dfc17d486d80de01ac7d880f100da40148e887210e46463439780d90076017c089849312ae40841fa83f301323aa47a49009242e3fec43693d090f3086c085806b00d205a210cc219037201ac03781bd1fb6086c034810b1f29086605e821908dd21ae139903a843324fc10d8eb90ed208644a9872501ae00ec037806d00d621ac7e28e3f01e2493c43c908890d7035c034810b00d648a4435816b10f3167c7e8486b80de0064012932d1c69086649f821b00761d9c397810b00de01b4035806900be4c9c749886b02d613c428e85170a4221e443d887d08f21aa4367885110921f443f7844109960fd41f980f11d4e1c1c10c8f589d7b006494b4eb98b1a24fc06b81ed1d27031c0c6802300de086c4a98f41030a15240cb8fad00de37bc3724953831a02f400c80a4927f01bc034821b00d6374c7818ebd01e2254c49f8f191d263b5c0dc812d23661da4a32859f1d72034c7ec4eb98b3e1634034806f00d63af40dc8dd303da065c7ec4ea7832e3a9a754c087042e1c1a753c0d301313a4e0378069127e059478c43618d960d8249fc06900de009c00c893f092612642088f10927f01a4037806b09e2042c0638023127e3a9c7498ea91d9206140d0816a9d5301a4037810b127e3a9c74980bd00320294034806f00d63af407881bf025a1d448c68ea71d2613c4085818d0226011c770816b017a483c034806f1ba648ba753c06900de01ac75e80f11d523b240df92a51d4d3aa6063802322e924fe278806f00d64de449f84e70ade5192753c041032a044a750c7490ebd3a7601380190a9e104274bc1972599254e4a98e969d3301040698fe092a7086c034806f28ca374c08589530b3e4aba4a9c9531b9701a4035816a92a701a4037806b1d7a16742d18f1b097e3c6244ac695096d086e0378069043622547548dcb12a63a640af8ea69d3301ac034816502be3a6474e84c71d41254e6e580bd08ea3aa44a9821b00de01b4035806900be00646e78ea31e063bac75c8f0108ca071c26383d327ea19dca018ef70bbe10b43e68fcf1d1e4ab49574dcb9d5222547d58dca9f9f020c15e80d50e85372e6e58ea9112a01a42d18ed29b97372c2c68ea912a6225410d806f00d206f47e78dcf1e063c0423283d30b3e43448698fd11d1d434e05e806900be020c069874328de11c2868c06900de3c0c0358eb9098e119406487cd101610b42b585db0bbe1b9c7d38f089f573eac7cc4fd99d263f4605e949d08e13f3e44a859f1f5a225475486e51f5701a40af8dc29f4f19ac32e4fa580d601a46e28f998b3e3eba6e5cea9112a167c034806d1b963eba754cea9112a01bc7d694650b3e3e6472e86e49f33167c037815f1bfe1b927cbc33110593e4e36384ee9eef0a6c04d4ee98ad2202c3ac4ea9843622544a9843b1d52057c7744ea980d63ddc2638ea89dd33ba421d8953043602f4036806b1f9e41bc23890d10cee425a774c895017a145c2374ea988ca02f4036806b00be51ec7bb8f9128ca11c40e3859f0cee52747cb8f310106252a752c63d0bc1254e4a98f989d1b3c543724953912a009c00c84a9082124ee49d8f03087e42ca49dc43d08723c0244ac895004e008c00c94650aa2153c2088953024624ea707c6a90da5254e0118019024601bc03489531d4e10fc7d24953887a10e4752493b80de01a47548fab08763e9a44ac0bd12a6) (ReplayFast.packedGroup 6 0xfa4a1e54e789ee14046ce49318066008449854e186fe53824c0c381130153961bd83811615538e3488540a9c30e14563493187d60f7449854df88221762a6ec0550149536e07180a4a9b31fb42505377a6ea4ddaa6bcbc107062822a6ac99906fe2deaa69c3ff2265283627b8a0c90eb0e0c1ba887490e321c41bc88b4a9a31b0c34d54cf8d76180a944c6c70c05486694483832431523e1bc89968233024487384b109660f7408c8034a90f523ca434d958aba3652945d28b06f60dd4632493980be24e2a66c3751941532e1ba8c74a993081493b535d8ffe4d72a63c4f1270d50c61ba9430a98b0dcc5b554c386e62dc2a60cb6d297f0dcc5c154bd86ea32aaa5dc37b06ea31ba63bc37518ed52e61ba8c78a96f0deca5ac37518d952ce5b58373170152c60fe83cca95f0e1c19954ad863a0cb2a55c489006934161bd8d049a570dec69554a98d620e3c37654a783e20332a52c6790d9d528e1bc899ea9431af4272549f8fda2072a4ec6c10c054f0e9e18862a933074c07f8184a92f1a0c24e548f87060dec4f4548793520dfc5c5548190961b42a3dc84b0da9286e1c18a1aa8e320d4330546f8d5a18f4375546b87062872a32c0ed062d51861c1837b13bd51461b481f70795511e1b483ce9a6313ec2828d308ffb11eca0486a50ff95116245869aa8834dd44255437804209323fec7fd0da150c61bd8c76a85f3e640b8542b86120adaa12c059056d506e9fa940d86ea0dec63453f596ce4f4e1b98b7ca7a3165489c86d4a79b0dcc5bb485d90ba1b4a9e4c3fb22694f1e88e8602a78b032401a4fa3848a17627cdcf9b1f461ba47d053c3909a0ec29dbc63d27894d8e0e580cca683017415b53338706272a437c06310dd22f602f88bca65f13fc2808d56a52f26fc94b5321a6420e0c1bd89daa643266c1bf8b7ca63b0dd465c49a796e60de44d353178d721bf26a2c4ff0a0213cc6a253118396083a987d2f925fb0e0c1ba89caa5f32db41bc89a0a5e74b34971c37507062712966c99b06f22d9a4dfc37b07060dd44df52cb96de0de44d15297a55a4a5a960c50109e62f3a956c37f06e6264a952c4ff0a022e7a94bc99506f22d82945cb7906e62d8a944c99706f22d8a93bc551286117ee26985faa48b0174987520f81a64c5a3c2c1c10f0946a606a91a890db036c4364e9781a63a5a752c6ad1d49482e04194469eef035c0f6473585761cd2265c6a909953bd60458ef48087010c7bb51c9838651028e3c54f283543de3509424923f07fc48f50d981da4b9286bc2d3278523ae28b88eaa1ab07449e950d381da488a868c041265d0a161628284909f036c427484788be211a422c2c71089210e0338842907f00e441f4fc584523f124c4c1d713113a4e0eb8e929d4f010475350858c665032817c3691151409e0ec9244a04b0e3c8ac502383a24b8a810c0df25f1407631893629e2b075c78a501b86d24f7a807c2d721ed40362ef8704a0130b6c0665005899e4ce246dc11d096d229e1bd837511e1228614e863306ea0e044534813841616923c6c21f04cd171e11e85c6853b18bc46d829d0c6622841788882853b220c3198631053a228446a88c10f1a08ec40985cb07ee22fa14ec083010e18cc31888a111aa08ec14e4fe3874651227f0c8d90c0e23527edc23b27413f66168826c9faf08ec7e8c27b2742205c3bd4fcf805e00741264fc5867609aa7d8c21f04d53ebe22992c49f5b19949db86d49f5703643824fa98d320d727d2c3d308513e6696881729f2b038c0544f63852a482a382d3330e093d660ee86f70b0d3d2e10b94369e931b0c243857b09c93c762bd938e9e37016409144cb89ee11e42654f1987060e1456d492b92563d2c7f14a8787fe0fec5434ebb80723aea78ac10728893bd603480dd24ed3b5e8cb81309d97084c16482589d9303749904ec18902150275fc5bb006933561ba8cd48e3f1a9438f4ebd8be210ca152c5d500ba092c152930508d93aee06891c890d740bc13a886a9d730ecc97e83ac931314ec2c3496f92de3ae44ba823d13113ae611c823b134525be4ae896f047e257a756c551293524de31e86ed10c61e9440c83330d02178a449c2d104d1086e35385a928561b42051c5df28a1017e05e846f1d5a017c051821b00d601a4085816b112610f4035843b1fae51c47089106912701ac034806d1d7e3ad421c8ebb28e2409c75b94651d7224dc76084bd25823acc13888929d7301ac0348dc522093ab6756946490db065c4364ead80be028c756843b1f3201ac78a8e0c9d5b017c7d24eab83420292754c1a103091c7e38f86ea9d2f010474b4e9d8426525a746c099031a4f1a43dc5990a4a161202fc01900be009c209863110f610442548e8d00bd3a4e29d81849c7f13bc29149578372036c8d84931848e176202fc87b00be02f4237859f0a3a3ebc034869f1262374244ec32f10c922660cb887d81a64b2a43cd127085917362cc846e80bf017c051843b10f617340b2806d10fa21e4801487d80be028c21d887b0b9a059405e889910f2389436d8677290e21f244cc87b113221e605e8027003221e244cc05f014610ec10d887b0b9a059407880bd201a1b6c8e88275057a1c843a787d5113208649888e8b2046406c44e85990dee11d4812865f08ce4f3202fc87b017a017c2cf846e80bf028c21d821b10f6)) (q (ReplayFast.packedGroup 6 0xeec85450c3813e11ba860c13702d542be85790c10dd2430a6cdd5931b36360a616c17f0a81309e6138c290a0230b2468c6a511a2457aafac6c9167e1a6aaf1c38b17fd577e01d8078abab03c40dc91b094c7298c53a83891509518e5e1920117b92976af18a5d14bd0e76aea8edd28c640aa1c8d5df07160e444878cb1197a244c1ce55f396fa0dd463455f18a0a31f2af7cbb906ea328aaf6c0c1017e0ecaa22c6cb28895796315865105212c6e58e850116352cfe19195e49663015c9414b2196422cfc27f8b30abd7076c0b855e986ea2beaaedc4872b7d5756aed95d4abcf56e431355e5864a00d2af1c38f072a2992446c05f1119578616f8268929701944a555df86f65512aeeccd106ea2f9aaedc27704e23baaad6c1ab02d6074c09a91749b131b2c24583250d35347668e837306f6290a68ed5ad148933f667e8d1c9abb322c1ba8b9e83e306cc0d881f122e9345e6ae8d171b1157661b98b6716ca0fd45b155cbab9632b2952c13d06ad0d6634c83589b7f4db42914d9187160e3c6024d45a54a30fa685cd4519da342c27f8d1c9a8b3514281850119cd35766ae8d9109fe36fa68bc5030a02355267ecd1719f9575e2818c7eabab4194a318ef6aba70c9c91255d18d3e573e319891098ef31dc1bd837316e931de63b8b8aab9b31a41ca8c16ab970dd45e1555f813e11c268bcd170ab634720efc13903bd52e6a5c8b8c986731546198c3f185a557c62c55c98f4a218aae3c551254d571607d80fd0d35570e31992a6ab83154c25981650365529e0e8858883f707eca5355bf8a9a14fa18fc31f063a3022adecc6518da319caaf8c68ab7334acadc860508d956e6adc8fa6ab77148c0b54cfd99fa345c685955f19d956e669580c10ca211ca3c2c2170f0931e61ba8cd097072e0c5bc8b8116f62df42ad955e8ffb0dd41bd8c6f18da31a43fe8c78ab6f1a7cad255b5813e06baad9c1f5019a027c93b55b1891e1502ad7c565278533761ba8cdc94e70dd453955ad86ea2992ad5cb49072a2d82695c69f10492fee6958bfaa7874f0ca3c55a986f63402ad3d1df0ec956962a886e4ab47454c5e855a185363aeaacfc0c1017e0ed2acec3db086d566e1c08a4e9a5f0ffc697491f8aea247aa38c81728e13dc67b89050ab332e8c1fb8b90ab2f14849c34d2f87f634baacac3f727f5564e23d847d1aed56462a984b2ab1f13ec6ba4ebf860e0f3a2dcc5b91d7d2176352885ca7db11e49f6534789f64d1aac6c05d252552563db872ca7db1aaca4a50dd903e1e0486e4833a7da20caac5c0b9100e15a2895c6af08fa159489586eeaa5308f4a94545b89fe516aac4c7d31039549e2889366aa07540c1c09526aa07540c56e558789e6534aac2c369124914ae0ba852aab07047428f84b2ab0318ec8a55417a82e51c2abfc2db229555f612b85e2aaf7051c0a681aca9e300cc2485151a2a253c45c2557987f62e3a8a8c37d22a155de584838116f555d697d8436aae70ffc9009571a93e172aab7c58709d14d1e3549346aadb18ec2ab94ecaad74c642c286feaad3556c2c8556789125342ab2c3ef2911558e244869aaac346343e2535f89fe4d7c89a555f87ea13fc8abd15724015576069872f21a1556e408883c923b059448e555985e60bc453e555787ea44d2aaac851104e178aaa9c5570b21554631d86f8a6cb0d8c9b2554f8d5645ac9004361827a0d82a72c01f006610429bfc69f0b5e4dfa6cfd4e51b3d5386a708bc09b1336242828d3aaa9b0e0459549378d6224da952cc5909fe30b280cc31d0d560cca6a2cd451a05367e566837d16f935ce6b98b9f17ca13fc5e04d739ae64a942828b909ae72e5c2818bb89a8b14146704d359872140c6144d319a6a3514698954c9a6b34d480c8d9e9a6b35cc6c384fd1a69406627b85031a7d367e6a984f51b3d3f4e7e990751e0a426c80c8f97215d55366bb84f91a71552e27d8b92aa930df456154ffa9fe2b2aaa3cacf06fa2dfaaa2d54517ba15645e855458aba156c5e2554381c20c4a980c08d260155067fe83bb2079463e089918f03d93e1634f8f84aa6b154ca9a535d8ab24d74871553f8aca51e2a9ec47f0a2212c2a9dc63d0cc154e688f8246aa6b147ca9a54a188fe5282a9bc4c90fe62002a9ac11d097136562ad8d94aa670e3c8f45531847e08f451a54a18a2252826d9cc551a2e0e3c6d945bb8d9216ec34d552f847e08f451e48db8aa6236aa96c23d147154ae1c08b12aa5308fc5194d9d8aca3672a93c23b14b554962a5848109624de41ee952380b6104aa90c6c70d352ad611c8ab4aa3f152c240951d80ba016425b49318c6a24c2a70c381166145b68b6881c9b3711e46cd497b92f65382a75c23f047a28a2a70d4e129d525ee1bd838312f5546e5c3837d15ad54661338602aa2f13fc1fd849aaa2b0df45a0551380ba1052a88c3811309525618e9494aa1f0ffc9ba4b0d86f60e04586550d97020df4568550baa160dec1c08b16aa172b741be8b8caa131af434d55079e66131c79c5505959a0e144cd54d9a9b22072a81c23d147d540600f91f0a9ff0df45bd50f58b521a9c87a4711863a1ad438854fd84ae108c83454fb8d4e2d62a7cc81129ef15742c854f58d920d72a79c37b134553c61c08b10a9df43a45ac54ed8d721be24bdc38112f553ae4ba837d132953a635386d0a87b) (q (ReplayFast.packedGroup 6 0x11c2b47c10302815a3600e968c8ba300c400e85d096030dd458047839e563c943c18f28ad1b00c420955d3806600c4ae94a1783b6161a4b6c9b712da095c50b568b844e0b5c13340e581ca0b4418b568987c610dab43d343084e4ede007801504a120e631e93b705ee20e2b42c4690b21593e318964ead07018c03283368dd718dc15845418a9215c42a0463f8c7e157c375568185be09b2b3fc2e50cc959f609e8170a8cf0364a33807aacf7153495356798d321a4c27456778ad205ec3ae8804aceb07dcb39c3a1078d59c6228853eacdf122c275566d86c607f41e3566b90a21c64a9d56698af6576ab20c4f72c813eae15e8faaa2b3205c3f385cb0656127a46fc6b111be4562b33c4dd09ae08b2919c061246521fe047808b055e21fab32c03b01e6063c06b817b186601e2b31cfc5086e55d4019834704d559860e384bf2c15597e2329454a3b3039c03491d8acbb023c16b80ccacb7117c1eb8424acb303cc0db817aa41b10fc22a920c845f0a441178624acaf163c0de8f76acab03fc749474780761d1a951c1c72545594e07385ccaca3038c052802108a5593e2d88626ac9b193c3134ec18a963b02b25c2570bcd1f3e3f387ceac930d8c1ae564788ce084c8d5534d88921892902c553269905de0bb920491ef0c8419948bd917a017c47b55c9890e15ec2775137a952572489b56459dd6177c781539da73a1792b21c64f203959068af9373a6e6212ab1fc52f0c49225631c88950bb158f630095e090db0104436508d8c5e4232ac1c5532b053bd60ee8ef4a55b0dec956404381aa010a868c0d321a158462a49610ab631534ad8538b8a964e2a9f8c54f27e158ee35f83672c4d46561669194a8ef0194a3b53e181124f82387c0630e1d4a561619294a923018ca4851ab8bbe46ac05156398372582ab1bc7750e4e01dc002825a9d37021474d563586120c0c06656338d721be41709316ac5f205c2e5562d81da0f3ab14c63b0cc1589e29086dcabfb016c20851ef82ee47baaf3d5b92bb31bec37e83cb07924ef616a93bcab730e9c1d280cca88b08341e648138a3a204aa15c55b22b14f1604f942aa6b3189c8078602a16355241895035811a02442a24d83886613aa6a9cb3f288935361a1869a826b04d41ae4d458d221a4c08440dd81ba029a67ec38b16c5331606293c498db06ac48d816898671d743914c2788f6127a5fdc1dd07652e0e6138d44927312042429174872334d430283908ffb072c8ba43e9864a45d21c8c69f0c6a1b94afe86351b0619dc15b82b32326023c3fe8939198a15342a885b118da58a4adc83e9270a4404b0b93590b0e2fec67e8c33281636fc6988391170530ce1b58c33206a3534858855b1aa542be0e781aa9fab41b41398efe998f0dd45ca47fd8c6a1ff49b84b838c6a16c4af395b9215e585c9ac47fd9faa360cb14854d0aa2331c2248cc50a9a15445c18d830c6a16c4af395b918da0f74b0b858726b240d43fe95d8a06716d481955ad86e60e3c5a350a989120fb27eac5512c4e33142a685511b0658bcb198cc72c5a16cc013802d17060dacb1a8523072315442a68583198a0dac1978d832bfa18d4af3828d23264ee40fd961708de49e4ad69359019e051c7ea8391215158d63658489027a15442a69629270a13bcb0b8586ac4f58946b955bda2ea031c01a4c6d8a9a589a5c1cb8306ea31bc636855b2b7958ce31a96318b621762ab1c6cb2ac5331e68b8cc728f558be6c1962d07ba58a2b16c54d2c4e360ab15cbb924022f4ab14d5b92039589eadc8453203958961ba95f0ac470dcc56256118ade4e3ab06ca470a0a2942a03c11d280d42e61ba8c9ca11f102c24184b6a11b193431350338c6a58327aed08d1eba40ca81ad0ab216e1ba485c4f5f812258427a8cf51211e3d9414c903c9ea33d4414a829b1ebd3d467a88297206958861c7838b15bd587e59f9422ac3b0dd46354a2994ca0ddc514560f86f60dcc1be8ac4ac0f0e245af55b1830256c2a11c4872845502e6df940aaa930b3c16a86269b07360c7c2507b859e0a426c1c5530a9a581cb074d6786f655226a6cd4d1b622acc6c18d6718aa0fd412b907aac370bbc13f4cc58c6a1a7cad286350d3e4bfc31a869f0dca07f46625607ac0e407a662d5fd198a18d418582b3079a0b644a883632c330edcb0bc0bf08dd5856060846eac2718d42d8866d0c4d58260ea9174998b1534662961302364854b0456138a9a3314afe81ab267645d40ea83cd2772582299dc02f2675331631a869f198a1b92b08c3dd006957c6af88c830a06328aaf8c5012be1583eb03960f203957a61c095e8a3bb0ddc8ee4cc58c6a57f46b5854d2c0e3314b07c6350b625794b06c01f0066537a662c6352bfa35ac2a6960720392f6e5ed83751989582e078812cac1316c431a862b2c0f24c42294d6b86160ada6a9cd871ad60fd46a9560581ae07aab01c363076d58061ba837715a5518e87f84ea998f1f9c663837528c62f0c5d083f51765331e6568cc7191a46f464e54b987d2114a6d9d4b906f64f3269ac5531f09309e69a8505184d30ce67e8db3071e31642ad8c32abff3c1484d827520e957f6ac986352b6d57ee05f858aabf3131c74d55f783ba161aac9c0e308dd407e2d88635203a18ac11095e49fab41f484f8f0f203e20b47ea50cd88a24072854d029219a) (ReplayFast.packedGroup 6 0x33ca6c3c45d281e172a503c891021a13c4085804702d605cc3708a07123655ec4da4b838d3a0dac1e6813b10e601ac34f83070c2d281e34e8a070a020dd46084a07821613c40b9869d06d605ac50388730dc22e0c2d284df1bc5316613a8fde9707125424c869f0d3a315c62c970318b5281e370869d0d4223ac5c1489189e2042c023816b02e622445038d870d420dd46014d878d4204f46f44a078d422ed409e8b4e912313c4085804702e605ac448806b024a1a1c34e86a10d160cbc1b58873140e2ed45e0813b09ca1aac2ab86d1109243bc3d08d871bc22f0c8b4839516cd37861e68687165a1bea6c3c6a10d3a2f043558387066a0c845b34a07940e1a7435094bc965b0b5491f4a07863a13c4085804702d6224409286ab0da2214442487190f420cdc19a8387065e05cc0b586e10d0e1a8434583830702281c272891b2af627fa503c69d02e60cbc1b583cd04a605ac439806b03b6281c59686a1269628bc12b8b2e965b1a7c34e860e940f0b9434486870d42180c31d82d50cda198c9298a0691233784278810b008e05ac035812502e61a743508b2d1c2e04ec09e836b10e622446c38bb918721aac18e890d066a0e1c1e696352a99224634f869d0d423d4c6e48e2b00c2185c309866b060e50a42fc8e2d1c42345c70f8469059603648e8856104ea1c8444887389ea71a7c34e86a10b1e2e0c6b986170c260c741839429079a345c46fc38711bd385e34e86a11a612cb6278810b008e05ac0b986e10d3e1a840ed84df165a3d4c48d81412af63f3c4ff8e1d031e385a7a9c6a1176a37a61b195a89bc337843508bb506ea327a6f1c1db00d61a7c34486870d3a185c30993450cee19ac301834505ba0f341b54de189e2042c023816b0dc216940ed806b02e61a7c344869d027a137c1b588730c2e184c33b866b079a4a2416e93449bbf035c03c4047808e12646f0849902161b8434f869d0dbe1d54b878617036645dc33b8e331bbe37b24b7c19712dd37868bb8e24808f13c434f86870d3a1a2cb868b2d008e388c0a884eb0eaa185c30985f91c3e19dc6f182310d421b7c71082b7053609c45174b2d8d3e1a8454c8d75047a2ed2023cb2d2e1a08c408586e10d3e1a7436f87550c2e06cc02381511bd237aa6efc1971bc1011e08586e10eaa06cc34f869d0c26185c3508d31046213c434386df0d1613ac27485f90be2011c6ef8de9832e19dc6f0c2b712dd011e32f87552e12011c034869d0d4203c4b1c87510eae46343cb81131bc2079c0f48197011a075c6858de7060e0f3407396f91bd24ea47a9570dae1a49e471881511c0a03c4b1c8751231a1d546f28041032e044ab87c69f009e093411082490dbe1d5493d82b2a65f1f0c3fa4b2d8b1a2cb4997970da4f23872997c0e723821d548868e311bca00dc0a880d3032e463c7024b2d89e21b848bb80e70b4a1a7c34e8b2d265e5c2e33b8616a65f08c408586e10d3e1a8436f8755221a06cc15b801d12de37840cb81d71bda0614544932f0ade08f46ba4b2d846245dc34f869d0d421b7c71286170eaa19dc6f18e21056e2a24997829b047a2cb2b84c69f0d42361454e823d17715c1e02e824d2e0b00cc20a57038d4a4564a405701a4a2596ab7fc0e308e15bf619590f4adf708142d2518ba316171243bd2ef10ee0e941d391beadf30b2c15e8e56adef1cbc75356f58b1a11cab79c5a90e2135de34e8d76ade31a7cb788bc883f31b840fc85770b49566637081f903ba1692997c69f0d4256645dd4d77979e1a743508d77021a28426dbc69d0d4235cc34f8b21047e36349978db6ade3043450752538dc2494ab77c6a11a022dfc08689dcaddb10cc27756eb8c665ba62db8626aafb1ad4abe56e78b6e195c31356e581f23a4ab71c09f056d4bfe35092feadc3133c93e56dfa6ea4d5ab6ec69b0c065b6e8b796daa553007c95456db85ba0d2c13356d98cae3f8a6a9cd5300695b5e32b94ecadab1b0c2c086fc90ab0e5435588f710aa0ec29bbc3f526ed5b4e24394b891ef095c47b4d658aa215346b24eb1837e06dc75856a1ad3209dcb5056d1acea0e8ca2483c7040e080ab67c47f2d9b1b2c09e84ea9d0f1a8474356cba9da4b748a554798ab651e2b64c6a90ab244f2b63c51d0971463e07881b9231d037602580dcad8b2bf4562823d144d4d6e23f935aa28b4f942a7850f211b016c2584fdda26611e48a24f3d8b6e4232693cd271fba3cf2b61c05325055b062a984b6a28318f43569140ad7f193499556bd811e0b6c8df500d8dc206b2693c1971e790d663488358983f349c6398395183d3f7e233900c9e8f56e437e4e1581d616926f0cf471c2a065c6f04f47832a063c6f14f3f9e7e06540c78f469e7f3cfc0cb8fde9f073e0c79956bb89be0504018911ca3573e040c88f869f073e240c88f829e8b119c1e9843923553cf67a2818f1e793d4e17f8301052a09c47a94fdd832a3f7251ecabd14b208fc51e56b9847208ec5f656b7ad6e2d5c11c8aeaad6f08f411d8ac2ad3300f4b4c56b5807a01e2b59c2752c6d5ac60168412ad5f00e404b56ad81ea04b2b55d11f26694c0e2a79302ad5308b414856a7844e495ab52c52503090f861f08412ad4708b48a156a1a44e0beab4fc6cd0c2d5a762f6869aad370cc4098569984ee01dab4bc0ed08e15a562608506ad2700e403c5691817e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc04691c103aa4ea479280cd1e520b4c1208f2aaec7514cbb0d1c11e491f2e25d80e70596177c23387cb1efe10b479883d100a210449f2846e8f971f243e59125231204b4bafc01104b55d7625d8f1f03725a6e8bb8f3101ce44348e0975b1e4a3ccc1388f7f1e5a3cac3e492f5224a5a6c797575b809e3c941388f2b2dda3c7c79681611e4606e410980211d7a3cec16592f50866447479785db09760cc476b8260aeb317e42195757803602ec8865755865e0d448d18f1eaea710f42cc8f36aea306340c1574f83760afc39c5191810e0b143e34a7994f25d348c8814d1e595d360aa8f2c94f3054c53c524d857a0b0c795924d1e515d2e37b85990b1129e609e8ddd029629e4797834d06aa5d2479984670f160b8479d519182e60d047978a799e4604f479b919101da039c7958e8302e60eec1a2836306ce3c9c13a8a8314f213f453b5191827a04e4035832f1e6e3774b768e8302e60d141a4833d1e4e46447999749a5f644728c8c0b1016e10f422f84671e6a3cec04880cd05b60b547948f2b042e09d412c919100fd5d1e13997459e5a0d147935399a44a4e62ba1c06d1bba5a6403b8f25006e087c01f8035244a3cc2ba0c1c52e7f3cb4b9ec3451e3d5a9e15c82bb057a0b047948f272d4e3ceab9dc14f1e6d5c8e14a8f288f23050478f478b88ca5c8c79c4647a8aa45dc7984393868a3cb217fc2bb010e46d414a878b239e1ed43c8873b0c8e0e4c17f5501aa024432b9cc78d1e494ebe1638287275e1912b9bd5751e655cd6b459733867e3cb2b98d1a31e413c5e0438f16ae3701746ee81b5037a06ec0dc81b71e723cbc78f8f210b321344035808d01fe16242c2891b0dea14e41a6911f2e355cbe12f885f23420004476572d82c23cb2b95c27104ea3c9493c8e82ae53177c23391cb0ee6109c00a80a2ae4f3cdcb92c1671e595c8e22f8f350122476291ed23d1e3d5c8613b8f24ae3f3cb4b8ec15102aa3a0c21e8f36ae37489401a571981ae05347915717804243f2b76c1511e593dfe2ef83d308ce10b2120c215052a09022f4c5ef0bd1349e25992052719348e23f96ec99b75c0c1bb837d16c1318e6938f7e983f307c66d838918c5317e62f8d230712335ab8ad621183a0e546385621871e0e2c6054b17983e0e3c1c58c0c95df134c266869a95db2bb45708aef072a2c5a576d62115da0e24582571389ae13748b7571198360e54637570d8b521792b84c4e30d355c1609d816e985b1534616570386f60e041ba8aeeade30dbc14556ef8d3e496ab5dd63d0c0200cc21b55e38372130409851ff804210ca120d1ff06ea09027a9c0871ea556a62348738aaf7014c091554d80b6048a323c2c70c8d54c68d89491289b004c212540f8b42470a298c1d70a62061a9f5c38b071e3022689c105030534361c795e29883310465683891a1932ee65d8c4d0712344a990ca4529d629fa96fcceb06f62e6a4e7c9cf24014b5e1b38356a4a714bc8805217803e5c128f7c47f2a41474631b93eaa2d30e1c80c494d818a02ec045808f062e0aca4a2c091011e4af24a1c94309ee14044a64943928613ec4a244c98aba13227d1c47909ee12727c1c08b011e4b7a7a9c2c50e1d3d069f482469c9318cc96b4e1f8122023ca264e17812a11726f4d2d90c51378e99a81aa9bc33d047c14db79f6e0cc48154da3832207b26bbc4870a8d35060198031064d316631b92a6971718e49b84b83811e02449624b7d8c7210347d14b39856a03840524ab58af64a3a503c69f0d3a185a4cac92f1145224607881c7025921ce29d9116808f011c8e18873008e07fc10589be90e721cc278804703fe082c343868b112213a42ba856f0d0e13c434584e90aae1a743508a0716fa2e2c5c68995170212541d8884b23de2d82503c69d290e1a1c278868b09d2155c3508a0717863a2c1c58b66940f1a1c278868b09d2155c2818ba119fa3a2a448c04703fe082c5bf837f133921ce023814d041607fc350887309324c82439ca211cb50cd65288bdf04762b4a023c3351122042c278804702d621cc34e813d179e25a62818b9290e713c4085804702d605cc370887312d216940ed96bb0dc2378c2d249698d3a0cd43508d72921b09d470f433591221264278810b008e05ac0b986e10d3e1a74350810d021e35041b5887307720cd40d9900d123624344b48a07013e028455a84df24ca1a7c7198e6d1c4a3744153824d037a393c10f921304ea38f255ac06b09e21a7c343868b09ca28847198e251ba2399c90b82a7049a035c72483cd1c9e087c21e82bb25b638f462c8e6e94431a7c350840e940f1a7c1248b311c6525a6278816b201a074c439869d02e60dac0358969079a58d450349698462074c34e836b00d60efc4b48a078d3e24f42808db692d31b7c9e293a9056124f6a988ab51671243648d80ff0dc216945c188df8ade582219acd41140e011c448893d0d3a043419a850106ea274a19ac10d09e2042c0b58173066a0c74439869d06d601ac09286e11432169443b8b830aae237c510433589e2042c0b5831d02e60494355890d066a0e1c5c1493d9a82281c448810d093225a46bb96f10d5608f449e4d41821613c4023817302d604f41b18d4106f65bba6a0c10b09e2011c0b9836302d604f4448849906561b840d980930d3e1a746f08da30a0635026f0cd8706f6) (ReplayFast.packedGroup 6 0x8a61dc91f482f3030c78f81cd1e46035c0e98f21010a076c79c80811e4e06d405f8275077605e40f7858d08ea020479382c900ca06d432f866b109e3cecad4878e82f3030c78f81cd1e46035c0e98f21010a076c79c80811e4e0b2403281b50ece1d948e78739045205e479d40c381023c9c19882c9036a02fc0658ddd09da1ec406181311e423c8c0eb80d71f2e3ce476a8f2b097e3c94869867712a63cda276c0811e4e0cc416481b501961d5c89287b323121cf413982751e4a3cac79690d30cee47d4885829f07723c8c794839b01ae021c10b8f4b0dce216c2ed84ed1e751cf60408f27066206d406594831d96461c06c8f2509473ca49d98f2a877f1c8403f4229816202dc0408f27036a11a479c81db03ba48f47974179816202dc0408f27036a118479a923d03a63c843108f29042e5bc209fc0db01b23c8cb968e82818f0364b4c40c3839a072cb988f1e810305e40618e8307260202061c0c302f2073479180d700c2076c79c81d31e4207647978229036a02fc06580770e421ca439291df0f2e031c133968b0422087c7948f251ec646441428f2b08d20a4c189866f1e75031e1c98178818705e406580c70186377401e803f1e4a3cc410f826904ce1b241a7813f273105e61148f1f10ae3cec0bc8e83077e128c39e4879ae663cba323c5f904d10efe78f8229036a032c741873d01ae191c79b83bf02624494393807f00ee10f401e8f3328963c9242bd6b510ae05e6b92817890af215c78f81e10c8e05aa42bc21f044e3ca41148f230396073c7908f2f06de49847948f251e560abc14a8a268e7b3c8c0e78f2f03a23ce40e58f210196215c13482672d6a176c1978f3b234611a416687570e7a1ecc40480d92329215e79181cf1e5e072c79082290196031c06182271e520dbc0fd81f712c20dfc53246479d0608a406b86471e765ad410f82271e4a3ca401e80770e421ca43a7879710ae3cbc7b1966290af06d40ea9779274a04b2323ce8325a6191c01e97871e49191e11484a301ae06d4323807700162a7a323c061045206d406b84a323c2469c79082cd03aa3cba1dfce83097608a40658f37097e130479c8f3303ae0744b5d8f211e463cec06b944b0946478401e8f2482f30204b968ddd02da0cec1a3817925f65d620bcd72d02da3cdc78f8081065e3c8c79984c12bc61d443ab87590eba1ecc3e681791e72119432341799e66020419f832f2e5a3c8c11481d7274a05e411396b510ae3cea0bcc1d71e423cbc794836f073205e453481e90aee29b2040c0cb04ce02fc0404229877e3c7cb768228877f21e41df822892f31d643e6842a90f3032c133801f017e443411443bf877e17cc2fc8f3b1e66215e233832f2e5a3c8c06588791e5e5e2c06d8f2d1e560d8c8fa43bf817e032c4bc426388ce3cea114c0cb1d0608a49eb826d1e4a09dcba38f2b1e3e0efc8fa42299d0601840da80bf0196176c2f985f90bee3cec799846704523c7c0ec81d303b607347978f211e723c8c16686e9010a035c992873b0e823cc48e788090c92197c13182672d160844794828505260bc41898f2a84c7031c0618ddd04c65d1c1a7813f27323c92114c5f31e7617e479984671d065cd442b8f3903ba074411457359d0602fc0658267043e3c9413b8f2b1e5a0efc18b860906d50efe7418f2d04ee3cac1e283bf045308a479148579e66131c79d85db036a0cbc09887590f9a215c2168075001e004c38782cd058e5cd479756b58196495ab31d2611e55201e25e965f0ad6201c3e452d388ce11a42318f331e725b8479a5195a32a3caa42bc4c70855128e197968b1e520b1c04380cb04ce087c792801f04da02fc8868e8310ae119cbbe42299d06035c79781b5019601846ee92d3065e1e34133968b04da3c9400f8033045608a479485db0bf217dc2f9869b1e663cec2339191264a1c9479896b5087a3cdc2518410a5a73a0c06b8f2f01963774bc38f2504ee3cac79692611e760b34bc58f330bf209a48c996631e5212ecb8980871e7211a44375261817e17cc930919325a55e2e0da82cd08ce5e2c2638f3903ae3c849d280850e1d5e2ea48886f010e5e260078f29085a176c8c957879d06035c065821f28964f5c79985db0be63cec233932527363cc2bc2d6991e495e0eb4580871e511cf607a8085036a032c39e5781865e099abbfc25111db1ce400288ecaefb17e4799577bae4a3a0abbcc5f3097600cc21b8f33098e130479c8f372eef0774ba5577581da3caabb9c1d902815cd6b9a8f28a4870afc9218f2aaee303a492e487985ba039cb968f2303725d5c8bb910d23b23cc400f8f3907a609a426385db10f204c295fd2bf02614f662ed82d71e52021c1688f2b05be3cec03182b927b21ce440487650c96032c37386e91e7216242c6859d1e465dbe1dd81eeaedb0714031833125661f1c8e9877300220982959c00b001a4acabb5c2b905a20b4c7938f2f042e0cc4a1fc261232e50fabb4cf3b0182119c2348f331e7210bc2db8f3d276a15bc23a5767855e0a5413b8a2aaecb0eec39c87650e821ecc197834507323c7c790870f2c0a03bcba85763837206ec78f83511e5d4a1e15d8295250e5a823c8c4bb098e1e423e5d2ed1e59090625d82cb01ce1f2c79982412ec6176c3b6d71721f1090603487710eea473c3b69125026204b41988003274a)) (q (ReplayFast.packedGroup 6 0x70c0db81c11e723c8c79792db2e5a435c16e8f3b1d063cac793827506da3ccc7ef843d2e750db66ee84df224210da0bcc029004602040668fa710be3ccc1b68f3b006205e423493091e7105e607f8f21036e1e541b68f3b0052008c04080cd019e0e4c7938065010a21e43a0880902f2192a3cac85f1e6600c43c2417981fe3c840db885f1e6600c437381790f0b176c219417987263c9c07f8f21010a21e4014802301020334067878502f21e54797485f86da3cec3c280290046020406680cf07263c9c07f8f2110f2177c233885f036e3e9e0758f2290bf5c7cb434795a46e217a3c2c1791e5e0e4c3c28f2686db05e47978103020237742f4836d1e523e9c08081031e890db601880ff0202040c0148023010203346ee83931e4e17a43ca80cf02f23cbc0328f21010a21e407792290d3648e437b8f39038602e43b0836d0c3a3cd291cc081076e0d0479652298de60d541db4785ae563cb49758f2a86db0db48e446f19e5617fe97a8f2c82f305e408181011bba17a40148023010203340bc910b01fe3c841c98f270206040401887950bfe48a479a45ff806205e42ff87751e66442c07f8f21010a21e40e083931e4e019408081030052008c04080cd0f2a1d0c3ee83d700ca02046ee844f0a4a1bc434d861f0f091bc637884e10b1517fe0bc910b01fe3c84042887903820e4c79380650062040408180290046020406687950e861f742ff876101de377479c92391e6a149c8e4836f1e52187c34d844f07ae3ccc2718436a4733c84914c0650c421e163c28f288f2b37743ca8f3908ca11847998f35242710dc30e97088f2b02046ee87751e661e5422f8f348f2b48a4235861d0c9e1a6c27085888eeb137c21b45ff80620404081817901fe3c840e0808510f20e4c7938065221602e40148023010203349098f390f2a1dd46ee80eb247e039c7918f2b1d060eec13a83010cbe17fc799845f1e6a48a42ed8e9f0c423ca2914c65d0c3a1bc434d45ff9bba17fa909cddd08ca3ccc2ffc5ff0865442e0118029010248e20bcc0230052020491c8f3b221604dc8978031086e3ccc79683931e4e177c03280ff1e42021443c81c10f8e1c948e581512e3a05e4741512f820203fc234846708c63ce47998f35225e5a22885cf3b07263c9c03280ff0062442c36386c12426119c88e8f32a427176c79d8f210382021443c8741017220243b0876b0c961ba479c81c101de008c0148081019a162c2c485250b1a08240be8f23071607ba885c103020237742db869a87270e4c88551e1a65618cc148510b805e099a43cd10b057200bc133910b23c23cec1668878a3c3442c15c802f24ad46566ee85e8a217008c793808124993d16379861f0d353b2e16584c70bbe50fa3d7c46708c63ccc79a809110610e6e3738f2303720cbc06780bb1e560b7c0408f2d067e3cbc92183bb07361ebc2f9872514cb4f5cbc240e5837203bc00193a52ea2484a034d72d1e4603b43c78f39037a0204034975714563cec234910d00424c5479892791e4a19dc2ed80e51e4e084c1658a651e6620c493f911d2eb60b4c2c684bb04b63cbc3ba86e925ed2996b968f230f1e3ce40de8a652dda3c7c263969a94cb3d140518f370ef2054c3e68f1f098e3dfa072c0ed0cee0394a8083631e5928ae16a80cc92a749e4792485b8c7619dc796910b277e0b3cb754857858e0a1a3d8d1931e4d1e3eb9380e709da3cccb968f2300d2020493c8f250f1e3cac98a97571e62033492092dd07a610e416a8f271e5e3cec0dd96472dda3c7c260969a8f1f45dc93c80e709da3ccc03480811e620f4c21c87b11e6a02440668f2d2d4e5cb479180db05ca3c940a88f1f0372130442784671e760b7c16d8f271e520abc138878e909f524421247b189da3ccc79884392d4e5cb479180db0112117c79681511e3e06e426095308f1f0a5451544edae2e10cc276873d8bf23c9a276d11d09be08a475e8f3a848346247a54229ae5a3c8c78f81b92eba09020bcc079000e109a061d6ed1d0502060618e832e5a3c8c0408f27036a3cac15e80db02f106d633b969082f3020479384ed1e720b0c0bc808500163c840e981d51e3e3cbc1148331036913b627681db1e3d13b60eb8f2103ba3cbc0408f2706621ec40dad19703690b0e23282c31e6506d679780811e4e030c74192791e4a084c0658ecb04c209c42ed8f2b0cee47d4a28861482f3030c74180811e4e01940da80b9224a5bb478f81791e7207740eb8f2f0f623c820bcc0c31d065cb479180811e4e08a49d281d51e5e05e4a3b422981863a0c0da812d02f312fcb9340c381023c9c03281b501863cbc0e781d903aa07747918f1f1e424e9479c80d7010a05e479982c3045244944178f2d09764bd499c8f2b1e620af413a84a3807e469a114c0c31e5e077479c81d5039e3c8c06b81791e660b0c790808501023c9c03281b50e4e48a4792822901710b0e23484611e7613b479a422981023c9c06582c3057a128a0bcc0c31e5e07547908085039e3c8c06b81dd1e72076478f93a501023c9c0da80cb08ca131c10c894b2bf2449479582c30e4e3ca491493b31e49030e0408f27036a02fc06582c901863c7c0e981db039a3c8479c8f23010a035c0bc8f2b0cee08a439e87652dea07ba39ec0811e4e01940da93cb0e723cd423484651e763ccc276c3e31d79) (q (ReplayFast.packedGroup 6 0x1d643e6910b23a6021c044800f1e523cd421685db04de188c1a9869a850b3cbc0978f3301de030c78f828525461d643e691b3015a3c9c0e384c700c621e41b691d323225e221b6c13f1e560b448854285815a3c9c1b68f2b027e0cbc0618f1f038e04bc2ab80a31e42041c017826b04ce3e4c9ec40ad8de23cac0978f330e7a3cec2ef876301863c7c0e384c710f2020414280ad25665db41978392850b1bc4795812f1e661cf479d85df050a1d8e0978f3301863c7c07782cf05a63ca479783310ec64a8a142d10b050917fe2ff8f2e8e7b1bc479580c31e3e071c0978f33098e21e407782d522161cf2378c0c31e3e071c0978f33098e21e4077813f0de23cec39ec48b23611bc609f80c31e3e071c0978f33098e21e42b6c5df2e5605e2245c08701123ca41e2c6211e690a160618f1f10f2071c0978f33098e03bc8d84179a6864edc21640a3814605e20bec1671d05028e0518f3b004600a40408b2c82f33cac09f80c31e3e06fc43c808500c60f143a1880b050a3c9c0be83311e5e0cbc0bc80a31e76020494d8f39076e04bc79980c31e3e131c0df80310dce15b4292852708a63cd21e2c0c31e3e0a14793817d06623cbc1978f2b02f2028c79d812f1e660204232929b1e7105f67958179050a3c9c0978f3301863c7c0118029010205f479783c50f1603340758e83105a3c8a1e2cf2b02fa3cbc09f80a31e76030c78f81bf010a04bc799887901de02048e984bb098e130479c974b1e6d05f60bc82851e4e030c78f80230052020406680e701d63a0c7cb8f2282f304fc0518f3b050a3c9c06181751a8a3c7c0df812f1e6621e4077808105c20b6c7978f2906620dbc0bc86f102fa11942928f390cb6162c2c3848b23b5028e1428f2701863c7c0df8085025e3ccc43c85df08ce028c39e8f2b027e217c1e28e8306621e24797473d814604bc79982851e4e177c0618f1f037e03bc04082cf05a63ca479782172ed60dbc1988ecb097613044228f391e6e1dc43ae887b02f9028e88580a287271f2c79740a3825e3ccc23382851e4e030c78f81bf010a018c43c874123120e4c795972b10be028c4768e828727030c78f82851e4e0f1479683311e5e0e4c04092ec878b04bc39e8f32872704bc799846701863c7c0df808510f203bc197910b0e1d0a160178393050a04fc4498f2a850b05d41c983c5005e0a1437847758b3216121e2c12f1e66030c78f8023005200bc040846708ca3cec79c82df237e48fc13780cd064a039c0848e83091e122c1cd95fa872700bc1c982dd2e66099a1c9c0c302ea35140178393027e3cac8f882d100d247d4192835b1d060f1406b8f2287273cbc2f685f3072604bc7998f3b0e7b119c378c0c31e3e02140df84ed81de21e43874393825e3ccc79d846701863c7c0df808500c621e40778031065e0db4795813f2d161cec794875d06de05f429293b4825f030c78f80311bba04bc0df8392825f030c78f812f0e7a3c9c79683311e5e13b474186f10eea176c197887901021e243c28795a5da3caa3c2c0c31e3e13b474187750bb621e40778031027e09d4b1b91250f091e2616982d91e563ca409f82751e2d1cf62fc877489db030c01884ed223a10c4245972509d11bc639e86f11e5d1cf63ba812f065e030c78f8031005e0cc479386012d161cf413346f18de23a0c3ba8031004600a404080e7019a4ea4170873daed24472378c73d0eea04bc0618f1f0bf23c9c19882750de23cba39ec0b1016a1dd42ed80c31e3e21e40778031223a12ec09691252c6e1cf23c2c12d097644722fbc0c31e3e008c01480810bed1dd601884328bef4b740768f2f24820cc4793412f803a04bc87e8e82825f17dc795813f006210cc2ed911d10f204bc89296b30e7917de0188433223a008c01480810bee03b44188a2b24925da2097c0c31e3e03bc25d812e8bef030c78f80ef006217dc16882d3059e3c9c7978f29223a10cc25d85db286a1d8e8cb8f4a8bef030c78f887901de00c401180290102377406680cf01d23c8c0dc870f010a0e4e7908105020e448a1b6c2d1005e5e02145d1d3050b0cbc13541798ec61ecc3c4875f0ee6085c198828504b20bbc1cc40c390f203bc0188ddd01fe04040818f21010a05e41b683931e760b5417082db05be3cac7978f291e4e04fc1b780650bee030c79987751e72484c79a91c908c2467a061c17907263cec16a8f2b05be3c9c06180ff1e420b8479782db1e520dbc10b813f10f23cb40a88e832e3a01fc39091df0515030e13a80c28bef0e4c79d8103020246521c9c36d02f203fc79080850206040443c8ddd07263cac16885f70f0a5bb4741879522423cca3cacf2700ca119c39d80d710b63c8a3c2c5f702f20e4c79582d11e4e019407f8f2106da021443c912f0e765bb479697191d0517de07f8f2102f20e4c79582d31e5e0b3c794836f05a23c9c10b8879239e0a2a1c9c3931e4e00bc08081031bba3cb41a2826b0bee5a721c9d72b027e0db40bc80ff1e42021401883931e7211a43ca8e8310be3ccc3c2813f01823a74bb0485f827e177c74e89528f2b0db403280ff1e42021443c874123121e5479988ed01451e56018813722390e4e018839308ce4c247994393827e0db403280ff1e42021443c87c700624c24799971f2e510db60bc80c101fe3c84081810110f200c40118029015e) (ReplayFast.packedGroup 6 0x17c479982171e6e1b6c30b82510e0a10ec79885d51e4a084c12d91a10e425a62128c2c31e72028c13742178be23ccc2ed817901ce3a0c0838f2b0cd63cb4099817d1e4e09d415e8f23027e085c03f96371f561c84394876b016a0b0c8d08797050a3ce412f83b907760cbc94c8f2e830305e40738e83020e3cac3358f2d026605f479382751e46060430a8369077a29da0c0c2170c2a1b6c79b417d818217cc136865d068a0e6c78f4179810206040838f2b057a05f479681331e4604fc33582511e6e1b6c23a86150b32176c2f88f391e660b0c0de8179098e09be0aa8f1e84a33cb40838f2b02fa094474181331e4604fc335821700fe1c9c3b5826e850b0bec1c281ea84df04fc0408475111e22342c680cd05c23cbc0dd976e84a343f40b3931300423cdc0a88f311d7a3c7c3c78f3309ce10e42608a8a82fb02040be8241ae563c9a099c0812e5a03ac741813304ea0606793817d85be17cca16413384a23cdc075813f02fa0904794872123be060479382df02650946075866b24e10906b968e8300fe085e21f843d1e6204bc7994181810246848c3814d1e3e0cc479782e107824a520bed72d1d0603ac040808f05b65af492e806f00be3c7c79981651e6e130403f92512cb60f12099c08100da17ccb2e93d71e5246d4792412f87b63af2083c66b2d2d03260b28f2c8187477c04082dd01923ca40618f330bf2512c79291b51e5609a4015883081930b7431d8449044e47848c940c385ba0e1c1eb80670faa1edc3e191df08c6022442380c3027e46d439c8f2527ae45fc2ed83510c9610b478f81bf2255030e23187b707ae211c29283870faa1f0c79580c30bb6192c21686450aca1abc332913f0ddd030e3a7802301023f648ba97551e4102de0de93ca81473c8c74180c301463cac33785ff016202dc0368f27019202f46ee83311daa3c9418982a9220a11ca061c0ad01022cb406140ad805a024479a845f1d7a3cca051c0a3010201b40568f2681873c8c7418f2b0146020406680c31e4e041c7978133073604bc9a285f30cb904be1978f2307763a0c05180b5010237742c48587025e12ec79081310eae1ecc1cc8f290c3e508c19d8f2c82673cbc1dd8e83014602c405b878d1e4a17ccb5090e52e4504be0408ddd025e1622083cf231d06030c0838f26825f262479a845f1e661804b898268820f020437b80a32e660eda061c0a3010202b64168f97065e4a6c79740a385be0b847938f971e5d008e018812f1e66028c790802308ca117c79c8f35005314ec229402381463c840618f1f10f203bc0118029010202b479c817d0266041c79d848b019a03ac9318f2312ae3caa083c0ad1e7204cc0518f210046041c9318f2a820f04bc79981071e4e177c0568f390266442c0be80c31e3e21e401180292e5605e40dc93311e4504ce0be81071e4e04bc79980c31e3e21e40c08133042e3cec2ef976d1e5e0b4c16c8f2b1e525cac74f87790f9a4f3c7bf8f3522023cc2099c17d020e3c9c0568f39025e3ccc0618f1f01de02bc09f8f2b0bee0b5416781331e763ca43ab85df0481085e0be81071e4e030c78f887901de0b8416d8f2f1e5207141989254830305f40838f27015a3ce40518f2101863c7c43c80ef0a763cd40448181042e3cec1708f2f038a48ea10bc0a31e4202b479c853b1e6a14940be81071e4e04bc79985df27a906060be80ad1e72030c78f80ef015e04fc79585f702661d443eb835282fb041c79380ad1e7204bc79980c31e3e020425d84c11e6e05f409f910b1e5616642fb82d5059e161479d8f290bbe3d2ca42835282fb04bc79980c31e3e130479b84bb015a3ce40518f21004600a40be81b9038a3c8c79793310b36030486a9117074a0604988417d820e3c9c0978f3305163cbc0be82d305b20b847958f291e76021c10b85df2e5651620bec4bb02fa122c1428f3a82fb030c78f81071e4e09bc796832f05163cbc0978f3309823cdc031887901021f1c392836d04a21e5413a817c84a3041c79380a31e42030c78f806310f200bc78b82511e52084c8a188651e4a4ee414983b9230a3caa1b6c257084601fcbbd426f81863c7c25d887901de09ba145c0c31e3e12ec0838f2710f203bc198826f84de3cec245870e84df09bc0618f1f10f203bc3878285825e3ccc0838f270bbe18ec0568f3901463c8401180290102021c04488d91e523cd429d80cd2bf6188ca4e426f820e3c9c0568f3901463c840978f33010209bc04380891e523cd416d853b1e76162c31185df293a2362137c0c309da3c7a083c28501863c7c13782d11e5604fc16e8f2f038a028c7908107020a37749ec86c72d390a160568f3904de0b5c794808710f20b44795813f01863c7c03182dd1e5e07143a187dd06a61ce43b280ef005e02041428f2307760a2c0e284bb0e7e16121a9c0a31e4204bc79985250a76211c79a428584de0b5c794808710f20b44795813f01863c7c03182dd1e5e07143a187dd015a3ce40518f21025e3ccc14284bb09823cdc2cd8873222e3cd42928846850b09bc1688f2b027e030c78f82dd1e5e071416b8f29010e21e4077802f051509be0518f21020e00c400e8023005200bc6ee826704d217b4afa40ad805e02b4793828505ba5e040568f27050a0b740618f1f038e04bc79984c701463c84083810510f203bc0178ddd2546)))) (q (q (ReplayFast.packedGroup 6 0x46dc1c982e51e7602b41718f2f07c6024402f8f27057a04fc0118ddd24fa10c425d976d1e3e136c26f822d0e0200d401b80ad1e5e001c799927d00be0e4c09f80c31e4e0af425d976d1e3e137c79c86e9039201a4741827500c2227c8d340ad800e3ccc037808127520aa49c2405f800e3ccc056805f1e76118c9c28f3480bf02040038f3300de02b479d84631e6a46dc1c980c31e4e0af409f80691d0609d402f82171e5e4ea4bb4927c815b032479c839301863c9c15e813f00d23a0c13a805f042e3cbc0038f3300de02b496d40c98726030c79382bd027e01a4741827500be085c79780071e6601bc040846908c23cec79a82e1236d017e0038f330046020453c814109be0b0c79c40078046020400380b500be05f425d8a790281001e0618f2701ca0e4c15e80691d0609d409f802301021c1421e8f370302001c19780c91e3e0504268814f04de3ce2064c18100d23a0c1c980c31e4e09d415e80e5027e1c1421e8f3703720324791400781863c9c07280691d060e4c13a82bd04be468439087790f6a1f340c0813f020e3cec382843b1e6210f479b8ed500ee3c94003971b085a3c8c25d814f1e3e071c79c911321aa197c37386488303030c79380e507260af40348e8304ea04fc011808100be05f425d8141065e5cba072c5df01c905f60c0846502fa3ce20c0c39301863c9c15e813f0ada03920bec0691d0605f4ba9846e82fb0e4c0618f27057a01a47418275027e3f7c072405f80be03960838f3a80bf03942ed80691d060e4c0618f271e3e0af413a813f01023f7c233856d087a017c78b84bb098e3cdc7948f390b3211d42c493a922e503961c980c31e4e0af40348e8304ea04fc03081071e76177c23388d92efd030e06182d705be039479985f908664e141f3862c81cb030c16b8f2905be3cec072846705ba3cbc1c9813f05ca01a47418061068e05f4792878305fe06041dd865f06da3c8a1a3c0691d0609dc792817d843e4e6a072c0691d063cc421d834701860b5c794839305ca03947d897671e4903960348e831e6210ec01f834701860b7c79d846705ae3ca404382dd1e5e0ae41c980e51e460d4c13b8f251e5a05940be4353827e01a4741974124650d1e06182d705533cf423840c380da0e4c09f80691d0601840408ddd236e3cd404482a91e66030c22f83d704ee041c7928f2d1e764f5c908878d068a0cec1a382c10bb617b47978f1f0d3607143e391cb084e10b4421843d087612ec79c8f371e625d4c36d9474855301b404080cd005a5d62061c06d010211240618f392cba033415480691d0611d4ba9888e8553041c338862881870e4c0348e83018610f40838f371e760d4c16083d708be022409f80691d06018401180810f8e472c1cc8843055210b21ccc2c1027e01a47418061267e1c842ed8a648187117c0448393027e01a474181071e760b04061870b2466176c01e93d71e49030e0348e8303923cbc06183be87274b94795436d80d23a0c21e84750b463cda1a9c1bd038e3c8c0a78f1e85a345bc13442a9ae7e1e42145d1ff22190a1616087c680d35bb4b969279020e5c94034816c84df06f479140e59e5a039479582d1058a021cbb180d7065e01b404083451e3e09bc4378f53274a023493188312a0d09be07682d101021ebc92080ad1e7503961628281010e5d8c06b832f00da0184011808105ca039413b8f2d1e4a5d9410f826f055201e41428f3100ba0a2a154c06d004600dc01f8f3105173d7c8f98f3508be3cca137c3bb04dd0a1621d843f05863ccc79b8f390bf22292137c02301021c8439387ad0ed60e64128d6052ea23c82072d763065e3cac09f802301025ccc79783bb04a23cb41a2834706763c7cba180e5153d09467978f29011a3c841b7888a848303049eb8f250e521e5c1208f2f04de3c7c1a2825084df1c841208f2f01824f5c79287290f2e1d3c6ee81c504a20cbc1a3833b026212ec260973684a3439479480eb1ec63c8a120c0c127ae3c940678081067e43949438f28845309d409f9284842f3c7c0e2923c82fb119c79b82c1027e10f40be8f29010e085c793972b1fbd085e79b843d24223ec479783451e3e13040e2953082fb0b0409f817d232609020bcd385086640741f386110ce2189203dc43d087e3ccc87f8f3080d33cdc79d8f2502f2176c0348e83007a085c7998467087a4364795813f04ee3eac03d8f270e42477c3e191b508563ca4260973d2d15085e79b80691d06176c2fc8f2704e6514c8d08721042e43647954217827e5a62034d72d21fa039c03493131e46008479581511e620b0409f8f1f0f1e06e479c8469097e5244a2a8f330bf244741148f2682f33c9479b8f3b02f219dc79582c1027e085c741972d21fa039c9898f230042054479890f91e3e3ccc0dc84c108ce10e41e9884e842f19dc795813f1e760b04338865f1e6e09dc8dc8f2902fa3ccc10b93850c49085e2de843282f33cdc792817908e1060601e82c1027e3f7c03d8f270e4201b48ef8081058246d47ef8f292cba3c9a0bccf3b019e03b40738f2b1d060b0413b96990e421c9c8ef87f9236a3ca40bc8f3302fb10f47ef87b082f343fc21a93851e6212ec80e843f08da18342c686cd0a1904ce2f890ff1d7a18341f386310bb1041e0bc80e71d06041c795866b1e5a04cc0be8f2704ea0af409f81810bb6) (q (ReplayFast.packedGroup 6 0x1f9c051807b00de03241ca8e8b0aca041c1ba8bde820f1a1c31c86e50a9a35946bd95571a91032601183b110961f9c05180c39946320caab8c9481471b1c0618cb080f71a8ca40806f0046063435187ab0fce01ecaf780a306420e5406484f708f2457c468885d22f621044248129024e15942d587a106660b2c1ba8fa32c821004088874523be1d6c143817b06e1032605180c38d8e02ce1ba8bc681471b1caf78cb10fce021c64a407b870201a2037c6c900f601ba043c4f729a501ee364807b18ae008c1d8884b0fce1b1c6228081187213dca698c30810318cc97f407b80f618e497f86c918521b1c01183b110961f9c6228c392aae30c203fc6870dc901ee364806f95d20e045aa406986ee2db2011c6c117ce1b0463c401585c24f02007c0db050900360ea90ae80070b5433783148003000406180028017515c8ba400786d61b6c0b54003ad4e3caa000c007000603ac000400381863cac0348e8304ea002c7934001800201a40068f351e460054799800f1e3e3a0c0118f2700061c843a791a124fa4e1425d85db2ebe20ba006c00f1e3e01a423184610019000e79180231e4e003c78f80691d06030c0038f2b0002005479980cf00ee01bc0018f3121fe4ce42ed84bb2d66449441740238046001c060973900d23a0c0618f2b0046001c06780c101025a64394879700f63ca47b192871e5d01ee0118001002a3ccc2fc90e48017030c795800100d23a0c00597208047000419780231e4e003c78f800700d23a0c07580ed1e4620b47954023865e005479980b5001e3c7c00380cf00d23a0c0058f2501da3cacb4c87210e9e04c425d91f6802b003c78f800700d2119c23280eb001b3cec0518f388017087c00380c104d2512c2f982631e65000600580011e4e0034b99800700d23a0c8bf8f2504ee5dd2006c0c900160004793800d001e3c7c00380cf00d23a0c03091a7000600f43878f25065e01ea006c023010237740438089010a3ca479a8f21044e450c8ba86330a6a1b92000c00d0016003c78f8007019e01a474180c31e5600541dc80010e4e1ca4059876b0f2e3c8c17d81b9070a5812000c00d000e033c0348e8300ee0324000807e81670f047964015801a002c0078f1f000e0054059807e8193001c0078f1f016706e47d3407f81863cac006800f1e3e001c06780691d06018439c87c7234e252c3908773000a12ec03f825b0846176c21a8f32802b003c78f8007019e01a47418087010a02cc7948f21113a1dda006c00700d20054741400b800e5dd400580691d06003413b827501923c9410f8f26801b001c06780691d06003c78f8f2f038a0034a418f26801b002c0348e83001a00f4792807b843e001c0608266801b003c78f8f2f038a01a47418061000e033c00691a680df01a4741803f00f500360058f2f001e3c7c00380c1010e00040068f2900de3c9411080c900f61c848d080e50f1a3c9a072c33104b1032600380c100d23a0c13a82671e4d01ee00380cf00d201dc741406f8016003c78f8f2f00d23a0c13b806f1e4e0cc4443406faf06002e79780072eea01bc0428f2100160cbc0078f1f000e01a47418023010203ac79183bb2ea247e2037c32f001e3c7c0e28007019e01a474180610e721f1c3b291b3001e3c7c0e2800700d23a0c011808101d603b47918f2b23460eec128401584ea5dd2007c00701da01bc0348e831e5603247938275001e3ccc26a84db09c63cdc00a8721000e033c05e80bb00d23a0c0118ddd00fe5a6403b807b1e4a00dc217915c802b01bc0078f3309aa3cdc79580c91e4e0af40348e8304ea001c06780e5002a01ec3b585db2c6d03960348e831e56032479382290ed20056401806f001e3ccc26f8f3909aa3cdc79580c91e4e0af40348e830976001c067806101d63c8c0de858f016e07bc79a8f2d07720eec79783412b3e1b9c2b584691e76195c9c2400f9e56032479382bd00d23a0c13a806f0976041c39087c32342003c072825b002a10a2007c1070e423cac0648f27057a01bc25d80691d0610f479b80e509a2003c79c410780d23a0c79580c91e4e09d400380cf2e3e01fa064c06f000e03046ee813d01923ccc26d84e328850326037813d1e56001c06780c100d23a0c06487212d325ce2064c06f027a3cac25d8007019e03040348e830f863cb4b8e81550f1a3cdc79282772d3209042ed842b08ce17cc79d400f88ca1f0c00380cf00d23a0c030842d001e03ac137873880df008c04081412e8a01bc79980e501863cac15e80691d0609d40378f33004602040a08a79000e033cb8f8704818703b400340ad86ce4452037d74d004602040a08a79065e001c06780691d06377407580ed1e4605cc795834506820d2419e8f271e5e55d413a82bd0376176cb97405f89f614046804007820e001c799805f0bb610d40568ddd08e211bc338806f1e7206f48838f2280df137c2ce945c80bf3cec0038f33010201bc05680c927523ca40618f2700be0e4c15e80691d0609d474f87790f6a191432f8470815b02b479a808902fa0e4c0618f27057a04fc0568f35011201a4741806100be001c79982750bb643fc2518f3082fb017c1c980c31e4e0af40348e8304ea04fc030977e81933cbc04081c5039206ec78f8f391e464b1c26f91130b3a45cc2c440ad800e3ccc9c285db018602040038f3300de) (ReplayFast.packedGroup 6 0x1b0c98f84e8858b0b2416290629acb1a4c2754d4f89a24c7c9c74c5fae2a317a6a4c64f1569269e4d38375070627426a2c1012ee534f622c85449a030e548f44cef979232ce1ba8cb299bb33745b48379133933761c18375138d326e1ba8c9a989b1aac3528c4c99b7045c08f8034913b06dc44e471f8b6e1c7a63cc0eb0029315e27a94f8988b06dcb324349807e0d22072c2c901c930e635091ee9863117ca3947b58a9e1ed21b8c35106e10a8e151915a9853165cac94b038526336a001c0ed00052a7e06896928dd70c2c3754a958a265b3a546c4bd2cbd2a2e0c79658951318bcb26406d80da5972543c3632ce929e631b8d6a8553152c9a841a383460aa253bc62f2d7d29c623f91448317074c0c54a6f81c64cda152c22105492996078924e945718bcaf249538c6a537a47bc6bb278d23b608e95c08233154c08c45bb864616ea46fcd3d1a9e15746a448d19dd2582a467c249049a08849f348b381be4cda458c0df1d5505f629d817c913f01648ae489d81a6368a449c1bf2d59223e14b96ae911b015c1ee841291171a447d4488783921ba49ee487b85ba09b23c1c5a909ee1e0a43cc3db082521361ff85012dbd203e2828591101a203c40b884d294a459a26dc4db056d0ef61de93d090e7510436a485fab12437a42ec5110c9645c242dc55d2389213e31b92fe8f4b1e9419948478d6e108c2d482570bc921162a99154908308041e748338d6a23da418c6531fc520be103934a905b156c8e248138c6e0c2c26d8d6a8de318f437847838f0644ca405c6a90a0244f2401c6b70846592a3eac6b92b2d1f2e1b293608f6b146c25947b3ac7605023d8c54f0a3658ecb4792d109651ebe45993608f5b147490247ab8aa25bea3cac50323791e4635d93868f1f16a4abe478d8cd653b23c5c677079d1e2628b84e68f0b0ffca698783a93e17123bdc54f10251de628193768eef547c94947718ae253b23b1c10d09411d5e36384ea8e8f4c1c2a1473f819a15fc7a3473d819a15f62be8c2c8e3f195c995862d0c66403a387d1052b260ada385c101064d1c16315862505b61972378c8330cc11bbe2d191c28d1b16bca9046699a824bea1aecac906ea2bc21adc35b06ba0b74168436fa0c60dbc83646678b520872325c47f26ce12c402d841307b6051c27546238c6258c230fc375160518063bd827a8bff2064abe45f786ea2bd22b9c41b09d515b6834843920cd15ae06a845a8ad30d9c9ef456789f6383a295c5530365136e124824d0c6e48721d9d2732579006617086f709b607740d7856900320ecc04696031d7d0ece295869f0d3a1a8436f80190766136c2b481b305c21bdc0d7840f0ada159c4c492d90ad6479a2b6c6f703ba0b84afd853b25b20edc2b5c363079e4ee4a44456781f2237a295c2e103ba1bdc1db801907661bdc26d81af0ad23c542b386e50d9214ac34d83392c5902f61ba8a7080d70dd4537402799ba2fda012cc8906ea2e7200cc0190cd64aea00cc2e103ba1bdc2b4806d00d617bc00c868d2c920eda00cc56909b602f4372863327ee136c0d781b3004e006401280f9011a56f437b81dd05c214e42f48339076d15a617086f717f5159e95792ba8a57199c98d44ed837207b226dc54d0aa23d621d9c6f703ba0b8496d808d076606bc8a3854d0b0d131633486e4894756e4b6a8202891717ccb404459830606240eb853e87c30f842008a948857024c14b8f5c88532e3c213c3ff1721100654483e107ea2a321f0ca8715110f161b18924816b193c7f140b18a0e1fd43fb87c30ed2109405a80b103d90efe232858f097a1094997850687371b0437e4399a5221bf21c9c7c50e461094058807886e307649d6436d87120e54677435388c2163c2b44349887e595c8ea8dde868f03cc3a3434588c24ec219ec1af00a606b20d8c05900aa06c217fc06104ea0af48d342e381fa52aa16fc6371d0d0b5e07c81848587014ca6d42a981be0a1602980a48503193c98c426f9b223062131d1010c55096e2b98c2c84a3094412d8ed104e63ffa12dc27704e23b3a128cff51d9a09d47f942418c9e1bea114c6d123f609ea113c651019908761ff85c4842f0e8c97741fb8bf24e120c0c091277505f60eb8584827f1a4434c835a82535784313410786160f22064c63708e102ce317901d07c21892051c0ed08e901ee289936680df18e42ec40238d8e008c0598cb08047028c03d855300de008c3489205023a13c406481070aae14fc348807b11b60f7408e89150aa6233c094841300ae547c5b6838115f618cc0d982b7056a0b3c0fd41298d761b041c8846c820f008c037807b0aa6028c08e8691240a13c4064915f109243bc42587df11b60fbc347871f204a18ec63781fd16da06cc0498057192a041c80e844908b1041e209838108a22bec31986248193457c42490ef10961ffc65e847d0aca409463781fd0a5606b2051c07b00de008c348839501464814278885d0aca0dd45e940a380de008c1ca807b0d22028c061885c814701ec34880c300f6155c76081750046159c03780a3072a0c8435185db22be22c48bd884b098a1eac420837706e208749d7865f0d76185a051c39506421a44061915f22f62174425863b0aae1eac76081750145030e278920481470dc4140964e80f7008c051807b0762580442587e7018501ee01183b11096))) (q (ReplayFast.packedGroup 6 0xffc42686790cf645b42e242c98ca631f40568c7b0592507c2b8846c8593322c64291ff17fe15c43558af109e21eac1644af1aa1e4d5a4a7c23d129d2a3e2248a76948f16dc9ac4653a3fa319230dc6530c3521de1ba8a468e1f22f428a88768ca70ddc1ba8ac88c372bc41c08b6287d70dd4a4740f5adae3562056c0f507d602b445e86b90d3a193c31788ef048253b41d383a506e208bcae1830b066214a42aa93310e1e30a499a8fcf1e7502b605691e08a5322f49a2422f85b208bca5c96a2815b478c07a83eb1aae0ffc35c864f02560904a7681dd06e20b641d685290c3602b4663461b87fe51b42e58a8f047a2e6a294cc81190e51b4056c81d0fda480427880ac86e34ba48d18a8881eb03d48ea412b917a50a48b981dd0ca61b0431785b714ee3cf489694b908a64ea4a4e93592dba008418696ef246903d61f580f50c9e02d430986c10b6e29dc8b98453225a0e94019951881eb186c672861b23b60fac3278ce9081e0ffc23d8ce30bb61b042db942914ee45cc79e855708a6112489694b903ba0b642948031293a5b748ba83ad10020dc47378e0d1cce386419787e908ce03d40df812b2401338e67483ff07d6193c8078ced19d61a9c3c18ce3109a475c673500f86e6186a674cce90c370fac6428c7d1902322c1ff928b18fa193c05a861b2a9e2ffa420c8bd2bb20e9c42095e691ef22f435c95d9074e3d1c420d63510810fae1f5868b0d221a5434c861729721844b6b86571e461c7c85291f3201e18cc8a192fb2cce23da909c02f29e14846a87947a8c3731f4af884f723ae31fa1f5c3eb0dc6186c30885b71e4644b4902461b87d61b84371860d0d8216dc32b8f230df644b4b6e43eb8c3644b430b845307d61844902c69d0d721a6c32b94cf2db6452a8ffcc8519162ffc64186ab109947ee1ba8b908c37186c8f98610a3f30ddc1b98b06a3e716dc32b862ca3df27748eb51e1a3c231ea672c37319c9478e8ed8c7c9aaf33a4642461b9aae478c34e914b0c361b9258cc3771631478e6ab860d214b1b0485251e186e6337a8edc37319c133a61b98ce8a3ab31ec8e9c375171d44261ba8b989aaf0b646ab86df0c664424b544d57a54e1b9434486250cae1832055c0ab280a01543114d2f9a7234bc6ab51cf917a3ea4b388034a39315242b886950d1e14fc30e91baa38f22f493951c5917a15c47be89dd237546fe2899378a37715c437c51b987fe33828d1c5bd08a5468627d913ca33f556c3304925874624928cbc5710b490b262a4857109e2169416491c718fe13dc63e51958af613a28c8c657284d403e2db86330c5a403ca674f119dde177c7884d658d3235928c4c5570f55461e429881110a21c648bfc5910cc245ee2ab9550a2bb13ecb64493784ae24da83fc25720fd456e172937ca2ab1554372514f8a924aba8a2c54b26dd3efe1398fbea27f1494229512f8a4a05ea895c63925fd441e34f8639220d445e31c95c6925b1fac2d4892ca1f343e4821510ba08640ac87cc5df2091437ea7485a92aa942be32b949ca13709dc7795069840256d2809c6250c560b6cb545009a06e1b6c81e4fff8aa612e2253c6a12b8a129c44f4fcd84ae406249ec3ab2da9128e25195b926310cd649e83349b7302349b14bd3aa8a36e45e94f678c664caa7a6d6d324f90a5614a8f4c9077404c7e6883b1ecd3fd634d85378a6e52e27f9c04510f931363548c4c9fbf439c25b4fc9872a31d26a9d5631aa53eae66d84b4880f126402484069f53123c24680349d871bec2c5412b9d8604aa554c4f70a022aa276bc1cf041d25e603180671f9104c6233897902613b0e26089789d63013c12649eb8b623b5438249e1894e44624eec6fd18f216924edcf1b2a9a17624ecc6bf06ce276427886dc93b358ec4f0856913ba22a44ed89d713b22794758913326be1f9c4f5880d0b22155cb6b4eb187f63ac24ecc56913ba22a44ed89d708461f3c1fa89d891530d9c35f88a89d63181c4f14d7ba9aa0dec6bd49a986f20dd44d44c33951630cc79c4eaf9d623b0c0dc8eae866318cc2df828f0c4d0a2ebac85f900660a2c060826881cb07141988ed701c93e9e04790089adb12fc4494d61818211c2696cd2d1ac20fec6b64ecb817e11d24d7cecb135e27527cbc3c9079e081c00a4db997ce15945e34d9d9b3a36e27c9c55b0ab2351a7bfc5030a022c727b1c3830702478a20bc051082d3d4e24384e89e3315c4a1349838706260a4c6cf1913a60ddc4c64d4d967e35327a5c6fb277a1bf279bcf3703553cee0d581b30a9a582279cc03b01ae01da79bd45703153cd6618924b2cb51f3e27a91350f9e1102799c5a922cd3cc636285710df93cbe305885d8d7a2172796c2c12d0a4612795d54928c93ca602191bb0e293c9e6868c8c9e4b14048a74f238cae4caa790c01b2d613c7e822909b04e241d278ec27507c1282e04582ae93ef282c28189f69e2f00c401081229dd310cca464ed58cb24caa132c2652549368e6d187689da344b4a5c84ea9d9f04fc16e888a9d9726bc9164da3a366224a4d7cda3135e27aa760d1312a9926be1ca89ae9d57034495a4e9f88fe4e42741d60716ed026e069809a9bbb0c5c1574d6b9ad62dba6d1c38b071226f21adc69706b535ee1c189d883d32f7c4d181e9170935ae1b98b8493a332a44e8810d16e50b26243857b1e3a) (q (ReplayFast.packedGroup 6 0x421292ec3751779344664f84fb19452836b0e8b7e80bf017c68884f71a0528065068a00a4af53741594dbd8ab236f292ac5b31dd10aa636283ab055149461b9837b16dd493e1bd951aa49b1524372424b80660084125524b803a029a6d4c13f05a136766ce8da88afb121c2be524980660a42923c1f30795490e0b68171009a43f2513d24306ea0e045134d77abb64c7c6bb524394860ddc5115241aa52293a91fc0bf0b1148f635084810d3546862ae91a0a4771a8447d90d6a473563c6c25237953213ec54e523580aa06aa84fc3a901992a1616682c1213d13be34c834f09dd0d4652d837b15090cfe19f835102dd48ce2c481d70a8917f634a85fd09dd3a7e5388e9ea11b42342594d0d8d4a343274fc4131d3d1dde2408776a45b0774066480b8aba202a492c363124914ae08e852a8413082400a4cd786ea335a09ac325026947e61d191f88eef1a843bb522986fe0e0c5c25205874203328ffc6a5185e0e1c8ad91eaa3131e8480c4f278a1e3a7a69fc56f1ea534362ad913c98cb237c2ad85651a7d2ffe2a6938e9733147463243eba4320fac2a9861b0d4210621f5cd5d015a4a2c5ff83eb06ea2e845c88b9916961a941ca8c8d09e230bc6b94c8d95e22e3a5ffd28b015a321463e8bff16c632343588383076227044258d0d19023c9c27884f72be231fc2b787aa9e4f2bc463d4d0d88f645641ff8c7a8f5f08148a387af0f5530be8c48e8a98271964066436d985e0db46094c658aa207fc99381ad0eaa062c0b5436d985e0db46324c2f9e4e0e246868c2e81eb03d4995422f8c9e18bc1178240a3fb0fbc46d4b1f87022c7a806d41f06c615fc183900ca3f71b0c2bd86fc86e32d2c1ba8bfe845f08bc1b840ad815a48628fcc6c506c646da8f9c47d2de5444637182b693bb277437c4f4b81824442451c3c31e9517464518e18855315e437e40ad815a4a2c154811d0aa61a8437281fd03661744348868f2d824aa402b888d1526177406083cd05221bcc31645d18aa607f40d685d1090212148f945d18aa607f40d993010d421b94b6092a90ba2015c8e385dd0d360f341d18326855302b408e82a8a3e7582478a86fc91db5824b6a91748deb58241e642a9a51602b42a986a10dca23b434896c103fa06b40d980a10556223420983cd00621bd4154960891db4a2c05685530d421b9447684812d8207f40d980a10556104c1e683a32ba523b694580ad0aa61a8437281fd035a06cc15583cd079e0e9cb048939006223b28f7c579074a350a8f1c11d0aa607fc28e81b316623ffa8f0c6b913ba53b2533d54b172d23b608e8553096e23b402b841290ef21dc533431781c20c5a0fac1f5019a038c99351db8aa61eb408e851d03fe169478a81aca3ab0e0c4d849f1870627c28e9c66f0dfd47268b9861293db0e0c4f650dda1ba0e0c1c28ac8a1bb265c1c0897c92671eac2bc8932917b08ec7ed82ef21b9129e45e84a69fbf22f47ef4fa7917a3e9a6dcc8bd1b71471645e95e69f5322f47d449dd917a27726a9c8bd1aa53eae45e8faa9f2f22f47cb489f917a227a7a5c8bd1e95336e45e8cda9a9b22f46a6473d917a1cf263cc8bd18f11ebe45e87ae8e7f22f439f51b7917a57621d9c8bd0765060645e818085c722f417145b9917a16e2187c8bd061d089e45e8226894722f4251516d917a46da873c8bd27312cb645e8b2c802b22f400a50d7917a57d2807c8bd26a9403645e96d09e8f22f47a34f5f917a5b2a75fc8bd2c69386645e95b8840722f41014d59917a3d7a6abc8bd2c3d2cfe45e8b3e9a8722f4ad94ced917a3afa08cc8bd023133a645e941899cb22f49244ce3917a4ea2663c8bd21ad322e45e9246991322f499e41f5917a07d2614c8bd269d2c6645e9330951322f496d49d7917a4b72499c8bd247d0c1e45e8306819b22f40664035917a00d247dc8bd21cd203617b86648fab22f435c85750a2a47ba3c1c5bd2acd1dc63b889d707062de23b8c37b06fe265a164cb9b070627ca056c0ad07d60b2207ad27d0c0502b694580f5015a1c3e45e854d0c9e18bc47792af0d0e1a2412086f90c4a56e429d8201201a41a4b6181ae8cf3193c2b891bb239249ac34886c5151221942a040f5859247ec3ea87710c2e0b2405680f50af644241b4911509e219e447d89330d72210458c46798aae0ffca8787f10e1e350ca6987eb10360874a3685a727b6356420d8657299e19e4902470faa1e20343f883ff0aae1ae434e870f0f0634fc3f5881b043a51b42d393db1aa2195c20d914b299e5b7433cc5370e3d03d630b8771203619e43b886170faa1ae4164938709e203d48e948fb86f227b207ac0f51a861c3c69f40f587fe534c3f5881b01ea51b438796d71aa11f563b887d50c2d03d6a3680f48f07534c2c88d3e8ee3185c16480ad0d3a0dcc8fc83792b9e275a33cd109059319e4164928b14ce02b463e8c8518f62d8c11e877119060ffc53385cb102a207441087ed2b0e31fc2bd941f0f062ffa475c67f04391e0ea7694290c761e3c64347718c9e1dc233cc2c918fa32140568c89251631ec35c86791906531c387c3ff26ea203441a85912ada198233cc3ff0d7223ec2b885490e1e471463f84f122661fac40d946d2dae321a164c0ad190a0b249458c8b18fa31ec33c8c7d07fe322c2b885492852321c3c188eb18fd19e664195f10ca7) (ReplayFast.packedGroup 6 0x312e35a8257273a3f6a182c63701820c1416c925695731b0432b91910df60e9c2c246b78d6e312c3598c608d6f1ad435b8da6869f0d3c55c8aad09e62a8a901c0ed08dd471e327964f2c2a43cc81982909433286450484f3142146ae1d38182a33f467c2ca51a3890e5342697cd631a5d3b563278ed504813cfe31586250cb643ca000cf3f23560002887c28f16711c0614891430196196c7618700a02758248ba81d70dfd18a631391a30c513e262bf8c2c9dab4b8437c4a2b80b616c45c194e522620b8c5154227844e189a6d6c3f507f627e26c8c52f0df1316e8498c5a8bc716a42f14d119a2213dc2808cb09a3f1b0c6a4822e87130e249f5971098b7471c91e425b84b603324aacd1f18b6255268fd0c51e1610f48634cbbabd650ba62dc43f08723c3260ac5b71daa43cc3154c0198020e541c78c66980330041c58c1489131224a84438999a2347c1c48c5a84df09bc65d47a59a8a55da376c6b10dda1e94431426f84de0e546c88c6a9adf1114a4586ce96732ce41584d639ac635bc6c64c41988257341c5838f18050fb634b869924fa0fb421b4d6f87ea0fec6b74d6387ee0fec6b14a2b8c4618c46ac901292b718bc51586248167356451580b288a300c42a584511a790c5606580bf06292556787843b219525269018dac9287250c4a4895b09e62552378c6ad0de13e1e31a85d89d3f01348874d859b0a0fd46b44d5f87ee0fec6af450f8a1e3c9c1ed8e9e953b2a742ad8a9a9f033784742843b1e7e00047c381911f013e1e7c3843b1f11105601884149e773cec1e6537787f64d7a9bac64d148d4dbe317864d01e93c16b45848b2c9d24ee49d8f049ddf3bc421c8eeea3e3188c6ac92c4a16349f42f8901c81d303a485842db85b60a4284dd1f1274e0f32771d09b28d23b8c13a903ca13741ac84d9030a44f0af49134ef3a0563d5414c906298cb3194779522781b209d4180c301244e01da991d099212e10ec77b4f93a64609d4632d0830876422246fcc6511be3e4c6aa50b5807600e400041ef81ae07ba1f6c3ed0a8d3c1678290b48fcb20843f250bbaad21992782cf05087642ea9b3c3fb2ae24f221f6c8a507d945eea0b917b28b54d8ea6c946c8f9f0fd43e7536187ea108c3e753598d9634fe28b813d1a7d4d5e8078b3f21ed4d5636291ba8e271aa435295a2898702b45d043d980ce0f6426187129a0709dc7bf4cf599ea0ffc68151398a0a165489c90ea9fbf0e044bb48959fbe22529a8cb4906ea2ff2605cc031812302c3298c00a69f0dcc5a351978a92465a8cac4870d8646529a2c755056d4d0e2ec869509694cf640b87e70b8a4cc633f849e91d723ac8ac51998cc216542c886652d0a0b040de9198a64b13dc5784fdf848a3f7a98dc50315e14c66047808b05694c463aa8eea93bf0e0c4ef51b98a062e727ffc3f723713e0ea5a8b8094cf3e0c64596e3019925a67ff84f712d12816533850509fa2f1a4ffcc7d09fa327a4f7c9ff140a108c4f75309aaae2e52914c755262a0ada7ffcbb509fa2e423d6d229176a13ec5dc451d823a07fc2a881b301421eb428e94211ffd4c1e00e8140a6030dec52052fbac2a09b297bc257170d4bd62178612a41b09d484a51a7a9d64c8411d8ac69a8b0dcc1be8af28b0316040664d2781a2349a2fec68f0bf913be34984ee8ca71404329488f81a2223a4f0c1d5030d0f7e1ef89e0869b0d346a24f7f80c2469a17fc0d905fd349e022920c9657070cb3b4a658076299239ec4870e7910ae172842a86a706f41a94b2181b65d3a403c465100d24e649c8d2696372c6c59043eb8d9a0faa58dcb1b1efe14145954a019402140427d89fea5e318dc9814d7987f60fdc6474d3b9af2351c27b8d3a9af313f42818d78a5df2efc1ba8ca8a5db0ddc1c08b72a5d7386498c52e5a5ca2b341bb8b66a5cb0e042fb524fa49e54aca8d4d059a0a2eea938d25129962e22928c3732865346668c837b17bd0c669288c7106ea2e12153c2a70631264e938899312e94b7652885011495264e1bb899293030e0c4c052298a0213dc5e34d9d97c614045df49e3a45253cc4f14d959b2a3672947c581251d4b6e5ef850117754b66a618b86a5a70dd41bd8c72983f0dd41bd8c70962f2c5c60f44a3894602fc1008ceca5a354546905239a9ce48e295ec6ab29f531263538c48a5770e041bb8b6e92bb4aec4ae838112bd4aee1c1838514454ad61c28b04a3bb47749d14adf95be0ddc1ba8ac295bf2b7c1c08b469acf33fc1c48c9c95fb2bf45b7837715a92b866b38bfd06ee2b82959d7031606588c563488788d2221a938c385158b0de456244c988f21322624c6a90d56312292ac13724a9495e92b82b095ff2bfc938529b81be0aca580cb0125354a8e5ad8375181d4a6e56c837716e54a6607194dca52b48045ec4095812a04340004afd86ea0e0457e5293946e0e0452952919d7e5112943c05500b206ca942c0e305651e2609e8788a4ff0ea432a9448a477102c91d5273ab7e4c7a938cad706ee2dc257fc38106ea2bfa580c381160148de369884b0fce1e64a4b832c817b02f452b4aa9818211ca1a7caa9246d0cee19d834f02dd48ee2d7840d2475365e8af884b0fce59049008d96a05311ac9784ff18d3e16c46c44f759eea3fc40c890288253464c094526383c2515a930cb7f06e62da2842c2692bc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3a059c6231d821c7c4bf913129ca16c43668615025202cc4ad80512202470c0b981691a9e148a094c71f0aaa1b3430a80950c6216c431194e5025243fc898871f0166256c02892530a6636fc43e49538326254a1a7cee3069d21f6366887d1ea24e3a38fd3b5012a1c7c366897f0c62188c34f95a511660c242d8924d170625f44a98ec10c2a48a4364939d27fa0e841e18c130c06409c0b448b3856e22cc1e7497d87463f8c154929118c1254e2d886230d3e29e4459805712a24d2c4a983390686489238fc97d0c621a7c926871e93030e8c36291b68e3f1b3431186598b6218c430a94e50e3e196488082910c5525f6819897d12ff0d8c04a497d9ea24fba4bad153140925ce31892fe92c716c49ce90ae812b258c04a896508d91cf665e9201194515f62be93c50e7a3afc14682b092cf0dd457c49658c6256da4b1c193012921f68e3839090ab4a545df476395960ddc5b244a195a20ddc5b541e597722ea45cb83f52c5501a60348ad28333214438c884b0fbe4e8a0c9c6230c621a7c488919e812b07940c98095252e188c43e8980812b12840c9819903ca181494b862307de3b0443e94050ec6140c4d88c25012a2b8a3b1c76310961b3c353838313751d8e3f387631fbd12860f2819913224a5c311887d13c106660c988550d560794302929712c62594367884b10a2212442987e7104e1e84408862307de21f425091330936480433f8683034606644d089a512be26742c882572afa352419986e91355066686e93ad033244e24b2c6cd1ae5258e0c988550d56079494b869f0c460fbc43e89750d9e212c3f39201229e068a43eca6f14f1215694b83b910aa258c1c1837512c20e041ba862307de0e0c97e89c110fa270a4b1c5030a0227c242ad29703ca064c31193bd0c0a21544b2897290ab140c1c189f312c627dc42a89c092cb4a5c0c981e50d561b3c425838310921e843f38605206609ac31a869f249a25f41858a790eaa2594771851712ce082c12b91692695259e4fd89f307ea365a4b2c96512c60fd44b3497d870225f44c283f512fd25ce35586cf070621243d08973143e095c1c09019131e082c1c3934a93672d3c1c189b293c30e14561498593020e0c1c0924d130907964f081e5135b0e0c1ba89ac93c307944c88379168d274632b86c11e4646ec88041e583ca11b24dbc95f13170de452143d988ca0f620f2c62303260fbc318869f03ca49344c592e307060dd428189c093171aac368884b0fce0e0c9718375240227224c2d2011309079635586d110a21c6436686151e0a18c42d881930d3e0794926939d131646e44b496292511262e31181930d561b4442587e707de262c4db89d1177d26de35586d110961f7c318888093172e8c9008ba683cb064c31183ef0da2212c0f28975a1ba140c4c041e58fce18c434f924d130248040d1cad1070a267a0c9c9750c724a5c9da81e503264f043028a79061626dc27881a3079a0e1c4c586ab0da221243d0901904ae0e0c164850512d9068e45981a3268526de94b897527821bacb458a790eaa07941858f2d1dc5262e4c5850523a9262e1c189b690fb1b54429881110a21f4442587df22721644223845d037a01cc1c1887c9103456c366898a8327079494b8975276a064c5a68b55169643ac282884b0fbe220453c86eb06160b7c3aa968b16a63b8c8ae851316a1220631c86cd16b622047d64193a76a4a5c4ba86ab0da2212c3ef819309e228144f08a79125e1bac3aa8f850b62188c1478b7d081622cc25790c1006927869d886390d9a4ecc9be888185ca262a0c9c1e5252e25d444093c114f21bac18582df0eaa5a2c771839d0a26057c0b28251269627840c9899f22ba26720c9c19303323de47bd4f2d8d3e188c25492ae93170adc049956508b922069da92f883cb0794440888386ea2582440c38303cb4ed44ba8293252e0ee4b068a511102220c4af8a410daa1aac42988110b2a07940f38f2d14ae0b7c5278d0d22ba296c4c58a4c9e5b1b5442988111f5a3cb438b4ac58c9e593a4bac975276a480a4c9c50516a925d69da93af12e9262e31189778c9e40746a4910092eb43749e08993252e25744ba93bf0daa21243d08605227207841c183cd12ee262c1c38fcc92eb2b144ba49938702264a9e0d3b508d94efe9da8383130d474e183857923a54ef65c1846b233e38642b8926aa7773d8c4c953b78d9a18529dac69f0c624e4a4c0c9812a0946e68dc8bbea7672f8c2828b9ca7632ea42828b8ea75f437428293ad130e0e044d053ad870a0e0c56953a983ee081c84f53a784de0db42118b1692d715ec8c8496792d648044b353a582e605bc0e6814093a3128490089d106ea2f629d1c4570cc24ad622492b4a73b17c4896901c9c7f055471f53758aae14bc9e192b58c764072059d4e50165467e335871ea07f140c9004ff59fea4ad44ea4ff586ee0de44c74fd58c5e4dd27a8d07b2c2528ee7ea903e91a3071c468471fa20240721a7c34f1ea228ec8cf8a348bd717aca46439b8b6e1c7c7fa839a9bbb023c04580bb018a377284fcb8318c10eae1d5909ea7334a649f34d918c9e3644974538f9dc62572876c0bf0b093f6e289936a9de343b4a4c84e89b4f21ac77882711df532e632786c1195716dc07a44f3999e32ac2798cb898c3196c06642a780aa0a9a533c63714cd) (ReplayFast.packedGroup 6 0x21444298bdd0e32204416f919917f11de64e884272702064c3bc49d18afa235a48ec6a113a1235e4d5837916ed23562a984188afb15f44404779904a18cc2a891cd23d60ac416c91e7076e2474acc457d884e15f43bc887d0c6e4f14237487d8dd60c2c43e91eb05b20e8453347798ef2213431983b110a21c6442587df134e1984332953b0c760b9415b809308b6112499588d396e20de44d2477991a61de4037884d0762214c40888510fa2212c3ef8817261e1c6c1f547798ef22206037969e8ef318dc981830b032601bc3bc884d93320de45b24779a59a1de41f5457d884e01bc1d8884b10a21f7c38c8881175615f4350884d0aa618cc9578beb0cca1984172953b0c760adc5f4932b0126112422d48d386c623522bec06f11ae2eec42688d317be4b6c4058bc91a1a2f54319857c91a701bc36688d30c2d235653c86eb020e254406f8ce891a70c2c0c9488191020ec442490ef00de2d5c5ef88d3109a454c5b78d011791234e037888117be109c46a88d30762214c40888510e320ee496d884d031a27c48cc8bea93e32d5c1d8884921de0c2c37594b1070e479c745942b23d2155c5ea8bff1791220603788811755274631993929103109c03783b110961f7c352884d10fa18cc4408bea90fb154410286eb269625441c391e7123a30ba426c06f2595109e21391dc8ec70e041ba8b04884f109c03793bb0aa61a84957969e8e373ccc4f044278762212c4f8806f084e0e044e883810762212c40b8375047a172c57a83ff15e5109e1d8884b102e1a9443e84270e3629244268a4a8e370ec44258377102e4fec5b383ff0ec5109e43e83b11096109c38d487d8762212c40b8acb159a21f451149f180de458403792ba93c314142c883f70ab6157422b93d50881109e11d842692bb0bc4332484d909a0ffc19a85ca8e370ec442587e712ba154494989d10702292c524950f010e0ffc278933d23fe011c38d49d1902e28b45118a2f11d70ffc475496b8cfe4562213c8170702172c21395791745109eaca842692b70ffc2e5487d87fe1de42e5823d15911c6e9578a568a6f14142c843c98456189a1cdc6cd0c250d8650e838317dd0cfe6af8d8485bb09b416e83c886773504a1e4263811a02442a140ab94720e0452a40958a061c6a037c09513c227c42d7806f0c0a02ac5be840b0d3e27ec4ad846d023a2e62055c9e113e2025436680ab0c7216bc03794e522621a7c4e88f2307ba3564afe805104c625ac88042638cae1b2429180f50d920cec19f839a815727844f886390b5e01bc0558095145613c45618a8704c64e74146813d2d9a139c34c853710fa0d82543cac30d922a1a561c96913ff0dd44ff84f72bad2a1e27886cd027a34fc7a98d1726ea2e2a515c0ab13c2181436a88510e3216bc4f8806f1456440480e863b0cc249c2515c9f12ba2256a50fc057056d27ee849848121ad13be2fc84ee93ef195c52347898aea475c2f8878892a715344a94361827a139c5fd836093c302544f086cd0c4618542d886310d8a1a7c93f8ac50c9e189437c92530a6e2e2cb5449f181564aca4f0c95b0d9a0e4430a49b186ea0dcc5bd49a18cc2115c4c2c63b269925fe66d914492fb11fc2898faa92b702ac94b49538af65072459c5370c491d4e34d871fa972189232cc86b1b4e3b8227ec3630ea50d6e34a835a894b19944d343df881a102c9ab40b3816613ec2828d46816702cc6aa41f18aa6007409081f0869f492ca644313840a1544a084129841604f409485171d3e05c2171c57b283d064e1b193ee8253082c28b813d02d902ce27e8da08157188c055840b1706025420685b10c621a7c05990d7094a1b92059c6cd0c461854059919e81d307f479d40b38c4602ac2058b83012a103459f848126fe152c3668f850c2902ae38f8623012a1b3405580e901664c5427881291a6102ce36680e9032602ac0598094825307f417140b389e2188ca7291310c2a0d8c09480b30cb10b8e1b1967c81d31b3404a871f01d202aa0d2ca0106f23442074c4f10c4634c47608363027a470c0b640ab8e3e188c31880950d3e1b344bf80ab2452254c30a80e9122207f49ce913129ca16c45c186310d3e0694291813d124a05a402d82e31ab236fc80e95f70be64a920d2c17302e259f41ef92c9034904a631893c50c462e0c15b937b203a304c0f9967281d3025405589530c62188c914897f0e3e16c45c1869f01d20c2499b82b522aa0c2476086cd0c2a0c4c0948523090e4a942fc85f30dca58fc9b643138742338a094d54902e65dc40b740e98c4618c445940ab8c4644c4a7285b10c621b340558193025255240748313069e196243ec5f320390d3e070945720f650ec31541298d9a02ac0c986230cb2025436680ab03261854364897f0c4644c4a72871f0d3e15341a78523145607f4094434f815602544bf86cd03261854311913129ca02ca094c62303660f1c02b914323e102ceb3680b32286046c8f840ab8c621a7c05586e4816718c4364862317062a1c05982072626304c0b790cd148e04f488e40b38c460f1c0b9914300a247c2055c0b30c0a02ac3118ec112fe539438f85b10c6202543668555025203a498a907b0c56593c9298533025e36fc0b941298c6216c43028623226253941e483cf22860784315964f23e2494c299863b025e17cc0288dbf2816)) (q (ReplayFast.packedGroup 6 0x35669a59107238533f62c2860b072201bc4d44cbb8c160e44643c4530062062250cccfd16f12806122824300691c2e5008a188447088c3854c6d8a963e122c2cac518da08842ea85b118aa090435c926b0d8a024434f93b90b0a0dac643961523864d2c8794c878b2e15c4a4d897fa2f2114a2c2c2410d722b148b986c521ca193c93582810b0a16642ce8cba8b0b585c2c291c3219a25fc2918d311f323f4a636c5b124d618d434f85d924a64aba62ac63524f245dc2ec4c2f985e4d2a5a6cb9b06ea321a1b8c25706e1037e06f94dc911b18149c246c780ce022422f87c68c072d2c9908b8504722c4208ec4eb09ce121c8814119849203d495940238046213c36491531699008e08e82a30b82046453b864d0d4216dc79e968b0c5e180c2a984b72d1a4aa444693f30d461b3c42988110d8e356402886cd06d6476c63693530045180e348847f195504662db864d14ee3cf42e084f12d16154ca92912d0c061a4484684b125520462559cdb118aa095c5594949929236546d24933a58a24cc8794c1198220dd45ae44dd89ba135c88f4da1818202fc1d64d97909621243ff90ef130936162f884349abf1d3c3e184c708ca513410c4d55a426447a4a4cd951291298e5318d551abe09c46d384c11d69357e77084c11d653556435827704ea3eca0e7c1cf03a24c5a696d08904e2415a531cd2d09823ed47df8eb694bb29745314d4f8cde3d7a6a3d0ed08dd105600e84149a7f50f42294d3785a6452a696cda72075344643d9681229534067b58e8f08763da265cc06100ce3c0a651d07108ca41da44ac5b50aa6047444a49db8c7216c44ed45b58c7216d412185d898971a545be88fa985f4a6c92b4b39a23e2ce2612c3f521b5304e24086a12a3e54e25ffc05d00692a0e2ad8a8297f71574541c591272e51ba433cc5710cd25c6541837f12e12f9e2ab84e695af08f49b34ad1aa5a2b5a552d2412a5208ec5684a9d953a2a925eec6bf0d3a36a41ab4bb98b0a507a5ccc51b22c52dc61d0924693a70fec5d1485f87ee217c79949a993522dd41c189d286ef187c56d837716e9187e1c0861e8d0b11e435986848b7b16f47744b6f97ca4b045e049eb8b8234b41ff89ea967308b459c413f827a3f8c1d187a9254a04fcb1e96cc969b29dc93e8fd4969717048d342278c5e089a5a3c28f04c507c605081f0960b0234047808b21220ad257ad4b90c552b8e1fd83f719e12b4e2358a1d20512746411886113a12b3634c8d529417023c5054ac3a5a64b62470c8e10a0252eca5f8ac291c350349e98ac284c71534ad8826291031eac44f43b3910239c2181c3b3060623823d5c033286d0a8e2e082a32d3d0ece10291470f5647ac8cb91ee869f214c40888510e32212c3ef934923310c4e189834f22e90a8e2e084c315961b3407a83b30546184a1d9cfcf23a215441028ead250e1a2c996881300660cc4147809f0ca20ecc12d845295971704564c24901e92b0e5b6850116cd288e3278281251e0c141d648d790fa235a4c2d479130a50220d1c1a3070654440d144c38b82130a4c9c3fb207d0a8e79e8a770c9a0924151828d102600848e1961708a64d2c1db8ab51445130e4c984c312d5270e1ba89c29327130c4264991870e4622261c99107062b2c4c88a2d04620de456184c307ee172c40d88510da21b543558992958728b41188ac90da2212c40b85cb07fe2b0a564c6ab168d2b0e56192cc932328b41188991135a1aac564499193221aac516823115932b243684acb945a08c41d88ac99096205c2e583f707d52b0e48e82488e3f1a5438f4a8784ae2fa2533c64f23ad14a63549324893f0ffc24f42a9855223bc93f8528945b03d494b4a2b8bb6184a511c62f1e7a5a2c65c4a1d8c5e032c16c822693f7155c8c849f1942a0e0c5ef49eb87ee34da094c12927dd27561fd809493a351bc25e8ea4870b2b3c1c2899c80d357a403449cd8b52312a244c69d091111462408450926718c44f540c3818634c2443c2cd110d23ae2d7925491c3451c499426384c6473a42dc6af10b5220621d8e6a8e1f532415595a481eb1b3403780f50c2d19f6a7186f881eb01bc07a867d0d9a1c3c095861282eb3afc0ba467d8cfa22020c9c1932595220e21389b68ef70de44af467da7761b3403780f50cfa564c53c467d925e11ac70c91c8884f0e0c4414175840e0f3207ac0f50ef605d433e842711c2020485c837519a2194c656467d8ef603d40ba8427123a23844128375193a29d4656823d242213dc023867c91c303d40ba887d87060dd44ea477b81ea05d40378cd684b7451c12d40f581ea22022bec375192503d621386eb01ea21f418581fd09fa4d2c16c961881eb03d40ba857d0762214c40888510fa2212c3ef881707060dd498789c30e3627022bec57d02e9129640b88ea81eb03d41d888510e3205d4037820b11c21dec2ab8e8b070e0f3417284a491c3064c470896b86ea25861c189c291c30ec4425881707060dd497189610b8e0ffc4b5477986ea2732389c23d2c5d03d607a84268afb01bc0c9c3750706273207aca791d9224bc375830b0c6e01bc366820b03264d2cb45838705b243c431d82c32052184c0b585b70a2e167c957868701e905d62be842700de2fbc5d989d10ef22f9c3298bc3031a238447183b903fa21148a9871302ea2f44368934709f6) (q (ReplayFast.packedGroup 6 0x1f6c0f1851724f93cf600c87db1c7603249824ec180323cb414241e39e5a078c83784ad1d81078e3ed85a32002166483b815d1dd6035c838843b007e01e40f187209e5b1f6c4a3c551003238ec4a34ef1a2ee3baa774c5dd26093b4e831888f20c921e643c8f8508e113b60dc84ed0982004c3b24ec3a0f20b04832486d9fd21f6c2c6843f153e1c9c3b5889d10d93ade89687db003238ec8a7847096df1eb45b74eb58cbe19dc335906520f20b0438a412d85720332009c7c30e9e1094009812c9d1b055c775417180e205c25ffc2851ea92c8694f8eea914b44542c494a703b6490a440d08b081d092e30a86130cee092a208c05b07b61042436c14320011f6e00c846e8eeb4cbc285476fa55e11b2324c43d09c114e621e84c109c35c0454f44dd92522202269d31f1f8113360c88525054b0b5c7f4424b8baa0e720cdc197233658e2021c1531f8100660678e3b01da038c07580e720ca3d548008eeb010600e4030804320f2006406380791d5640ac0cd834d2bfe19ac26690712802092c2ea82a50e5e185c8318db1057641cc22f873a899b010c83c80ed01ce3bac0718f5500323aac3358039019e01e41a695ff1b0a17c428c8614869b10fc21e906f025e41c20cdc1bd03720d3483b8fc120ea10fc21e84cd20dd0066021907901c603ac800819b037a06ec0db81b920ee41b47f48fc100324c7a266d30b20e1066e0718f5501ce3bac02190790e4e1dac07590010cd611b42c6819b1eed129e7498fe886ab4e347f4434d837a06ec0dc907720da3f04268977683c7357c0a48fc08087039c77580e31eaa00e4067834d0086500403c804320e2119c1aa907701da419416080e71dd601840718f55010603ac80080cf0e42078c39c81b71fd1010e021907506aa41dc2cc834d20de03b483282c101ce3bac03080e31eaa00e40759001017e133c452911d0eea49f491f85db07a2149483986e708c6115442c844b1fd21f6c3ee81e310121cdc755864905e24ca21aac0ed20ca0b040738eeb00c2038c7aa8039010603ac80080cf08d206f439d87390e5e1d947bf83551f1e065c86882ef03d50d560759001037a038c7aa808301ce3bac23480cf01da4194160804320ea0d34837806124161c941aa94011d6a02ec71d805902923f0426e84bb099a134c4ab911f01de00d41f184a689bb447493e84a7a0e61dbc149917886ab2a7c7754043869a41bc07690650582039c775806101c63d5401c808301d64004067843f1bbe1c84021907708d206f439c4043819e03b407380e31eaa03ac800834d20de3bac01c843f1bbe010c391872f20ca03040f18fe90322223c04b9063052643ca0f1c7230e5e1c841a6906f01da419416080e71dd601840718f550072020c0759001019e078c590873920da06e47e080ff1d1a115483982fb8a76062a0f1c46708c641c4a1c907280871ca43cb87230e5e1c9483282c11dd601841ce902b10da010c933829b1f1e11540c6819105f641cc7f481e301f2482c749846920ed0d3607690650582039c775806101c63d5401c808301d640040678e3b09ba41c42338bff20ea10f46ef87210e461ca43e18b210e721cbc3cb906d037a06dc0dc90771fd23f041a6902b24ce0a6c0f1839d05f50d3607380eb02e603fc05d834d0976138426c842507a2227a1a6c0ff01ce03ac05f80bb1f320d341aa90e7244a089488f84a70a72484a5ffc4dd20e2119c07690650582039c775806101c63d5404180eb2002033c5ff873b0e5e3ad4125c05d0baa104c125829321a23e3c2568da69d6b020c7758039073a3dfa5ffc0eb2002038c0db81b91fd23f040a48f37263d137607690650582039c77580e31eaa00e404180eb2002033c05d8e3b07b64ce421884bb09ba401426a84cd20ee3f0423481bd1efe255c1ce80ef223e2ffa26ed33909760f6c21890ff01da419416080e71dd6038c7aa8039010603ac8008e3b1d6a4c2c7e084dd08c641cc88080290a4a15bc7f4846d243e1814a918f8e89bb06e425d83db019e02ec7bf8957073a03bc26e8bfe9d6b039c77580eb200241d425d80ed20ca0b0403080e31eaa020c06780bf20ee163c23481bd2542562c0c681910a4a3bc47f44eb38d7253b497086fa9d4b08046dc4e9f8db6429a2dad4e50b692d1e31982b7251a02845a34e8f89ea4592738cce31f4e3b0a32ed09f0cb933662a796c697e72fcc66c4dbf8b921fb499849cf939e50aa5f9c37517e536c6880847108da4aa4207968d28764e226d4c0d72541309e3f38c269b4f17542074da594c63b8a6cac14d09d133f633682b68e671ccc1c090d081330f5422a8345292a02625a1c6a721bd2b6e2928582957b412484e829b1ed90c3e1878201019928f651e8abd2d7254bc56d4abd957a5ae45a149758d9a25d46b94cbb8aa621724c0c365130120be417810698ff0e544194b9397260dd463f497f8c0e02b20efd2af01224f9c14681df01990db667e897f0c160db46ac836a86db0a4c67e85d50b0a32ec30583910c0a4e1432f81071b4a4704a6e8da71b2a0db44d78a5d28024c8c49d8d0104ea1bbc76981911d8d369e336829f2c9d369667e8585197618149c2830d020e0a4c2ea860b0722197c34f929924f211ac07592af0aaa36541b689af127612ac6314d95a15641b48568eff212a00fc15e843b04ea519a417c82f06d5) (ReplayFast.packedGroup 6 0x17401c840f1e424aa447d87b50c2d0b3e0498ef320560a6c83282cf05260064911431588de153c20742e787ba225c89642d782963f02152c0391f1e12ec26a88911f810a5e775902b20ca0e74ad042838dde40020f1d38524fa00e400c847108de18149f2840e8393137c93e41b580723e3c0ca80f30e421c8c3ad872f036a05ea0e0c6ef20e906d601c8f8f032a00640e0906d19d2331c76941ad80723e3c0788197008258e43a89125231a1ccc08840fbac723f0200ad071003238ec07d81ad1dd6594c238846f20ee00547aa804b014e3ab476441ad81f641c401c8f8f00e2035c0d687210e4e1dac0da818d032e3d54b288a6f0a76500483b8d5f09a506d600c846f0b1a16640f681bd20ed06b606b80391f1e00ec03880191e7201e4a00847107ba49140cfc677073903ee83881e100723e3c7f480f3031e06dc07d8eeb0076035c0cf87690ece1c943ae807902f6050ca00419f83c241c407d8eeb01ae00e47c78fe9036e063c00c923103d903ee7f480390032594c23790770b3e03ec7aa804b035a02920abc0391f1e063c079907502ae4a74775819180a241ba0c4c01922da00e47c7875f24ea06248328ce505a60dba0c4c0391f1e03cc0db875f02f6149400c916d02e241e40c4912d20e106260db808500ce119c007417185aa0b8483280fd20d901461ee8051127d055e01c8f8f01fe035cb2b834720ee41bc985910120e2149421e8c448287149488040ff83c200e4278816c81fb036c92c40158b1a024401c8f8f0032010407e90010b46072c6dc82b9028602bc0e481c720da3f0416c8015198e03fc8319065052e055cba8809682af418c83a80390e621cb48e591df151a41bc1ee910126f2593c8da95132055050e83a8083012200e400c814301a203547759065165a3394663907920da1ba4403906f07ba44049bc964f082d050e25e846500ce1f1cac591cb0a4a2a34880906e81fb020c232806700723e3c00c81bd01a6065c95081ed05721da48b691b303a63f04263960a81f700e47c7804101061194033858d01e6070c0ca80f720ea168c80080d3113a483c950876705260ae43ae817b24ea149414184532492418a07bc0391f1e03cc23284bd16561494880906f01372a34ab0929c808712f4263804320e90266a6e8a2c8073026c838809900721f6c07e80f70a9e3c9c2588483223903de07d8fc101ee0264837803920ea0514775843f02ad03f604d907101f63f0404c906f007241d43ed858d0e4e1fe407e911d09760514775843f0a1a026479680fb1f821f6c04d9071223a3c9c07b8f1b145903f604d9071013200e479687db07ca4e4478b40fb813641c471d8143006203ec07e912282870264837803920ea00640a1843f1641050e092809b20e2026401c8f2d0fb638ec0a181711dd60134091854f1e4e12c434886992e9105c601c817082871f6c0a1859d20ed050e0a18fe9007241d43ed858d097e35b43ac91250ff61c9c28384931d1a055e7968a9f2af63d520a1c19f0072049400c93aa81f300fc6ef409b813241bc01c90751e5a1f6c2c684390136124c2a784b101fa03e47e084c12d2a1fd43e1874f1abe596c4499077094e41ca07cc7db0136026401c938b20de41d421c8f2d0b1a00640a1949920023fa40a28eeb007e035c03c87270ed622745ff409b807241d404c906f08723cb400c82851eaa026c839845501f23f040a28eeb1a4e2a7c3248721097a1edc0a19077186240040ed84cc81f3026c839845f00323cb41428f55013241bc22a803920ea10e426092d51e6a1f24292912511263fa407c81888137006479682851eaa106c01c90750fb616340ab8fc10982026c651859d20020644b728fe88323368c44e4157807241d404c906f08723cb40a28eeb153e1c843e18a8d20ee5954436409b9e5a00e483a809920de10e43ed858d09824b543e491250ff2224c2868fe9145a03e478d40998fb6026c2a4809920e206440ab910120e506460f18099813612bc79680992a99055e796801901364cdc7aa87db0a9200e483a858d08be0f5c0da8eeb028a3f040ab84c1200210940dc80d309da1f24a488191224a1dac7f495e329260b5c1c681d520d906d6796801901364cdc7aa803920ea1f6c32484bd0b2e41da04dc03920ea3cb43ed858d013641c45378f55036a41cc17382a51dd62a7c3248727097a13043b590771f8216740ed9001113a0d52152c2e7013641c40da907308be3cb45378f55007241d43ed858d028a055c7e090010982034c2768b9303224c34273857705490b9e04d81e3a0e200e483a843d1de106d604d9071007241d48bb8eeb087a00e48bb8eeb1e5a29bc7aa809b20e2016c83a8a9f0e421c9c3a7876b0ff206d4249812301ee03e47e08fe90982224a0dac03920ea3cb43ed858d2d2a141c7e084bd01ee050c83b8e931fd22274800409b80b6006443c409987b603f407d8e3b224500e60f1803920de12b420840399e7a00643ed815d1dd63b047aa803901a2020c030858d0b46167c2cc900120ee06f47a8907308c20f5422a80991fd202340da81ef05ce1f643ee87250e6e026c3a142e7877241cc7968e3b0896149416b81d520da0eec8328675062906d6068803901323fa40468455037a018400c87690ece1d94392872f2796026e755809b05720b9c06681b520c902660c880989ea3)))) (q (q (ReplayFast.packedGroup 6 0x41c43aa8d851eaa12ec26f81ad1f81000e0049079002241b40dd809b20ea41dc00a9073011200e47c7801901ba3bac01d80d71bbe03dc3918727057e0b14397876b20ca3e9c00181d71eaa3fa4150818f068e2cc483740dd801241e4008906d013641dc0f08039003203fc0ab80dd058a03e47d34157813641dc033907100c63f0426f907500723e3c985911d20de513c24c893481ff41dc04d81e10072034c06d8f5520ca022c59680f983b605b206ec00920f2004483681bb002a41cc044873b0e5e1ce43b280b1000706ec01c8f8f032e434407e81eb052641941dc80028013004483681bb002a41cc04480391f1e0b34004906f01ba3d5402080d301f23bc407bc06101ed03e601c8f8f01ba3d540cb80d3001241bc008906d059a06ec04d907520ee0054839808901f23bac030843d0f8e41c4532930b1f8103e606e8f5500723e3c069800920de004483682cd0376026c83b81e1002a41cc044816d261641c4033873b0e5e49e416790d081ef460c6ef40dd801241bc83b80191c762cc4064910508dd0026008906d059a06ec04d9075002a41cc04480391f1e12640688eeb01ba002405884551d31037600a90730112026c83a801120da06ec16680d11dd600e47c787551eaa034c22a96f70e750346030843f01ae460c07c40118136078401c817300723e3c04d9075002241bc24c9077002a41cc00c80d120f23bd45448f55011a115474c80f31fd1034601c8f8f002241bc024907703ba0064671906303c2005483982c701a2275c046808b1fd206ac6318f5510d2115442c40d1a0c600e47c780191c76419493c902b042a1cd4054cf5508de02a423840119de241dc0ee801919c6418c04d9075002a41cc04480391f1e035c008843d069a41c483c933926160b1c25d95d51f81004606b80391f1e00ec83b81dd0032338c8318ddf0e461cbc0088f55032e025c447829320ca0b4c86940118e46463439091df00723e3c01d81dd0032338c831808b166229bc544922d0526063483c82b910ae0a24008835e81631d547aa409b813641da053c0d301ae4c447aa409b80321732014d2330b0500560148015014e5b8483b40158136400400a8028814f026c80081bd014e3d5401c8f8f01a600a400c927d097613547e09231033502be0308fc102a63baa054cec91d5a0372053c09b200200a400c8e3b071a005204dc6ef0051014610c84c70eb21f3496a4029807201447aa80a90096026c01482e720dd00a6057818d01360f8c0148fe9014e41dc0e180391f1e03cc83a929d0e8a1d6c89f817a815f01447aa80a900960064052409b80a23d54054804b00320294053907720ea41c405480391f1e00a47f480f3031a026c0c840a9814e41dc0148fe900a23d5483a8449003238ec775835501b2035c832900108220a9c838843d015206340d380f70cea5bd2054c4bd00723e3c5378a2d20de12643ba8a8c814f00e47c780291fd203cc0288f5520ea0064058906f01a202a405380dd031a0084775929d068e114c3a280af0a4a4ae2068c0391f1e02c4837804900523fa4079808500a23d5483a801905260344010804b00aa114c775902b0a4a018421f8c452002060415c828d20c6085414387870e120f4c208907081a302c483780511eaa0064052818d01fe40040d380d081ff00e47c7907500523fa4079929d0e9206240ed80fe81a338ec20c40b180a23d5400c8e3b1526494c20c402980a23d5471d80d10a6a00a40c684191f2900a6068853d00a23d54014907720ea02c461681cb1d9229bc8008eeb069241ba058c0d10a6a00e49bc801900a23d5483a8f8f22da02c47ca8a6f29ba41bc51684992b862822058c0d100a23d54014907720ea024422481a12b6240040de80b102ae3bac06b835482af0ae402580dd006a0a4c14682110662418c14395a702e102c62c780391f1e0f441ee83e320de41c424c8439097a02c2068c0511eaa00a483b907500723e3cb289101225a114c0d0906f20e20f44800849908720efa014c53b03ae00a4018917480a341d401c8f8f0082034480080d3032e014483b81571fd214ec880906f09320bec7e0918f0b1a26240be86c31da1055e068900100a241dc01c8f8f032e41d407981b701fe076c0c48749253a055c837876722021d7489741898ed20622068d075012200e47c7819d1dd603440f19071087a2a7c0f68fe9032a0d1c0da814320dd07b60ce8eeb20ea078c838843d153e1c9c3fc87230f761c843e18449082e41dc01c8f8f0a7644042b1906f097612641e994551f4a142c20384671685078e224819d082e41dc77590750072078c7f4853b0b3a44a40b741e381a200e47c78195068e078c837419d9d6e00e40c8907120ea052c7e084c100723e3c07881ed033a41dca2a911308ce19ac83c419d8f8a46340ce929c83db59848938a8c80a3112420b80391f1e41d400c8e3b01a606f40cb858f03da01443b4906f23962a341b79070882f3bac068835486df44b41b784708823006471d838da25a5bfc1b7d14f08dd0d56839801908de3bac00c8355062b0c5423843558b1a41d401c8f8f007641bc21f849900f21c8439387c30ff22a342839071097649f218aceeb062a40ac00c865f0cee19ac832839d20f2036416080c70e521e5c38a82fd1eaa0a4c5494315803238ec2ea83550ce20c5437243558baa) (ReplayFast.packedGroup 6 0x14600a907308c20144004911d0062005c83783d500723e3c0098eeb0076000c80087210e461edc3dd840508960d142e085251fd202b40e5818503fe237a028c009223a008400b906f002a41cc00c8e3b08aa03fc7aa40178026006418a846e8027000c800816322ee000c80082d720ea41bc00c91c1205602c401c8f8f01e2018c24c801520e60f5402480032002022422a8051081201e400b87070e1a1e5c3a8874b2cc2045483b823d002501e600a907307aa115401c8f8f09320124028840901e2000c8008237046a04543a2874d0e9e1e5cb308eb5222641da028c0391f1e03c40318499002a41cc1ea80490006400404487bf0f721ef43cb874f0e061d2cb30811520ee08cc009ceb52225002600190010012052c71d8003200201447758013280241c421e90750b4601e47aa818d08da19c433b92ff1b4e0a5a03cc5a3034e1dba009c0391f1e00ec028818d00260054839907107ae019c0019001011238ec270965b07263d543e6918d03421cac7f4807d2bbe03cc06c870702224194119922f205601542ee40518026000c8008009002a41cc83880391f1e00640a58eeb029e41d4324843d1eaa596c53787c920de1fe424c80990a15004e0019001001207348388039003212ec009805120ea12f483b8079041e158c2c49379222a250c38591f9000640040e680391f1e00640a0891b003a3fa40ca80a51ea901e6838805120ea12f483b80030b3a4002028c0032002053c004401380064004004814f0025010e83a88a50185004e25d90710006400400481cd002a004cb47891b008615342a24043a0ea12f483b84bb0006158c80040138006400400481cd0976004c8389075097a41dc4a38eeb087a010c1ac80511eaa022c2c483a9163101460019001002a41cc83883d708be2a7c2b187210a4a1edc2274043a0e241d425e90770976000c8008009039a00642b185890a9a40d4239927f1631004e00190010296002601c8f8f00123f04078801520e641c41eb845f002241dc10c844d0ea1004600190010032015a004c0391f1e3f04078801520e641c422f800320020064004906f08aa3d54008940100a2015c83b401180723e3c078801520e6117c001900100963b244588163031a3fa483a81bf0872130494e80130e8900267e090710006400400c80091eaa0044775805720ee071c02180d5262a419202bc59d08dd010e001900100223bac0b19075098200e47c780f1002a41cc22f8089003203748d84011802a41cc008853920e90046001828280133f0400a907320e2117c001900100723e3c71d8a6f0342069c7f481bf001241948bb8eeb0076036400890750b461dba008c43d098201e40098720801329bc02b85dd245d000e00480f7002241bc00181bd002a41cc01c8f8f0152010c7aa80d308aa3a9c07d87310e5a15648d980b72c7202ba021c00901ee004400181bd002a41cc01c8f8f011a41c405386c701a246cc021408d801203dc00a9073000611840de8089003238ec08984d5054a3f048928063011a02e2068c0f700723e3c008906f0092000c0de801520e6029c36391cb0e4a03e2054c0a9001203dc00a9073002241bc1ea80391f1e01240018461037a04b47aa815720e2029c36380d123961c943eb844b07ea03e603c965b01f23baa0abc01520e6118401c8f8f003238ec08984bb09aa3f0491888d0825b0f5422a8ea7292a112a089d11d004203fe064846f2b4a0292064c0c92505034607b801520e6000c23081bd0112019c053873a815300e47c7801120de0124001801520e602a47f480f3031e149c07f811281530024008906f000606f400a907300723e3c71d87db0b1a03ec7aa80a901ae036c775906500963ba2054c7db001202a47e0815301a103ee22a8e9681a300242cf858d01ee00e47c7801120de012400a9073000611840de855701123bac0308da90f8e0634392949900f24c3429f9401091a4472054c0090fb6167c2c680f700723e3c008906f00920054839800308c206f404480f1231e46c40c684bb098e41c488e803107ca1162021d40102a6010c07d408d81ae4c42004c01520e60044837800300723e3c00c9075025a3fa4046800903a60334b0a9075002241bc00a907300723e3c001812d1fd2022423081bd01ee0344775800901521494a4c81e10eaa4c9a054d07500723e3c00a907300060044837812d1fd2022423081bd01ee034477583d5003238ec004815706a620143eb80a882af074c2ab80151c7612ec25e891b20e2447421a83e5272a49cc1f440a988961154054412d81e6063c293929d01ff3a8454540f98086000a07bc01901bb11c404dc6770cd63b0a008c1e1007200448bb8168802300448bb8eeb01363fa404681d301ee41d406e8525031503de030801520e6000c23081bd011200642c7812d1b51037606e907122ee026c7f480f7002a41cc1eb91771dd6035c030800308c206f4044873b0fae113a07bc1d3011a006409640dd89aa4ce204dceeb01ae00e47c7806100220054839800308c206f4044852718662a2c3b0875b01721d9415c81eb07720bac8fa9064802300e47c7818d032e29bc7aa4003a0ee026c00a90730006117c838846320f2002426f8d84801300e40f0816c8007002483c809b20ea000c1a68eeb002245dc8374011801241e404d907500060d3477590770872)) (q (ReplayFast.packedGroup 6 0x6d60e58b6c834f1b6c77b4109a2a611fc34f803111d6045c09b81090d2610ccb3741098062042434d85310862139a0ceca6d16da06fc0da8cd1034e333c6418cc9192a0fdc11e85cb2c5e207441a87e30382067466641bf834e333c5b686bf037d0706332953b05e2332c57d86330b6e26820dac1a7199e1ae40da41bf86f605fc63741a7999207040df8b6d122a47e40d341bf9992320c64a83f716da33441d8884b102e06fc2e541cd8cbe11b20e5c1a7039a072c66641cd999e302412b806925fa53a41858849132252c20e5cccf0bb6197c9db41c3835a164c0bf41c196da0a8c0d3419d833a182466541bf847a29b20dac1ad02ff05fc9c341afa6662db20d6cb6d034f0dec637419d98121ad412b831f047a43d466781a10f46208c19985e3070e56040ce41a1847a2fd20cec387071201a41b4810682ff406c65884f10a3e320caf7819d02fe332c3f587d1184a32520bfc4f12bde11e424e810b02fd06765b68c832bde0684536417f94da0da480d817f033a32c428f8c832bde2db40d08ccb034e302443d809a834f406c0ce83a3074216240ce83a319a20e7c1d086bf203632c40bf8c8314da0da428f95ef16da068466584230d3a069c0fe84fd086a42f42b28cbd1222515c15586732a85069e6588c831996108c4e5810d1f3e3e84ace95750aca344c1f68cbc833b406c658817f190629b41b4851f2bde2db40d08ccb084606741e289cb021a10d47cf41a18c0e2b5c664419d94da05fc5b68c090a3e57bc80d83691996095c0018d112d023f6466883c721aa07f47cd810d139505fe1b48a6d22c61e446048ccb01a3095c00180499fb20b7200ac0150ae2464200ac015009214848cb4015802a05fcb484015802a3df46148614813302644fa40158ae21bfc00a91bb0d2215040ea8eb90a9201fc3178d6080930674068404180820124748419d9e624d547be820882ff005433c40d1802a19e4068857102fe4c5c307417f9efa31e42b894ed0c1a034600a85710a9203442a1853f03961a441cc40d1802a15c406891bb0dfe1a442a088652c9d034634f85490c31005600a80d1040a4eea068c0150ae215248cb80d102fe3c6433e86ff074e17440c1846b005e450cb27819c82ff15c48c885490ae205fc06881a10d3e02fc30c8746834305fc2359197033b1484306417f82fe00542e883cc82ff005433782d522f903462b8817f23d61bf437f82d501da03420bfd197002a3df41d385d1074a07d407681ac802b15242b881a102fe069c29f8f7d08321a1c00a91bb0e7e188418480e324d905fe0d08f7d060605fc0ce83a503ea3afc0d6c15f2399069e348848f23561bf20d0c5490a821a2c20c419d9d7e47aa0cad3c90323527c799418f840615fc7a3418b8a9e21720c4c3ff0b5251b43c2881713a105eeaa4831682e31de44d1416d8c160e420abc02b00363d02096cb6316ce2d94aab8b688253119c2ef92e6822b045409681290042114c0ab901e8133282450889fd01321f3a094c5b10c6a04a42ec4157825a19dc2d88635048a287c2ec412da1fa04b42cf8f84829745e490a8fae825b04b42d08f84825b3e1433b86050b6215442a4854f0cd6593c80e846b23264404b2884530b2e00c40968b830b620b6456985b10c6a176487989db02d504b631a91010bb21a7c8bc8c8703be0db2094d19f022b1a7c8a74113a41a3bfa088cbf3155a108c54840ff8d3e1a3207dc27321f103e6b5b8a41144a08fc53040f7aa062afc5a2823917dd03ce0498d8681bf585c2c440c9835e0cf407180c881bb07741db40d18d22096a061c8672a6502a65ad825714ad029e05486310d3e03440538d9d01862efc5d786d510961f9c42a83f500490346ad289a68187030c2a689a6818702a43189370816f155c13140a997d602a45e680a7177e13dc707884b0fce4f245ce40a997d602a45f19271054602c61b181288153029c5df8beb01520fec01240af88f6365a054c0a7177e14044398bea814f269c0538beb0aa62e2c58040a7814e454c5e640a7975e029c1fb8024814f029c5f184fb1c1e214c40888510fa2212c3ef8baf04362fc45ce89e10a6e27ec5fc40a78a9e1a84976841915b1026e12b80028133284421189f4811b00ac047801b0122093c319862a80fb028415940799e1209d484e4051ac8a3c22021c4d92d1d00e617982f1148900b6526823b159d00662a88a2c802f4dcc2b340158ae246ec17086fc80273b147f282751fcd00461ba8c0c8013270c4cc400380263bac004800320020054839808900723e3c00c801720de00b425d801120ee1184021843f20ea13542d18fc108ea03c40e3809b0cee46c406c90648087004483b802d00723e3c0098eeb0012000c800801900860a9489287272bbe03642d1922b20c9010e016801720de004c00480032002005483980391f1e006483a936b093205bc271804308aa3d54237962703fe34e406f8a2c808700b401c80171f1e41bc83a8499002605bc09b9705002a41cc008907708c20f54775803b0006400420187b90f821edc395844b068a2a7c2928fe91d523d52016c0130012000c800803900324474016803107ca01e4028907703a2167488985cd0ac61624021820f201a4e9203cc01720de004c7758003200210fc0e040518012447401080131dd6000c8008e3b00a22a7c7aa90212561) (q (ReplayFast.packedGroup 6 0x203c0568b0716460e3c745435f8aae0a8c2e0835f07d61b44425885110a6205c3ef87d110221c6ca85435f8b8202b41fb821b2322493a1a9c2a30f4a130c04081ca83e312142408483050207c401a41cb86a60a8c19b86cd1a160d7c1b68cf11616305c6708fff0c661aac10d86d31a0e212c42887df0396115c5478d0886db0a8c3298cdf15c621ca1afc2a30d9a342c67a88732bdd0d4e1b9837b03820d4c5b2435b86620d562a68b47250e098a1a9c35306ea0d5432982a318d10d561bd83538546194c9fa434d96f60dcc5b2434986ea0dec6334337960603d414985c1049104fe1b1813e861f0c7c18742fd873e4812062cbc917764d845d5408f811e02440628de8851f454c79393e514e204bc2058117170618e4500910f00690676140824c82eb0f6ca91412f811a454c147410985be0c2c17e409d81024a5c35086330dca3a1c140812f066e0c24084809d06a50426350808d02fe18cc74384531e4604240ba8faf25d218320bac1750d4218cc372812f1d0e0a040468453006a3c8c0ce901d069906769f8847f0d423d647a28101033905d635086330dca04bc19b96d502e904be00d812e821318cc743828125fe1a8420c808d0a220aac0e18a23129a18440d6810906910d4e289847f004242344be86e326810d36018968d12f90d263508035064e403cab343478c6e322c15b4345a43a0ada17ec7fd0de90a3ea4384c313c50a060198280825f00ac5c1812e850318cc2df8280850b023c11b42258c6609341128281851e08da12fc637061630ba113d51d049904ce4a88339269504c60b69296825f1b8c090c24d263102360908131064a0c8c0468091006a0f8c54a408d811a1a8409784af083104be090813106460c9431986970c56023c01a8625011a1b2c23f86a11e4e42a4217813d22a64d6c1138f59025e04cc842835704b30d8c94b41338d961372097c63302621a5c315808f02420c8c19280350ad21b2c0469153044e4d6c854842f1e4e1894097870522060a1467e412f8c9e04ca090c08d024204bc288821585564a5a097c08d00b2048410a408d8c663a1c54a81310d2e18cc8968625025e04c4046802100360c8c4be423788a618aa046c13106460c94319808d263200d47ed83db1529085651689a8811b04c434b82151706023210acfdb02620c8c19283df049906be2be8ba6826343dc09e8513042904a684c90ad0776405a07dc9770009033e2bd8d772b9101de07d8050800b0d141a38ac5046e03ac07180ed01ce033c30286350cbe12ec362869f065e464c14085b11fe235240d7864f0e3e582419c92c91a3e000c149812910ee500c99182c105fa1e4c392877304b2097c002807700a104a6197834902523fac80590991f8e42740db85df026104a665c8275057a3b1c7578f031e120214094434999723404a01932301060b0413a8eaf02523c0a1a3c6050c6a10cc44685b30cd618921a2c0bb08dd0cf68fa9284866f1b0c7a392eb0cb6160218fc1f307990c5e6fd86e4862b5a2c7ec82b085f7080c8a542ab86d20aaa10ec21d0cfe127a175c1b9033502a60548bf085cf0e5449b42e18baa017412488130c210b7623f946326d50b5e2e9938304910b5611e83ff065a1e6c3ce881b1b7d08e61ba8cb4805b08e40168bc8847308f411c42d3863a1ad43d088210e220cdc2f28477024a15ca167c2b7009e233a166cc651dde10fc21e9080858b13e442d42b38d3a526c2d089508557164c36e42a796ae04344dc405f86f6017a152c3850702260a11cc23916690a861ba837b18d50a5e16a8d368513556451a4287a1921faa141c6db0739096e27c8bfa849f17e47d84237927a49fc066423584de25545c942338aca4502113c11f022e114459f8c5a81fb06ec07e421987ea4d7a10ac5b70b7907d634781f48423031450e4041928a089a01dc03b0081015e0758056841f312435b4209814e2fda021c1db008500f601e8d0283eb1a241ad41ed8b520ffc8c541e586d214843d741e3a21232120efc1c103af0dd40b741c1836a2f94a6081cd17c6077c0eb82a30381077e0da8be517c21a9c0eb94c105462f7c98781b517ca07345f180691f0a154cae8897522d607920ebc069298207345f18363238625420e9cfb121ca1baa0dad4c1203607345f1860917c229445cb860b17be2f1c0da8ba883971c643f0881b22ce0fdc2d389a08387195cb73828d1d6507063028bde837f0dcc0b741b58b52459c40a8821032a211caf788a916a906be34f85b10c9e1d4a0d6c5b10c6200842068b7d0c46114c79f419d8d861a84691817f9a821e0a0b7c16f039a33320b7ca6d0386333c0df95f1190606bc66586a70d9e21243f78851104e1f443bf884b0fce05fcaf7890f1226067465885231f46108c747913509960fcc1fe80f1038e06d42228c09024a042c038816f06c606b20dac42304ae200c13d82790bca0b0423480750b5a46720cec1c3035e332c0da81c3199e06fcaf881af19961a9c367884b0fce06745b6838313960e440e089530e7907060df95ef19060fd464a41af8c0a06720bfc17f04620674037860b199d05fe118819d199a05fc665860700de333a0bfcb6d035e29b411881bf2bde067434f8c8304722bec31c8c9500de0fd4667837b18de244465e817f19a254ec1958c27106905fe35c817e837f446c987912b0339) (ReplayFast.packedGroup 6 0x1292253c18d0d3e2bdc48284a58c72117c250d5a502dd127e33d86a9193e46bc5c9432d995232dcaab80248637055c059806910961f9c1ba896125e648641fa92f3243244d466e415782ae4eec059837502ae2e0c18d854f0a9605bc1c18cdd22ba272218dc06f048608c4059806910961e64625832c82af154c18d8f8500de02cc034837510a21c640ab85d511290cb62d7869f0d9248ec24f869a82af055cb3f89208637154c059806910961e642d7806f04621b243188c1524fa27dc523863b0c420c6c085908f182608da18dc375065a0c6c1c091dd247a2bdcad78af8893f1a6418d88b7096d068e1b192b2816702cc0d1449992ca4eea059c1cd0166153c037869f0ba61b92152c591038102ce30280b2827f290c4068b608167029c059813f0d9207043d6918700d104fe05981c10f5a01a442587e7093204fc0d1c605014d04fe429881129ee2ed45d2819907ea2e4a059c0b3027e477409f806f03461a7c2e9924c834701a442490ef10961ffc0d1849f12ca0a920d1c965034504fe0598069109243bc42587ff0fce04fc24c84a1174a127c5d344a180d2212c3f380b3027e126442490ef0ffe12845da8bc512d246f45c944a1893e4c245db449f8aca54fc95a90e089332f445e18bb32aae2e8209fc549171502ce00a86c9214a195c34f901d12c60d2c69f406981661b44354806901621a9c5e596d924c102ce05880690da21aa405996d9054102ce03486d10d4e1aa411c40b18daa0ec40348d3b00d20ec436886a917a20e0459b86d5123a02ca034c0b100d24fc404683b122a63fd2034c0b1011a01a436a85050162023430d40b18daa04fc05888e0891b1404a0d413f891a1e2409f448d81621b443538ac2890b1414af7447d848a01ba09fc47d016302c436a84f107621b3409f8d1688fb0ec46d944758d42447cac69149096911ceaa695ba8107020c6d4403d810600f222fc08323310f6604183d888b3020c95044558106221a17fc08305fd003e041800e88a3020c7bf444f81064672226c0831d39112e04189568863020c4a5442b810621ba214c083236102e604180b8884b020c39d441781061ce2208c0830f8d10260418740880f020c8d64405810646121c2c3851cbd100e63d84a518f90ff62db936e87e70ab494143ed8c26045430a43eb998a09a216ac3ff047a0b5434086830b92527c24f43159f620c521f4c383179d0f9685d82e5079d0f7e4948b0487b73f2469443d183fa3cda1e4c8470fca4f2219ec42905f70fdc4e9420d8a3e0aaa05dc0bb067a4aca05dc6e707a202ec0e783a7229619b41e640bb8dce0f4419e82fb06d2083437383d1017633b217dc5d1132a0bea106c2ab067a0f6c106859b07910f6e35c83df067a170412482ab07b634441b4816327fe228c1ce959b14650f7e373860907a10f6e80d8bb885670da415942cf8eaa0b3a19ec6e707a217041ed80a5814a585c2bc878c814b0294b0a846f067a0f766a3878c867b038c07580ed017618dc80d8569068e19ac19e8c59068a452c4328de30aa9029635c869d0a42589cacb8ead08d658ec53386770cd6452ca768ce300ae0f74157875505860294983800687bb3f3c93c8f1b2ee605aa1edc6e707a218dc34e809d0cd653b48828d4687af2d4c5eb8a4f10662daa1eac27121310f461e8837b298a0f461e8839307aa2f646c08d15017a08f480d93671b310f561ea8a7b07a22a6c90386b9072645ecacb8aae87ab0e4c1e8920707aa533411e936707ae277c687891f08d90f5e90386b9072645ecacb901b1b250f5690386b907262edc5c0917b2b2e07021e8c5c1240e1ae41e883d5205e11b428e946087ab0f4490386b9205e2c321e8d2070d7240bca8692070d7240bc5c0869d06fe23544cf43c98ba24c5a1e2c3a109410efe5ec837519850ea6a5b94b2813731446d5809b15610e8e0608d4287430e044b34393972a0dd464041a184ae068411e8600834f069c77e438d8676114a14ccf5d08560a6481b4385808e37ea174c1970e5a1d946e541eb810606e4078963923621d448d9872f0ed2025c17481ea86df0d14758436d86ea13ca1a9c631203a14bc37243078d720dda101c6c127fe1a1c101934b079a0c1c37f84c50a9a4eea183c57f060d080e36093ff040e07dc10180570dfd0a7635c89a881135a44a644085a3260f24135408381060dec1a98083810a020c1b786ab115e0dd44724083810a020c1d8808906da238a044c0850106022414e436d810a020c1d8836c81135b64044436f81061b440424089a9d22362041c36f10961f7c044808308b623021b7c84b06ea1f7c9a488fc86db0dd4493435f8ab2438c23e86b3084613e4a9b4085810a229c45d835386e622d214ec8f106ea22ea042c085053a0a2629082aa810b0a241a9829d010a232c1ba890a810b0aac28f901b010a0dd41af4085810a20043f987e9119222fc462847d0ab2545c7478fe086bf021440087f30fd2240448388f908f61564a8b8e8f1232181c46c4085810a022429690e312810d4e4ac81d703690a26144829d91ba0dd449142898d3a0a2414e891110e10a26450869d122221d210dc92f011d008e26181cb0d42154c20c8353066e0a8c26181cb06be2c3c5748b1d0d560fdc368821b10a22cec38c8023167a199417b828886bf0d4c19b82a315c20a8c2e086ab06be))))) (q (q (q (ReplayFast.packedGroup 6 0x52a088d3bb124a01fc03785cf001201fc0378fef020e1a7c0fe811125fe04c408d91b7079e128c1d2917c82634cec098411b83fa01fc037933b001223b40b6811b246905b6004807f00de4cec47681fd02da4a0c0d5417d81e2112a0b6c07f00de45e4123821f0baa056c0af846d0c0a10cc30d8a27057e0b32088c11100fd04c66aa831b27e504b61e881688243485411b410780fe1b0414893b6819f45e47d7407f819e01fc0f983a72daa041c0048ac926962ae4308407f80fe0a8c57e812d074a18cc0678009050204840fe8ebf019a03d408a9335013e3cea090c01b024104b6067812d07be3afc1e6412d83fa033a08acfcf01e9041e0678ac9020e0c0c8a380090b320e8c7a380cf1592041c004820524ee02842a8868707e603d2083d147017e0e9c18f91d308e1033e04a807f87361b3441886168013033c03f8009145a24a48fc40cf80120a8c03f8192812b0a8c0c9407f8a9a02542bf80cf020e18cc7f6807f18c2386437d410780122b22067c009019e18cc56440cf812a080400480cf079a1bdc2a6857b002a2444344862502fa41a456440cf86122b2204ac009012a033c5648201017e4fe43198ebf013e0d141aa40cfa7f238647a386ff0d223e246304095a83e0a8c0048192802f0a8c57e4009820e005436680090a46002434f82e3156a47ec1d38095002e01ba04ac6c32cd223cc0678d130bf6468a00bc6c30d3e0cec30e8657234610cc11195c880131a7c00482e3156a46542bd8d7700de187411191a280131a7c0888911020e0054004837907062d9c5b48b63012a2d92004c1a5001204541ba816f138a271c4e083f5002d04564cb899b133a02561fa80948223174c037410780de041c2a58b8b2775041e240869f1222175c46d403b838e10a2002c03b0baa00c408a869f020e2b14b21864f0b0a0a34b0b846f075a3ae4002835321d9041e018813081f752ec0e040dd894a291201dc60b022a041c06e803b0722574436284a081bb041c08a80fb01b9041e305803106d618e408a860525f6188c914862300de182c30280310c72041c125889b025a34d41c882b702220c3490d928f068d04b630586050c46092c037860b006225c2083c623022a430c53740dd82da00ee516860b290e00c608a91c312a219ac018803b022a1a7c8e1934b06860ce469f901c8063182c08a8031105e11ba018c031022a460423740998eaa29e201dd5d10c721a7c37284b7013200ec185892f1f2d00ee1b1803b0782026431c95d105be04541b4810714f203743aa8695090e123c2ec977308e5041e04c892f048a090c7d480dd806200ec8f395d1060a0374310854681330454b0b810712a2574431c869f0dca00ec1828031125e16c4866901d076e026429982451a99041e08a91c28077041c1b195d104be4d2c083892f06d220bc0fb828d019900c649780b5006200ec10186fb031e182c417403b8062352401d4031816a1a7c018964302fe114a018c4b50c0a00c408a869f293618e497f820d17e635641d38187016a074c0ef843501324a64b21919f24f21124a078d5d025a3e041f484ab06be2acc166412d94260d7c508409994f229bc3114031861604b40188099296104b608a869f0aaa526a018c115065a0c2c497830f125e181408a83a7086a063405a869f29360c2c1dc829303a616c4b21864f1c3212448cf8c550c16114ca0780e31a6204440189013028204b47c98d5c825b3c4c74a8eaf1fe63b6204cc03b070e045405a81df0c0a12b41eb403b925e181405a81d3022a077c34f949b06160ee414982df2ba216c4b218e190922182c29a8c55281e038c1078d3114f20b84096803b12560264368913d10a620442ca81bd11323d0c7b28e9525023d6a04cc09917e504b6ae8860b135224bc16f8e1901c629e411881150c1634c430280b5041e1b444258799025a0dd4a569237180504b608a80b503be0b7c302860b041e1b4442487a110961f9c6988387025a079c1ec939f149620cc5a744b786164e6437543d78c0a02d43668d59070e04540ef820f140a1b4c42487a110a620441eb8590896b1b346ac83870c0a045405a81df0d3e590c229817f041e1b4442487a1095a28141eb913c895b1b3410786d110921e841ba84ad22ba08e4534914d180912b66038a6b229a33021ebc3d90ab20f5a1ecc23916d229344198b5083cf2eb4ae889a505be2ef40e08a55095a214c40888490f4221443e8884b0fce2d6495e8b9b0a6e0fd42ca8441093607840f381bd0d060f649a58255295d12b603494ee847308e45e540b18dce59ac05844a78d720e62252d2f716910afe57f825715bd03f60dd82bf01fa1dac05c411190ee2a8c5568a9702221f3a250c66b1a8e1be224fc63525fe4eea148c291093e31b48cf449f8522590c4988ac50b623e1c90a951f08a50a46b218ac50b620a447c3822122861612148c115158a5854a7282908923182c08a8522865b032c1d286552ad50c6e8bc933b0921055e982893a816702cc0ab89ff0636055c059869f00d2214c1ba832d18f623fc6478c9107020dec5798c670c7247e464e8c5709410cb6059806910960dd418d81570fce0dec24f86050659127e034884b0fce0dd424f869f10a620444288719094a4b9464f941b0c721c5cad2863b02de3f8c2c8855d195912961c0818d0d3e129caab861b11ea) (ReplayFast.packedGroup 6 0x29c94582ab09e2031490c891115062e52062d21900ca4a2c15584f1014e041c05b869d12220dd40128a831901029e0838025014e04fc0628876827f029c30d80650d3a0dec67388250ee1029e08380a7027e019430d81e3222e4862053c0650556186c05b92a7020e009434e85a9027e4c0c41285150a92029c5c989ed04660624699413f839a0092083c61b016e019434e860b03c6041c118928b05560c2c2788fcf0f560acc9d09219103a2444408822500aa016479d81e10b2a077a083c8770c36176c94580650c1602dc15592a706161bac1679193050502b69458065015a03ec03288770bb634441b48371000503ee5c18980818b2de450c8838816f02dc94540a780ca0aac28a851b014e2e4a05bc065055618bc236852100c9029e03282ab09e22e3c3c28b9080cb3574032862f0c625a7a032d28b243201942a8861b052635745c581e30546029c30b4065a516186c07d8d5d018a1a9490c83b900ca009408381e30b6211f407a86d10486214c408813f038225d45c880af0b2202dc5ca413f9aba48640c6837502de23d4af8834f18f5041e07d92191aba0a8c03481072c4a25d2083c84b01f6041c1ba8402820f357407d80c50d4a32345c840659aba00c40f182a300d2212c032837503822e443298b8e81f7041c07d81c0820f0dd40b780fba432454c5c98d5d018a1a948d040c5a51635740049208814f0d8c105895106b901962018b6280bf18cc0e140398072017c1ba890280bf00e41c085f700720da4af782ab09e24b8c0fe88f70aae0f9201cc6b906d2231c972884125e5004601c80c500be072c00483190022574405340118296017c053828102da099c4b180090d9a0dac00180c5020e063447080650d9a004435586d310a21c6407d817f041204fc1b980dc82ff1aac36988531022214438c837b08be49c2008c0110da621449518d1d0e3220349a840118d4e004495e414b818a052a0b6c107018a2aa2083c0c5020d017e062805f020f041c0a5c0090221017e02f8009018a03ec280802700d2214c40888510e3200248bf92708263140c242411183be0c64a0d8653019f0d241a640c58072029c06286cd0aa22e2c30b40c5804e0054533864f0c5e1be4314857908d639c2053c009256500e60049296804f1a1c01380c5001200e441292968073031400480270d0e00e431895a512f500e60628009014e00e4361915129fe14a4aa340c5814e00e401380150d8a1b0436186b90d462fcc6cd80c517622fb45ae8b75064207b2062c6b9004e25944d440a7814e002401c8027002a1b1436086c30d460314067850309ee0e4c11c847b022245441bd8c1919e60c740f64111814e00e406784f7018a009c36286c30d0e20942618cb2819f03140538009004e1b1434380cf104a130c60f40cf818a029c00480390d8a1b0436186a3019e00248a8823f15e221cc5928ae50b864fb2067d23722a25bf492740c5804e1a1c31895a5014e00244df40a7804e1a1c06786312b4a0a7201cc6b90072538401c80091b3d00e601c805f8012506a01cc027007234ac35c94d68073009c00a86b90d8a1b04361803917e6366c5e08c3f1b1a253c55140398072009c36280090986154434384191b3d00e60048d04804f009c08880392be60dec02f802702221ae401c86a30da61b14af981cb1776041c10488510e32203452540398d8a009c0e5811100be1b0436186a3014e1b4c42888530e32204401c813103822fa45e48b850cc219942c88595018a18ec17282f30aae15640f081e907260d6c56a4131804e044436281cb0072346401386c5039600e41c180a70d46017c369813106ea302c42487a1063a5a0c1bd834e826304441bd8cf680731a8c02f80270222029c36986c3026207041a68853102216442ca81bd10a21c6442587e70fbe1984332863b2d0a0b0406d83bd203a22e45bf8449084a4e7c22d80392ab904c601386a300be044405386d310921e8442587e70d8a1b0c098849d021a0dec1ba832918ce052cb41834f01f5052e1bd88e9069e306a098c06f046211e491b849706f6066467940a78d8a009c0e581310222029c0838d6a8263009c36281cb06f6044460f8111020e532a013c6b9004e2f040988209060e052c0028bec82971ae452c86c50d822fcc3618bcf16ba0f245cf41318d721b0432f8614804f075c35c8377053a033c013813100be18e4ae886b919361ae43608bf30d864c740a593610725052e35c868f0ab24d7485d943108920b9431286f3296104c635c94bc804f04c435c80268263033c35c80050c3d041e0028290819f033c35c8cd4819f041c06786b90d822fcc4a7813108f252f2098c6b90d864c72083c6b90d8a3042067c6b914e5017e36186b9019e1b0c35c8b6f0222017a067c36d16dd006600c82070d82195c37d83c11c3e471203fcf5d05320a547b0401980fe0064309407f803201fc327861080ff452ca7693ff074a2c6200cc69f00321ae49d48fe3203a53b41a9838c803318540188290801304c403f80cf1716044400c82430012041c0a5909b12c5052e03f8111042e02ca098c20b0221041e03f8107019d046e64783751745044603f80cf006211b2083c031276d033e083807f0d3e002403780cf0c6216c41c68f3e819f044410b8009020e01fc34f806f0236355438080ce823701fc0378009035a)) (q (ReplayFast.packedGroup 6 0x4b1c0e48a7680b700a40128a070d0e1b7c5108dd10872374c335805b086a47dc655405b81a23734503802909e204943358ddb0582018c00786870976016c2c6859d03f215bc6e48ed101b606e46ea846308963a6c22c80ef01fe371a02dc029004a28846e8869f0d3a1a840988d6280a7034434f86df09b500fe06886df00a65092014c0291b9e00a46eb800f0d421a7401f8dd30b32148c2688dc5140e19ac6ed846701a2373416084bb02ca057c6e4817d1b8500a634f86a100b600a401f840f1cd500fe0078599007d00a602d800f01a21a7435080291ca6133c2cc8522807f1a7435084cf0a4500a6350869f0d3a00946b1801101b2003c02d80610aae281c3438057005200fc714866b0976137c73f8e11058206e4063858d03f215bc7688e7708c63a6c22580831c3603bc07fc18d0309031e34f869d0d42031c6b140298dc21a2cb7084cf0b3200a202dc025001e155c34f869d0d42103c02d803b1ac61664063d47d067d00ee012869f0d42103c02d800f140e034434e8e4f1cce015c2cc866b1c4a148c73784bb09a20b042338e0d0896396c0788172801f1a7c350813f004a003c01d840f00b70ecc21f843d1ccd00ee007805b140e1a1c01d80c723ee0ff421a40c78dc21694343868b1b2900fe34f86a1081e39ac8fb8f1d1c8100ee01d800f018e009402d813f140e1b8434f86870d421a2c510866b007e1be41f1853f01fe39ac0a591f7129239041fd82751539052e01d8a07027e003c510866b00b6031c01f869f0d3a4bd207fc0250d0e1a74350868b087e34c40a680ff09d100fe012865f0d0e1a2c88e843309d2176c2fc803f087e053407fc1471bf900fe06c80610d3a39ac7208e7f007e1154732834106d60ee491340d79c6e05346fa403b801e0094068869f0d42394c2078104801f1a8434f840f00b60594063813f140e003c01d80d7004a0344710843b1c4e1a7c34e86a10c260f842fc890c81af19ac012843b029606f406b846b0b1a018407f8e75058211a40af803d010637fc71a818d032e53746f740ff8d3e1a7401286a11ac600fc07f846908c239ec0fd8f1d1c8903fe0de82ff01fe0b0415d8e4502da392a07fc1bd0b1a018434f8083031a03fc516414b837a035c2c6806101a239443358e5708d205fc04180b90ed60dfc0a5417f81a2395cb7c82c71c72391c0b6c5f9232500ee012813f140e016c063800f02ca0344370869f0d0e1a74350868b1c7e148c0aa84bb02be05b406b81bd1ac6585423780e3036628b4335944b02fe395c71c8e091bf211a4b7c80f1007505fe06b803f0d3e1a84a2583e1049209d41498df71c0e379c44c80f1032e0dec961416d80c203447108e031be6036433581c72c1638b48d982c108d21042007c1651c4a06f40688e4f01b21a74350800f0a46055423784bb02be38340718dfd1bda42d4b1c874f05d1003e007816d08d211847378e690c9a4e120b6c1651c4a003c0b6866b1cdd05ce0af8dfc82db06f40688e4f01b21a7c160803d1c6603fe3d585172239003e0b28e25037a034472780611cce19ac2328e6f001e46cc0aa8e0d098e057cb058dfc818f016c09f8a07018e384c07f81551cf903fe012813f0d3e1a8407f40c7804a1a7c35080c71cfa03fe21f817e818f034472a869f0d3a031c13a86131c8617e40c38e72818f059471581b901a239543358e8105820364012865f0d3a2884736803f0876114407f8e7308c60ee473c938524fa07ec2ed84bb1c864aac95f405b81a23934063813f0d3e1a84012805b081e396c21d8e5d09aa47dc78e800280b700940b6813f0d3e1a8472f843f087a396c72e805b02e505b609f80c70d3e1a840a78e5f004a10fc2078e5a829b1a74350816c808f13d402340ff81b20c02063c14d027e281c73084bb01a2382c72681c70cd6398c160846900c2034472680d9082e1c8405c91250dc21b7c063960b086238c418b80ff0005061e34f86a1004a10ec0bfc40f1cd90536503813f0d3e1a8420780251cb610ec72e843524fa29da09fc6e10d0e1a74350868b1bb205346e2817f1bae13a425f80471b8634c409f85a482ff37640a681871b8a1a7435085230312374c263817e83131a8434e869f081e37446978011004a13c420d8189189a35ba0c3c14d030e37620c4c069291611120c3c4bb1b8a373c0e3806301a23734503816502be37246e1960b236619ac6ed8469001d05fe6e9846500ce03446e68a070d3e1a7435085a3081e37246e881bd07a619ac6ed800f239628ac216414d9b9e1b8434e86a102aa05340a38dd70b4a370c0b6c047097634c20a5c1bd03dd05161538c3a827f05646e7410781d633a2082c0d11b9a10fc72740ff80b25bba068c69f0d3a5c2a05bc4bb028a13541c2405b80b64992056c28d2a9249b2048c60500de024434f912d24fa0f8c7a685f50bf203fc88f80ad003a4a9419340ad806a0414b08846c80cb05740b1875518c50096012806505124a2a012c025018a0192012c0b7015a00945cd8b1f004a2e6c1c189f306f633ac27e830b0c2102de05b8025169902b603280ad018b182423640b78c0e0192056c025185602b406280251ab61ac41648065055613c40128d511ab602dc34e89112b0a352c1c3882c818b009496f40ad804a2d344bf8064814f176c0684025804a02b49044025820e009405b80650d3a) (q (ReplayFast.packedGroup 6 0x49320e4c00f045d071e00791208387003c48841bd801e3ab20dac00f1aa506be007889e835b003cba441a5801e17a20cec00f15dd065600796aa831f003cb514189801e5aa20c3c00f245d05fe007966682e7003c6c4416d801e558a0b3c00f2845055e0078d56829b003cae2414b801e569209fc00f0b7504b60079304824b003c8b74115801e510a087c00f0459042600782ac820b003c95740fb801e447a077c00f22090396007869a81c3003c34a8acc81b349dc94b40bba4f2020a05bc00f02ad029e05183ce80b7003c3724049814e005c024805b27750126024846c814f25cc00b409ba16210d204ac10b2959020e03780168093005c00280170d9a012400880828093005c024849e81070e449dd4049800a005e024801700760094041800f0046130c4128ae10d56351498d8d9e810700ec26180830046501c012803b002e506c1fd85030046020c00a8095081e2bc467f809b13aa33ca04dc0150a2e0ebc60090c6812b1a943558c228107009401d801700720124008941b0a06264c3f6885322be43a461140498076003c01184c3104a478a01fc64f0df100ee18c8017802e00ec1518025010600fc024850513e1012600482a328d60a8c14983b90706457c429881110961f7c3cc8a2d046226e450a89f9295a14dc2ca810b1a1a15842ae8039141e46fc5018dad021e039201fc03b054601240128083022a1b3404a8131007d02560fe88450212185a01fc00f004a020c8af884b0fce0a8cb4f8637007e24446b495ef0f2a00e2041c00f104a0252029c00f104901260048cd6807700241518bef004a0ec442587e72d3e00ec04a403f801e18dc6868911007100ee007862f25fe24445dd80390f2a2eaa014c631091600a201cc3a90106036415584f1007600fc106901b2b0a57bc6b883870072216c05d9206807f00fc02480d920362a9c04181cd010606bc012805304322aba029c0d9240e0efc05d8052807f020c0d780d9007600fc0128c4f203607f41b48c43079e555c10c82e50fd6481c38c80bb0cca02da024c04901de036401f901b06d218240538238809306bc01283f50926036401d803f2aae1fac0fe83690e320f3c17280e1081e03bc18586090492012404d8aa5208103be041846c81c3036401f860b0c0e012400182570cca36ba041c0d903ca00ea01fc03b01b20ea401f836516e2020c8e694c9222e0382041c10503ae036401f81050b8203bc07d8125107a54ec04140fb81b200fc1d480fb240d049640880d907520aac2788595075203641b281e107960e1c01f81050b8203bc378808386ea020a082c03b01b20ea401f860b01de0aac2788365119a2f644c092070de254ec1c3883d0f960f2c4089353036900fe07780d9075200940828bd5174e0fdc799881d0fda04945db9135007d0496012810517aa03bc06c83a9174e0d945cc917103be217c5e24105807603bc2ed861106ea32fc64981051942213c1d0410581b20ea40778025032a406c65740ef81b2041430480ee820b0efc01d83a903fa003c01d80d90752041432f836516e20f3c387846c820b0ea406c836500762dc40e691cd29920386070831281ff070427f849a81b303fc06c8f8281ff0dcc1bd8b6a81b303fc5ed80d90546170401d80f5033a015402c804f03fa0d8c09640ff97b62b2c06c40ef97ae0dd466040d981b20f140778bdb00760a4c00492070d4a06344b283b11096214442488530fbe1c64877881101fe04141ba8909192605bc3308665033218fc31d864105f24074224802508b614dc1fc80970ac21cbc212410590a6204401d8ba7033200944ba82a507ea2f4c8a98bb681ff293c1ba8a6a81df00c41df40e59132117206cccbf06ea2f5206bc501069d034606d8404818f0fec01240b798a2182c6294083997e182c6614039804a083401c95ee80c742dc783843b2179016e31c93028073406c1068d7d1ae2182c3038d811afe00e412d920680a7182c55840478476586a01fd01b178900ee01d8375294500ee4e4838316d500a6b4596e8801f00a4007815b007e009401d84f101a243f40a88755006e05840298e2f1bca035c7028df51c3a03542c68047032e463a029c029001e056c06886df0eaa1b840b081b3007e0adc34f869d145a28f2014c0250076003c0148e5d087245dc72d4029801e039c93c80292e2e4472014c0d11c9a38c4007803b0516000c138821309e200a434486870dbe1a2c25d80b71c1613a40728e5903ba338c313403b801e49e4073800f01a21b8434f86df0eaa443415b804d00b6059c0b0803b1c6e37c40298e2880b71b7c06882b7001e1b8434f8e5f1c620c5c6f581631c46014e0d9896e8077003c0b3803a807f5c3c007403d857a3ca201dc15b1c0100a63358a06801f003c503802900c600f2014c029004a016c21f803a807b00fc014802500b610fc278800f140e1a7c350859d081e19ac0828e0d1cde389406c81b9007a10d493e911d23ee176c734803302d638f499a8463089a38ca01ec029004a016c21f869f0d4200fc503840f1c1a003c2ce8e25037204143358e6f058203642788687097615bc7688e6908c610c4215803d1c7a0cbc1278e32807f00a4350869d004a016c0a6869f1ae610fc503840f08de37f40718381163600fc029405b80b637140148025001e281c34f86a1081e374421c8dd300c7) (ReplayFast.packedGroup 6 0x55bc2ab8181004a34f467481090dc6495a0b2c39b01be005c09e834b0bd617e40b390fb09cd0556036813d26ca1ea40b292a480db0e7c132406382c613c40ad81f7040e057c1cd80f301be005c09e80a503c205d41c380630aae47b47458a1b0381018e012817d29ea17f40ce806d081e018a036c16700720f0c17e8c8900da24a49f4807f02aa22b20bec3c306960bf46448ce9125201fc1ce887e82eb0094278839b01e6005c05281e126ca4a940ba855709dd05d6034884b23da57bca0a89f082cb191c6b2415f802e029412c415b814a4a5a0aac06910961f9c19b81550ab6263c56e8b33021a3c920aac337275a261a084c13123da07041c189f1066e261a079c0df002e04f436580a50a2602349ad847f03a255bc3bb8a2c81bf005c36580a50022144c046847f08ea28b2052c01703fa454c06f848d0149037e0ff81de814b454c0fe941b063201a442594150049027628c8f49013a029205ccdb50c1636ea044c3f5004901d603a81e5037a185a03ac0312ba2557c044407389ea0092033c0fb0499018631b81c280af0b0416582788027009411e83f70b96207c3c0805704fe09ec15e881d0fa6111c22185c10026184c30b86710cd601842078e8702bd01868208edf20a6056c0a884671f1a05847dc8ff9098205f2009c025047a0fdc2e5881d0fa6015c22384f10886004c155806120823b7c0a88fb909820a82030c025047a0fdc2e5881d0fa6015c22384f10556207c3c0827f04f6094c22182e50026019c2e091772d1a0a8476e84bd14c63b940ed83670281015e11e802507ee1704039843d00ae018403a86db2012410433b80df081d01d62e0823d004a0fdc02b80610c2e19dc81c840f09520412030c27500ae08f401283f700e601d403085c10172410481686db0c26185c2ed85f30cbe05940aa90531ff23ee4160846703721024404864481730b9402b80710b82103c95480b90c261b6c28d81fb073902e62e0840f00ae02e430480df8a3611b205cc0570b82103c25481050c2d015e0128073087a01d40308071047a0fdc2e5881d0fa6004c03387e30b82042486c8ee3207a4114954925f234a4184542904d08ce02e42ed80df0c2e197c22a905f00ae3ff4aa081bb01fa385c20340df8bb6103c012843d00c21824b48846d1b621ec42c6905d1f7a071499f86c70eca472c421905f22263ff4aa081ee8173170405c4073804a01c411e83f70b9620743e9801300ce1704827904308824aa486c903b0cb201cc05cc61306ce09aa039c5db2552103c821802500ea018403882e50cb217cc8d2905b209601cc30b865f0ce245cc22a90592606037a039c2c1081e124c36686092d2211b46d887b10b1a41547dd8463038a104405c87f70ed6142425f905922263fec1dd949280cf009420d8435267201cc2214013847a00941fb85cb103a1f4c2e08175047a00941fb85cb103e1e0440e87d30b82019c06a801303c63b7c13f84471dba103c17284f10c261b648a9864b14de444206ac4bb00e245dc3aa80e7221a09fc8208f4f009a05440b080d51f1a3ee47fc846f037203ca033c4bb047a00941fb85cb103e1e040c2904100ce01c40ad815102c21d54073827f1f1a3ee47fc8f4f08de06e406d80f38b1a066a033c025047a0fdc2e0801300ce185c338867701e60ada0c2c23d004a0fdc2e09177081e004c0339153025e29bc53c861682eb009420d81f9088611042788073081e05d4287937908da057e8808a7680e743642fc81f32071004e00984bb047a00941fb85c10492019c30b86770cd606148208edf209e042481c905300e601d4233815f02ca05547c68ff91f72361c0cb81ea830b170411e8249004a0fdc0098067081e17041248a9522a6020c4c64067818a00940c58515081e0422009c23d004a0fdc2e5881f0f0220743f187d30b8209240fc81e31dbe3b8413f844704f63b74598840f2d1a019c17284f104a60af430986110db219ac744847f294221740c58cbb0556197c0f68ee701aa13ac811854b2c2e061450b8ecd08ae004c37381b727c1078e3098611004a078c21e820122e2103c8204201804a1b6ca3f8109081e4aa40c581fbac2a09a20f1c6bd209e103c308867708fe062c32c961503c507e6012841b086643fc22183e72082184c3088677091240e47e281f384ea40b20f6cee71dc2177c7e8410982123b7a0e7c1cf146d022e290808a83bb560c4bd408b81160aac95941cf86fa29fa084d04f087a414206cd04f05363dba045c1ed0a420aac88a80d9011607cc08440d9839e475ca76914b03ba148400a8563055603620e7c1fb0b2e2e2c0fd857503da14847e787ab039e0aac00a86b903f2074c88c852b252d07e60f6852103f615d42bc8fcf0f66073c0fc816a83f7148488a82ab0cd65a441b384a6839f148433581ed039e16742d080eb2c66478449486070cb907e693c81ed83da0a5c29082ab23e907b635c8a0b03da0abc88887d503f207ec29089dc83f700542bc8e7083f314841558a0b017e030400a8d43252d07b62909115055607b450581f2819b0334671957e83e7154476486b90b42038c16185970dfa53b496783ab000d07b62908a0b23c215e40f680c1042a06f423841ed81c60332007c00f067507a60078b3883cf003c33441e3801e0b420ebc00f2935074e00784dc839b003c20c41cb801e)))) (q (q (ReplayFast.packedGroup 6 0xec00b4061802a017401381c880bb18bc9814017802a0aa400b8ed480774bc40134031806218dc01d934b0b42016a01dc03100ea24bc185863708d6495c16c8ce9205218dc018807503960174096803b07da05ac53b8f1708a500c602496152c2e0c2c27e94b100620184309812b076d00ee01886370076026202ec84f009100160028c7680af00141bb4049800a26a2008c00513d100262408038800b00240028010802f18cc14686510c51004600b839a8013002402486cd00220e4408c4011802e4eda004c0092566012404080108093024c9dd8005802e1b340028614808b036c07e403b8eaa49ec1b7402385de308200bc023002e00ec0118119002e008c0318023002e2bf40118049002e011418c91c3026501163198049064a0c8c34c80690d92008c2db801703be015c0c9818d008a0ee407a81d3049a017402a96c100d60dd464b891719a6035c652406b90a6204400b8bbb17de1404057859524c600e2022c0230089015e011806a8093012436481ad00ae3f54011969e80af005c011805700c70c6403a819280af008c02b806303be0124011801700de1574677406f8022008c0474063804601a40248057002e48e489d81de80af16dc36480e5002e015c0c940498092018c2db8167007230e400886c901ca11dc034884921de212c3ff8023002e18cc7248281036a01bc1b0898503bd01be2db863315ea05cc050806f01ea4ee402c80e880df008c08840638046012403781bd00ea018a037c0230125012608c80238b6e2e0c3188605004602cc7f8804900de020c0b68167140208dc11092151056013c09e851724d205aa041c023016601245c1869901062cfc21785172d99020e23e849880931814318802301661b240378049048a020ca8f8487002224cc04b85f12c9e063c0d18090812f121c36680292815020e0378049048a008400f863100461b242db939d046e0b6c523404980de18c401186050b6e020c02480970241020e0378b8301660094034885310223fc4366808d048628040ef813101c210bcaa9940a809345e403740298a5e016a011c60508da18c404185b70046552402490f30051012631885b7039a0a7c2a4964f258a08dc2f7800e804701243028023041600441e6918108e100a6318808322f24b140e584528047008c02480250a06506a011c6cd06d6008c31880290c0a16dc04d80bb1e5657fa04dc63101060094366836b0baa145c04d9279016d025e2e786cd0c2a3fbc8bc81570165024e00b8192811f005c5f7801719ad01ae0048045802e0c62011c017008a01ac0228427011e0044011858d0d9a00941c88131017a004401180450daa2144429871910220dd44448a750702198433285950b22157c2b0864106f60342047c18d008a008c01280490a0a01a442888530e3220441ba88891a6a02f41bd845e808b023c0228885136e34d405e8d1d0012296c1d88a49144e07c48fe8198811f005c5294045802e294c4c580110046163496e8a5b12be457c429881100de16445138d0d0aae090c12282630071008e68e80230382289c52180750ef5008e68e8375144e109c03a816e802f023c94b8009004601a4425808f0ffe011400b8481007211fc34a8477014a18cc48e930f1b2e21f406f408f802e011405280578902120c34a8633050a07c200bc5c100ae005a043c633056205ec15a4057814a015c51680810089015e02b80691096205c02282310b960fbc46d929680af03d402b80691096205c11885cb07ee009202bc0cf014a015c1518045001218cc10d81f1010e04fc07a823121ea04ba043c04500ae029406780090c66086c0f885530b82089c07a405792d62132022c0450047130c0528053004501162e080691096205c3f38135008a015c084808f043a021c4ad832b00c62da2047c109019d015e02280691096205c0528057011e194c4ad8231145a01d40ef408f814a18cc02b81350022023c02280690b821b34049837506f2266410480750162077c5d6880b0b6e2e94057803901ea1eac2a68157014206c494380ad1d49024e00883751765015e09a80450b8226c4294837300c62832022c11b02aa4bcc0c6813500d2212487788510e32212c3ef8011014a0a4ca0d92ef00ea57bc33086650c760b0402b8bc311862d9c352863f0c664cac224845b08ae15ac02280970e5a105c1cb85611d15015e03488510e3204d497780a525e6506c03a95ef0cc2199416082e50c760ee40aa818d0022214c40887d110961f7c40b829306ea32b4352871b0c664cac224845b08ae15ac0498045012e0adc8d487310462171c3b985ab00ae20fc114415582aa49746534155826a004497780b12b9504d6084941b026a01a4425881702aa08c408480a512b606f46bd4155821201a442587e7004a055401c8993283505560528061145904d608485c1022104260848024825f32641ba8bac821301a442580f5046258bc17d83751af103ce4948ddc81bf26ac5bb817717a1029656592b280af01a442588172742214438c877f065e097413082ed00ae198a036c32f1802359a031c0630d9a4acc097811080c74accb4893590d9a0a3c031806910961f7c94b8319283649dc067809307fe1172031c0a500c6082c94b406382be0e6c07980df002e04f436580a503c2056c10381f700da018c0aa83c302ca53d409a888b2cf2) (q (ReplayFast.packedGroup 6 0x147c02b803519b24e440ac8031001102ce05392968163506c053c00506d2029a057c435015d029e00282ab0dde1e2c0028289014d008600e8021030610cc000c0011bc2020474240afa08641040408edc815b031c9b1409b8d5e157404d40ab802a1842007c00f227d0296338846c8143181c002409d84da09ac065802f0281017612b805c80470bc4011409381260274786806f2195027603580811e1d024e8638f0b00fe4312046c8810009015e2a9805680eb422c0024057842a0012018c00501165a4404c4005800a015c03a803108d9021e03089ce80f70184900405d847215946de404b81263e72024d0ab010242b201ed523096100d68a9804900ba549c01e847f0a22564401a936b2d1a1af403d82dd02765a94308801527ca43fc0a1804b294101ee02e93e50189017602e811f08fe560c01a86bd0a22023403d86371e5e45c48e884af03d2051c4be81e709d501ee23f851100f6021c04e8756810f11fc35e8511055600d402e807b01e610bc66d8117023e16e40ca810f010d012e025803d24dd01ee30880358c0e11fc35e8511006a54f403d840b1b0602760a393e280bb1444155847f03b900d623f95830d7a144415586e300ba103420585d5095e0b7409b897b263207a401a405d8a221af48b8847f011a3f6c0a3805c811b22a40468056813701947ee4099809a169204bc03f039901d603a804881273a8c0408f9e8123002401e84b2811f21ac03f8ee2804b1104012408388420092040c43b004901fe21e802480df10fc012406b88720092032c4230049018e27c802480c313fc012404d8a4a162a025c5250b0d011e2929174807315bc01c403f8a9a00e201ec54b007100ee2a48038806f182c954401193b20042014c6e30191005e073917721fa013400b8cd908dd005e8bb800d003218243b6866b0cee49e487e801f00520aac13580370eaa0094305803b002e00f401f8f1f02a20584023900912f24044853906b1eca3f2c10980f901a6107c20e82550372049c22740478556506c02382ef1ee20fec690404796822b441fd9050807f00fc012403d8556108c01e8d2d007f13d4a0d403d884653f4b5b903a802f009432f803f084600f427a8a2f07c2005a01ed057219e42248538f73080200f201fcabb14722a841fd84f51ee100ee8bb800d003218243b6866b0cee49e487e801f005200ec055860b07c20aac0e782ab145251b440a90ef002a0df45188a25147e4f7c812815117cd00ee305800d00321824335867722ee1db493c90fd003e00a41558671007657cc02380610d7a4f7c0a884eb007e139a023cb2f1b1608ec17789eb207100ee305800d00321824335867722ee1db493c90fd003e00a4025826b0ce2011c78f8151007603bc2734047802a182c00680190c1219ac33b91770eda49e487e801f009a00a402582ab04d600dc3aa8025008e4b440318b3515d62c9c5888b4527be095c1fa815102c215b48438f911eae3f0c8018ad505ea190c08681ea80c700948bb8ae104ae15b4177860319ee0fd481640478b1a45dc00680190c121db4335867724f243f400f8029055609ac012860b07f6493c87e804d0eaa49e48bb807100c651b440f878100ca28340238ae680cb03e406a406380e2095c0d080031fae419c7c88f5702a2058456382f51f860bac80140619aea2ca445e8c368097039c237403b847200b482b90610bbe40c2014c26b0eaa0094305807109e21b6c0b181530a3e14642908029000600ec11c910b04ae09c461b8c4707f6425a01dc0030076442c21183d48077182c00a865f0076317405c8d8b1b820b140618387078e348201dc03b165e363c61e95ef047636dc162403ba7920fec143402984d6009430580150cbe000c014803b15822aec5509377156d00ee012910b084642647b590b3217e0b042008f28805308e45188a9915562af41fd85df2165006631b86770031006e012826f274e31041f88c5e801b19c433b90fd001a006693c9344801b0134025860b04921afc19780150c1219ac33b876d2c760d9c2b486dd09e2054c0b1800d01960ae42c4801901ee006c7cd8357078e464c301807f2d8a0e2c41d401b82a607d40738210803340248218f8b1f6e3fdc823846501e2131c225400d86ce1afc36e815302c6012c00d801f049209a496b888b23b2062403f800d079e3ae2006c04d00960754006806523c9005600c801507724acc00c83b90052213ca0d4015807600943058019077200a401380610c6e59ec01c847b002a0c6456183fb125a545a00ac015037e0062030d60f003300ec305806123a2018c4c0801880c700a4030884f004a018c5718637038600e4a0d847b004e005400c806b170e2dec0c880fe80d701ac89a8569141901ae3f5881b06ea01a6639866718cd018e305831880c300649598995130100fe34a88b28053006405a9296803300ec00c801500520f7200cc03b0d72009c00c860b007e0274959405d89d600fe0f38432803300fc00c803a807f00ec4ca8d4e805300ec35c862f0c9e00fc02e80290c49017601d86b9007e15fc12088ef0d2a0174066818f1b420c3400cc019288d017601d86b90c5e364402d403b800a00c60188056804f009c3048056804f009c3048030804f1824002401781b2428200ac01501160174013862f0c9e005c38f82410c5200c40c7401780c2) (ReplayFast.packedGroup 6 0x11bc071923f055e3c1c07b83350aba00b2005c08104ee4262002cf0104ee425a001c0030056054c01181a3000a2aa2004c0750022000c015927901865c1c0048149029e007c02a8139001600840b8401f8006056c01780668023000c2e08011003e00be92d802306b1007e01585c10012053c0a4800b0165004600185c10f5600ac0ad927901865c1c21b86110cee019c02a8009029e052409c800b0042004400f802382de11ba00fc129003e031c4f7400b80aa3cda004c0030f56056c49492790c2219dc16b8fcf049200240b480eb001603ec033802f06ae041c03e8022805f09a48c9807d031d002e0018ecf27ae222a004c00303ea056c0d780591115000e0188027001600ac05c809d02a605240b080c3007206fc0018043006e011c004803f03ae0924017839c808f00ac2788ea3009609cc13a8da70cee062a01bc0430062009c005802b01720274001891b029e05240b080c3037e005456d9593035600247d0805d006d010e441802b01720584005891b029e0524ac981aa8073135421a4031805602e401580310c22057c00581611d965a3c0a081010b620392018c02b001605840188ecb028100c601c80470056030c02180a102c2002c0808103082a3f3c0e381a502ca028c1ce81b10061011e01581611552002c0ec812c808700ac0b0800b0086055c2f680471d965a3a023c11501ca032c08081408087027400540398016054c0154033807e075a005c00b006600a6013846c8017002c059803308da00a451381bf031a0a4c31b884f03ae103c1f08f01007206a475d8f6880733c040c68ebb02d2061c7b440298066002c23681bf25f600e412487ab0086005401996152c2e10cc335812b0051010e186846e807300cc005846d25f6067a017c0150cda00ba00ec433086a0f9c6a08196801700ac01980b302ba058c00b80e71d96443400e8755001606aa017c12f005d00de01584f1136626b45ac80ad16ad002600180bb005613c43088015001226cc0a280c7006e00e40e08b5101362d7a01cc0c7021a1c4c4b689b5137a1fc403286af099100de5ac810d1375002612b88d306f60022019c161005500c60248efe805f000c51d807702f900a60018113005205f2015c16b01dd00368e0804f001a0932014c00300f201442ef945e803f42ac84b83bb2029006e01e8e83023100360738000801302c4086814c800f06d40378007034d0006000815b0131001e04081b8800300040df8189000201d400381bf016a06fc05f80c1025a00cc003843301da16d4a728093036205d40bd8009011206d4177800d05e206ea004c06d033230d2000c033000e10cc308846b002a030413680bf025a00bc0008183008e00fc0eb82491272485c04980ed036206740ba80611dc500060038611005e02fc0008141002a001c060826d025a00cc21980eb003e03b407180370126051c00d88cf001205b40264001802a00cc003843301d600d40ac8167242e11ac071811d11ce0002003c0a10066007c209815700c603bc371802701d611b470a802b1e2a00a40c0802f003e010c0038031024500ae0508033003e104c01580e301da0724049819b00c61b8c0ab80eb027e049408780fb096203540d882af036a094403583bb02ed00ae03186e3005600bc00f85b9004e055c019911d1d7a11b470a84d702fe00e409f800f0c5907260ab80ef033603248c0419b804e0626045846c8303055c04cc0c901dd018e07680e3068a0642026c19b0312026402681811eea018c0ce406b8cb23b8c03f806b1dbd01be035806f1df506d677c90a100fe428a0a3c1b5012636940d84001a302047404980e30312051c00041818ab21594aee40d582ea031c0c040a786ea0352011c0a71dad00360538022800b00340024017802e001201bc0370009006e053801a80d3029c034408b811600120e2c297000901b6053806c8387029c25240dd814e03720dfc60b0009069e0d380048377029c1ed41b99d3e00120dbc0a71585017e00280a700bd06d60538234800f029c00341b1814e29720d6cd110009068e5ee80048343029c5a5419d814e0e220cdc0a704dd06660538c00832f12240024195814e0c620c9c0a724e1064605392b2831f029c7a5418ba0120012008c0a70021062605389ae830b029c1cc4181814e317a0bec0a7162d05ee0538aec82ef029c3014175814e31020b9c0a728c905be05395ec82db54d4002416b8b2600120b3d3e3000905968a5800482c31484002415f8dae00120adc6bf0009056635e800482af1aec0024155814e297a0a8c0a71a35053605389e48287029c633413d814e22aa09dc0a7141904de0538b7a826b029c67c4133814e33ea098c0a713cd04be05383ae825b029c1d6412b814e0ed2093c0a7170d04860538b88823f029c522411b814e2e1208cc0a71719045e0538d248223029c5a44109814e307207fc0a7184103f6053831081eb029c53e40f3814e2a02078c6db000903be36e800481d3029c56340e1814e2c4206fc0a71625036e0538b0e81b3029c58a40d7814e2c2206ac0a717f9034e0538b6081a3029c63840cf814e31d2066ca8716ad0166002821f00b23ec41f586bf029903261b38004818b029c68e40c38a3e001201ec0a72b5a56aa004c057001200f404840bba7be001205cc519000902de0538350816b4ed43084031800a))) (q (ReplayFast.packedGroup 6 0x1e0008005004e001c0de838101bd001e000800507060532001c46d0002000c0138150800700340588061001a06540588001000a009c0798135047a004c1c19573049200cc0a64001800e0004001800506ea0342000c001171602cc0df855108d9001e1bd8004800300147b1800b00020e04002400195be003406282570002022c00380fd000a0dec05880db027a176c0d6808b02d6007c0c6806120d62aa400e8ecb211206140968083222641f40229006800300048ee40078002000c00281bf002a335a000ca270002002c56f4001800a0e04002800300020cbc373817a8003000418e8257226e24dc1c080e1037e0362001c00d01620014003800b0005001e0028009018e176c2e08611001e001c00086b5063a16a441188610bc252a420d813b231605ac00f847726d21392007c015016e253c23d8763006621f2004c005063a00aa002c0050189001e40b946c800b001400b80a1036d001600381c101160012003c58d00ea001a002c0090016001400c86e7000e06fc0078b5a8033000412b8018800f00142ed80070c2200545f7800100162d5c0668019871e52a437688630d0217fa00bc0070329003e00d8838800f064400292ad00a60704003800d000a0dcc04b855b01622d940308016800f003401680070b820062003c0070b82009446b800d1786003c03080530381003e006801f081e5a5c8514007802a001c004d3cd0009001e005800d032200240028027000e52a443088630fce20643c78bbd018e003c0e080532559003e0068bbd000a01ec1bf809713490016006811f000a03a4058800f023606fc050812101fa007c17880210116002c0d681c101ba01848354021800a03a4007811b037e048408f82f10142049c08c9221106e1df4011802104f9008e00280e9001e046c0df8121023e028409382f10232488441b877d004608c440c80010d5a007c07e807104e6179c005841b1e0a023a011c00501d2047c007811b037e048417880a104f2008600581c2801f0034007811f0162031c00280e90342172c40b8835004e2574090400f8b82049c01780ab02310016002800f00330054005805f0c210016006800f002a007c090808b0382002c05880a100c2049c0d680dd000a008c835400f8232003c0df811f0142049c09080d305ce0082007c119001e009c093800b022219ac00c400f801a046c058800f07fe04da007c11b0242003ca09800d0c6602c440b87e70b8a19fc01480610382052c0594029801a126c058400f823200a401881270016009c00781208063046c017c11f0002002c088878f10521c7463f80d2805306fc09080a1024e008e32f81890cbe176c00580228043002c088400f818a009417b811105e203a40b580a10042006c06983210c6600a431d932b039a003c01d846c8053003405880c728e21bb413885ca80470314012801b00462fc45ad80a916e6000419086ec80470bdc011402597f20bdc08c4023823e049c41c89370221008652982f70235005e1ff9156801b0034052801f00ae016a006d1db016500260138001036d001e9a7811080070dec05340018016008431e80230bb6184400f800100ae0412000c0210016000498081548003002c00080070bb61844038801f0dce0034b83800904ea19dc001400d8c76176c0058001000e1844317808500e2007c33b808e801301c47d8812f01260354840807f2105001e2ed863b02f1000631d85db02f218f400480070dce18f4010800b00020024006812f0bb618ec07c81b106623c341358024801b005c05e40098002176c004800d002e1842006c23122ee188a004c00b004218f43738009037e03fc782812f181e0e2c01440098002002c01085db0dce18ec004810901f20cc4135812f2c4200a2004c00100160084373823d01f2176c31d833104d604bc00d80288003000431e80210016003437392a3037e09242ed8fb1003e18ec1989335273604bc0498f1100120352006c01f001a008e0df92a28003002c00f85db00021844782862322ee008a000c0170bb6008c872826b04da08ac00080cb008100a678680258bbe3bb2011cedb0bbe3b82010c023004218f4090863b003306fc08d832f0d5a176c373811f01ba0094074833104d604bc01e80d31066007c3d3907d104e5c3403f80191dd900960df832f0bb60a4c7eb89cd04760924032808100fe04ec00f80352062414490b826a8047008431e8373071e0cbc2ed86e7255a06443198053038249440828023007e0c545218adb0ab604bc83f4023806a014c0e081bf020a00fc0ca833d010e2d9a010c37b0042008c4a780c48047007c01085c10c7a11dc01280b1006a015c09d84b107de51b4011819303ae05da012c16b003e00842d48479027600942ef82d3102a00bca36402588f204ec0b5801f0b520c74356802505a6179440a88290e3a0ccc1ca8028804b170412b80c728da207440f87d30f3e009424a8061295a05dc213805301e900be01a802d818e02c2015c0c70b5201cc34240298bb601a2011c815103e47cc3cf80950121008631e837b032a06fc1ba80ce800f06fc05e4003800e000a00fc0f100050046075802708e1002e06480028013015c25c4005802a07140b940038006022c00a846c800700ac0b08029005602e403a802b0186023406280090006184433b80af000a0e748c984350016) (q (ReplayFast.packedGroup 2 0x2c400280030cbe031c20780c5047a001c07e824920720bc400980d6800f001c00283750285001e0068195000602c40638005000e031411e85cb103a1f8c22b84490e2620d4330863b1ecd001e95b8003801a06540588001000a000c003811702660314008838305aa04c40858551070206cc238809f01b1) (ReplayFast.packedGroup 0 0x6028400081b6800700141bd800d032a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36668 : (runProg 6 (evenMask 217) (s36668,get4 s36668 0) p36668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h102 h103 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7413 u28 28),(R u1 Z4 1)⟩,⟨Z798,Z5014,Z798,Z798⟩,⟨Z1732,(R (R Z5420 u93 93) u102 102),Z1732,Z1732⟩,⟨Z2658,Z6154,Z2658,Z2658⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4125 u84 84) u90 90),Z7605,(R (R Z190 u84 84) u100 100)⟩,⟨Z1023,(R Z5122 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R (R Z5524 u93 93) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z6706,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4383 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1207,(R Z5232 u93 93),Z1207,Z1207⟩,⟨Z2254,Z5608,Z2254,Z2254⟩,⟨(R Z3263 u125 125),(R Z6840 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z632,Z4927,Z632,Z632⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5344 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2446,Z5765,Z2446,Z2446⟩,⟨Z3515,Z7060,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3784,Z7461,(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5056,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z5440,Z1771,Z1771⟩,⟨(R u117 Z2761 117),Z6306,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z290,(R Z4191 u90 90),Z7705,Z290⟩,⟨Z1105,(R Z5152 u84 84),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5543 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6737,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z484,(R Z4412 u93 93),Z484,Z484⟩,⟨(R u57 Z1248 57),(R Z5256 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2287 76),Z5638,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3351,Z6885,Z3351,Z3351⟩⟩,⟨⟨Z680,(R Z4945 u90 90),Z680,Z680⟩,⟨Z1585,(R (R Z5362 u90 90) u100 100),Z1585,Z1585⟩,⟨(R u104 Z2495 104),Z5801,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3572,(R Z7134 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R Z7523 u28 28),(R u1 Z40 1)⟩,⟨Z885,(R (R Z5073 u84 84) u90 90),Z885,Z885⟩,⟨(R (R Z1839 u40 40) u52 52),Z5472,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2834,Z6434,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4271 u90 90) u102 102),(R Z7763 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5186 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z5561 u93 93),Z2198,Z2198⟩,⟨(R u121 Z3055 121),Z6761,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z545,Z4555,Z545,Z545⟩,⟨Z1373,Z5298,Z1373,Z1373⟩,⟨(R Z2344 u125 125),(R Z5674 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,Z6925,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4967 u93 93) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,(R Z5380 u90 90),Z1638,Z1638⟩,⟨Z2560,Z5856,Z2560,Z2560⟩,⟨Z3641,(R Z7217 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,Z7563,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z5096 u84 84),Z943,Z943⟩,⟨(R u7 Z1992 7),Z5501,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6558 u28 28),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4309 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5209,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2234,(R Z5588 u100 100),Z2234,Z2234⟩,⟨(R u126 Z3205 126),Z6799,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4907 u84 84) u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1393,(R (R Z5327 u90 90) u93 93),Z1393,Z1393⟩,⟨Z2411,(R Z5712 u102 102),Z2411,Z2411⟩,⟨Z3446,(R Z6982 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z758,Z4984,Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5398 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),Z6038,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3675,Z7300,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7427,(R u1 Z9 1)⟩,⟨(R u76 Z802 76),Z5019,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1737,(R Z5424 u93 93),Z1737,Z1737⟩,⟨(R u116 Z2697 116),Z6190,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4133 u84 84) u93 93),Z7614,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u53 53),(R (R Z5128 u84 84) u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u121 Z2123 121),(R (R Z5529 u93 93) u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2951 121),Z6717,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R Z4389 u93 93),Z436,Z436⟩,⟨Z1222,(R Z5236 u102 102),Z1222,Z1222⟩,⟨(R Z2265 u12 12),Z5614,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3321,(R Z6847 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z650 u93 93),Z4931,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1554,(R Z5349 u90 90),Z1554,Z1554⟩,⟨(R Z2452 u103 103),Z5773,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3524,Z7075,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3792,Z7483,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z5060 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5447 u100 100),Z1789,Z1789⟩,⟨(R (R u117 Z2769 117) u125 125),Z6334,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4200 u93 93),Z7727,(R Z297 u102 102)⟩,⟨Z1115,(R Z5158 u84 84),Z1115,Z1115⟩,⟨Z2173,(R Z5548 u93 93),Z2173,Z2173⟩,⟨(R u57 Z3021 57),Z6744,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨(R u30 Z1294 30),Z5268,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5651,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3357,Z6889,Z3357,Z3357⟩⟩,⟨⟨Z696,(R Z4950 u90 90),Z696,Z696⟩,⟨Z1597,(R (R Z5366 u90 90) u102 102),Z1597,Z1597⟩,⟨(R u57 Z2509 57),Z5817,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z7149,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R Z7530 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5077 u84 84) u90 90) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨Z2850,Z6462,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z328 71),(R Z4279 u90 90),Z7773,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5196 u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,(R Z5566 u93 93),Z2210,Z2210⟩,⟨(R u121 Z3059 121),Z6772,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4584,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1377,(R Z5314 u90 90),Z1377,Z1377⟩,⟨(R u126 Z2377 126),(R Z5680 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3415,Z6939,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z4971 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5384 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5970,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3647,Z7241,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3898,Z7581,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5106 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),(R Z5511 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2908,Z6606,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z368 71),Z4317,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1184,Z5215,Z1184,Z1184⟩,⟨Z2238,(R Z5592 u100 100),Z2238,Z2238⟩,⟨Z3231,Z6807,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z593 76),(R Z4912 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1439 76),(R (R Z5331 u90 90) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2423,(R Z5732 u102 102),Z2423,Z2423⟩,⟨Z3471,(R Z6993 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z774,Z4989,Z774,Z774⟩,⟨(R u65 Z1703 65),(R Z5403 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2640 116),Z6058,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3710,(R Z7322 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,Z7440,(R u1 Z15 1)⟩,⟨Z811,Z5027,Z811,Z811⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5429 u93 93),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6218,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4151 u84 84),(R Z7643 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5136 u84 84) u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2131,(R (R Z5533 u93 93) u102 102),Z2131,Z2131⟩,⟨(R u121 Z2956 121),Z6723,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4394 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1230 u84 84),Z5241,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2271,Z5618,Z2271,Z2271⟩,⟨Z3325,Z6856,Z3325,Z3325⟩⟩,⟨⟨Z654,(R Z4937 u90 90),Z654,Z654⟩,⟨Z1562,(R (R Z5353 u90 90) u100 100),Z1562,Z1562⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5788,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3546,Z7099,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,Z7497,(R u65 Z32 65)⟩,⟨Z864,(R Z5064 u84 84),Z864,Z864⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5457 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6362 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4256 u90 90),(R Z7738 u28 28),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),(R Z5166 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2183,(R Z5552 u93 93),Z2183,Z2183⟩,⟨(R u57 Z3031 57),Z6749,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4470 u100 100) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,Z5275,Z1358,Z1358⟩,⟨Z2325,(R Z5663 u100 100),Z2325,Z2325⟩,⟨Z3375,Z6893,Z3375,Z3375⟩⟩,⟨⟨(R Z703 u94 94),(R Z4954 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1602 u93 93),(R (R Z5371 u90 90) u102 102),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5830,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3610,Z7195,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,Z7542,(R u65 Z65 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),Z5482,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2855 117),Z6506,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4288 u90 90),Z7800,(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),(R Z5200 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2222,(R Z5571 u93 93),Z2222,Z2222⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6782,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4610,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1384,(R Z5318 u90 90),Z1384,Z1384⟩,⟨(R u126 Z2390 126),(R Z5688 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,Z6955,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z740 71),(R Z4976 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z5389 u90 90),Z1659,Z1659⟩,⟨(R u116 Z2598 116),Z5998,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3656,(R Z7250 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z141,(R Z4059 u90 90),(R Z7590 u28 28),Z141⟩,⟨Z971,(R (R Z5112 u84 84) u93 93),Z971,Z971⟩,⟨(R u104 (R (R (R Z2079 u100 100) u102 102) u103 103) 104),(R Z5515 u93 93),(R u104 (R (R (R Z2079 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2079 u100 100) u102 102) u103 103) 104)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6638,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4371 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,(R (R Z5223 u93 93) u100 100),Z1195,Z1195⟩,⟨Z2242,(R Z5598 u102 102),Z2242,Z2242⟩,⟨Z3254,Z6811,Z3254,Z3254⟩⟩,⟨⟨(R u76 Z597 76),(R Z4919 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1473 u61 61),(R (R Z5335 u90 90) u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2430,Z5753,Z2430,Z2430⟩,⟨Z3500,Z7012,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z785 76),(R Z4995 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1713,(R Z5409 u90 90),Z1713,Z1713⟩,⟨(R u116 Z2645 116),Z6086,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3718,Z7392,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R Z7449 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z5040,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5434,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u117 Z2748 117),Z6262,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z269,(R Z4182 u84 84),(R Z7690 u28 28),Z269⟩,⟨Z1082,(R Z5148 u84 84),Z1082,Z1082⟩,⟨Z2151,(R (R Z5537 u93 93) u102 102),Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z6731,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z473,(R Z4399 u93 93),Z473,Z473⟩,⟨(R Z1234 u84 84),(R (R Z5247 u100 100) u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2278 76),Z5632,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3335,Z6865,Z3335,Z3335⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4941 u90 90) u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1574,(R (R Z5357 u90 90) u100 100),Z1574,Z1574⟩,⟨(R u104 Z2485 104),Z5793,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3564,Z7121,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,Z7514,(R u1 Z36 1)⟩,⟨Z875,(R Z5068 u84 84),Z875,Z875⟩,⟨Z1820,Z5466,Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z6406,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4261 u90 90),(R Z7747 u28 28),(R u7 Z317 7)⟩,⟨Z1129,(R Z5176 u84 84),Z1129,Z1129⟩,⟨Z2188,(R Z5557 u93 93),Z2188,Z2188⟩,⟨(R u121 Z3045 121),(R Z6754 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4506 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1368,Z5292,Z1368,Z1368⟩,⟨Z2334,(R Z5670 u100 100),Z2334,Z2334⟩,⟨Z3382,Z6898,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4960,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R Z5375 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z5842,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,Z7207,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7549,(R u65 Z69 65)⟩,⟨Z938,(R (R Z5086 u84 84) u90 90),Z938,Z938⟩,⟨(R (R Z1947 u40 40) u54 54),Z5492,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u117 Z2864 117),(R Z6534 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4295 u90 90),Z7829,(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5205 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2228,(R Z5579 u93 93),Z2228,Z2228⟩,⟨(R u116 Z3106 116),Z6789,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z584 76),Z4667,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,(R Z5322 u90 90),Z1389,Z1389⟩,⟨Z2402,(R Z5699 u100 100),Z2402,Z2402⟩,⟨Z3430,Z6964,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R Z4980 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),(R Z5394 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2611,Z6018,Z2611,Z2611⟩,⟨Z3665,Z7274,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4082,(R Z7596 u28 28),(R Z163 u12 12)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5118 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),(R Z5520 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z6662,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4375 u93 93) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1201,(R Z5227 u93 93),Z1201,Z1201⟩,⟨Z2247,(R Z5603 u102 102),Z2247,Z2247⟩,⟨(R (R Z3258 u125 125) u128 128),Z6831,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z620,(R Z4923 u93 93),Z620,Z620⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5340 u90 90) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2437,Z5760,Z2437,Z2437⟩,⟨Z3506,Z7054,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z791 76),(R Z5006 u102 102),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1725,(R Z5416 u90 90),Z1725,Z1725⟩,⟨(R u116 Z2649 116),Z6126,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3729,Z7403,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,Z7415,(R u1 Z5 1)⟩,⟨Z799,Z5015,Z799,Z799⟩,⟨Z1734,(R Z5421 u93 93),Z1734,Z1734⟩,⟨Z2665,Z6174,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4127 u84 84) u90 90),Z7608,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R Z5125 u84 84),Z1025,Z1025⟩,⟨(R u121 Z2117 121),(R (R Z5525 u93 93) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z6713,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4384 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,(R Z5233 u93 93),Z1210,Z1210⟩,⟨Z2256,Z5610,Z2256,Z2256⟩,⟨Z3317,(R Z6841 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z646 u93 93),Z4928,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5345 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2448 u103 103),Z5766,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3517,Z7061,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,Z7465,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R (R Z5057 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z5442,Z1773,Z1773⟩,⟨(R u117 Z2764 117),(R Z6310 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z294,(R Z4192 u90 90),Z7708,Z294⟩,⟨Z1108,(R Z5155 u84 84),Z1108,Z1108⟩,⟨Z2164,(R Z5544 u93 93),Z2164,Z2164⟩,⟨Z3018,(R Z6738 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z491 u90 90),(R Z4415 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1276 121),(R Z5257 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2289 u100 100),Z5642,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3352,Z6886,Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z4946 u90 90),Z689,Z689⟩,⟨Z1586,(R (R Z5363 u90 90) u102 102),Z1586,Z1586⟩,⟨(R u104 Z2498 104),Z5805,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3574,(R Z7136 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R Z7524 u28 28),(R u1 Z41 1)⟩,⟨Z897,(R (R (R Z5074 u84 84) u90 90) u93 93),Z897,Z897⟩,⟨(R (R Z1841 u40 40) u52 52),Z5473,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨Z2842,Z6438,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z324 71),(R Z4273 u90 90),(R Z7765 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5193 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,(R Z5563 u93 93),Z2200,Z2200⟩,⟨(R u121 Z3056 121),Z6764,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4556,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1374,Z5301,Z1374,Z1374⟩,⟨(R Z2345 u125 125),(R Z5677 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,Z6928,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4968 u93 93) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R Z5381 u90 90),Z1640,Z1640⟩,⟨Z2570,Z5958,Z2570,Z2570⟩,⟨Z3642,Z7219,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z5101 u84 84),Z958,Z958⟩,⟨(R u7 Z1993 7),Z5502,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6566 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4311 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1177,(R Z5210 u100 100),Z1177,Z1177⟩,⟨Z2235,(R Z5589 u100 100),Z2235,Z2235⟩,⟨(R u126 Z3207 126),Z6802,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4909 u84 84) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2412,(R Z5715 u102 102),Z2412,Z2412⟩,⟨Z3447,Z6984,Z3447,Z3447⟩⟩,⟨⟨Z761,Z4985,Z761,Z761⟩,⟨(R u65 Z1698 65),(R Z5400 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z6042,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3677,Z7303,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R Z7434 u28 28),(R u1 Z12 1)⟩,⟨(R u76 Z803 76),Z5020,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1746,(R Z5425 u93 93),Z1746,Z1746⟩,⟨(R u116 Z2703 116),(R Z6194 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4136 u84 84) u93 93),Z7631,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5129 u84 84) u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2125 121),(R (R Z5530 u93 93) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2952 121),Z6718,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R Z4391 u93 93),Z440,Z440⟩,⟨Z1223,Z5237,Z1223,Z1223⟩,⟨(R Z2266 u12 12),Z5615,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3322,Z6848,Z3322,Z3322⟩⟩,⟨⟨(R Z651 u93 93),Z4932,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1557,(R Z5350 u90 90),Z1557,Z1557⟩,⟨(R Z2453 u103 103),Z5774,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3525,(R Z7085 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R Z7491 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R (R Z5061 u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R Z5449 u100 100),Z1790,Z1790⟩,⟨(R (R u117 Z2770 117) u125 125),Z6338,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4201,(R Z7733 u28 28),(R Z298 u102 102)⟩,⟨Z1118,(R Z5159 u84 84),Z1118,Z1118⟩,⟨Z2175,(R Z5549 u93 93),Z2175,Z2175⟩,⟨(R u57 Z3022 57),Z6745,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4434,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u30 Z1305 30),Z5270,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5652,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3359,Z6890,Z3359,Z3359⟩⟩,⟨⟨(R Z699 u94 94),(R Z4951 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1598,(R (R Z5367 u90 90) u102 102),Z1598,Z1598⟩,⟨(R u57 Z2516 57),Z5823,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3591,Z7154,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,Z7532,(R u65 Z62 65)⟩,⟨(R Z913 u84 84),(R (R Z5078 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,Z5479,Z1893,Z1893⟩,⟨(R Z2851 u53 53),Z6490,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4283 u90 90),Z7778,(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R (R Z5197 u90 90) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2213,(R Z5567 u93 93),Z2213,Z2213⟩,⟨(R u121 Z3060 121),Z6775,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4594,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1378,(R (R Z5315 u90 90) u100 100),Z1378,Z1378⟩,⟨(R u126 Z2380 126),(R Z5682 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3417,Z6942,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z733 71),(R Z4972 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5385 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5978,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3649,Z7244,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3899,Z7584,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5107 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2076 104),(R Z5512 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z6614,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4332,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1187,Z5216,Z1187,Z1187⟩,⟨Z2239,(R Z5593 u100 100),Z2239,Z2239⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6808 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4913 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5332 u90 90) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2426,(R Z5736 u102 102),Z2426,Z2426⟩,⟨Z3472,(R Z6994 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z779 u12 12),Z4990,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5405 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2642 116),(R Z6062 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3712,(R Z7343 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z7444 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5034,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5431 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6222,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨Z247,(R Z4154 u84 84),(R Z7648 u28 28),Z247⟩,⟨Z1076,(R (R Z5138 u84 84) u102 102),Z1076,Z1076⟩,⟨Z2136,(R (R Z5534 u93 93) u102 102),Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6724,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4395 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1231 u84 84),Z5242,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2272 76),Z5624,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3326,Z6859,Z3326,Z3326⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4938 u90 90) u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1563,(R (R Z5354 u90 90) u100 100),Z1563,Z1563⟩,⟨(R (R Z2477 u46 46) u64 64),Z5789,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3547,Z7100,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R Z7502 u28 28),(R u65 Z33 65)⟩,⟨Z866,(R Z5065 u84 84),Z866,Z866⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5462 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6370,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4258 u90 90) u93 93),(R Z7741 u28 28),(R u7 Z308 7)⟩,⟨(R Z1126 u94 94),(R Z5170 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2185,(R Z5553 u93 93),Z2185,Z2185⟩,⟨(R u57 Z3032 57),Z6750,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z519,(R (R Z4472 u100 100) u102 102),Z519,Z519⟩,⟨(R Z1363 u28 28),Z5276,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2326,(R Z5664 u100 100),Z2326,Z2326⟩,⟨Z3376,Z6894,Z3376,Z3376⟩⟩,⟨⟨(R Z704 u94 94),Z4956,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1603 u93 93),(R (R Z5372 u90 90) u102 102),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2541 121),Z5837,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z7202,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7545,(R u65 Z66 65)⟩,⟨Z917,(R (R Z5082 u84 84) u90 90),Z917,Z917⟩,⟨(R (R Z1919 u102 102) u103 103),Z5485,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2856,Z6518,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z336 7),(R Z4289 u90 90),Z7812,(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z5201 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2223,(R Z5574 u93 93),Z2223,Z2223⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6783 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4614,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1385,(R Z5319 u90 90),Z1385,Z1385⟩,⟨(R u126 Z2393 126),(R Z5691 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,Z6959,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),(R Z4977 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z5390 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2599 116),Z6002,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3658,(R Z7253 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z157,(R Z4060 u90 90),(R Z7591 u28 28),Z157⟩,⟨Z973,(R (R Z5113 u84 84) u93 93),Z973,Z973⟩,⟨(R u104 (R (R Z2080 u102 102) u103 103) 104),(R Z5516 u93 93),(R u104 (R (R Z2080 u102 102) u103 103) 104),(R u104 (R (R Z2080 u102 102) u103 103) 104)⟩,⟨(R u116 Z2917 116),Z6642,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4372 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,(R (R Z5224 u93 93) u102 102),Z1197,Z1197⟩,⟨Z2243,(R Z5599 u102 102),Z2243,Z2243⟩,⟨Z3255,Z6814,Z3255,Z3255⟩⟩,⟨⟨(R u76 Z598 76),(R Z4920 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5337 u90 90) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2431,Z5754,Z2431,Z2431⟩,⟨Z3501,Z7018,Z3501,Z3501⟩⟩,⟨⟨Z787,(R Z4997 u100 100),Z787,Z787⟩,⟨Z1714,(R Z5410 u90 90),Z1714,Z1714⟩,⟨(R u116 Z2646 116),Z6110,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3719,Z7398,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,Z7453,(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z5041,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,Z5436,Z1765,Z1765⟩,⟨(R u117 Z2749 117),Z6278,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z270,(R Z4184 u84 84),(R Z7693 u28 28),Z270⟩,⟨Z1088,(R Z5149 u84 84),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5540 u93 93) u102 102),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6732,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4402 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,(R Z5248 u100 100),Z1235,Z1235⟩,⟨Z2280,Z5633,Z2280,Z2280⟩,⟨Z3337,Z6866,Z3337,Z3337⟩⟩,⟨⟨(R u30 Z666 30),(R Z4942 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1578,(R (R Z5358 u90 90) u100 100),Z1578,Z1578⟩,⟨Z2487,Z5794,Z2487,Z2487⟩,⟨Z3568,(R Z7128 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7515,(R u1 Z37 1)⟩,⟨Z877,(R Z5070 u84 84),Z877,Z877⟩,⟨Z1822,Z5467,Z1822,Z1822⟩,⟨Z2825,(R Z6410 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z4263 u90 90),(R Z7750 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5178 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,(R Z5558 u93 93),Z2189,Z2189⟩,⟨(R u121 Z3046 121),Z6756,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4514 u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1369,Z5293,Z1369,Z1369⟩,⟨Z2336,(R Z5671 u100 100),Z2336,Z2336⟩,⟨Z3384,Z6900,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),Z4961,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5376 u90 90),Z1614,Z1614⟩,⟨(R u121 Z2548 121),Z5844,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,Z7208,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7551,(R u65 Z70 65)⟩,⟨Z940,(R (R Z5087 u84 84) u90 90),Z940,Z940⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5493,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u117 Z2866 117),(R Z6538 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4303 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5206 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2230,(R Z5580 u93 93),Z2230,Z2230⟩,⟨(R u116 Z3117 116),Z6793,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z586 76),Z4668,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1390,(R Z5324 u90 90),Z1390,Z1390⟩,⟨Z2404,(R Z5701 u100 100),Z2404,Z2404⟩,⟨Z3441,Z6967,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z749 71),Z4981,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),(R Z5395 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6026,Z2613,Z2613⟩,⟨Z3668,Z7275,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z164,Z4086,Z7597,Z164⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5119 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),(R (R (R Z5521 u93 93) u100 100) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z6670,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4376 u93 93) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1203,(R Z5228 u93 93),Z1203,Z1203⟩,⟨Z2248,(R Z5605 u102 102),Z2248,Z2248⟩,⟨(R (R Z3259 u125 125) u128 128),Z6832,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z621,Z4924,Z621,Z621⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5341 u90 90) u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2439,Z5761,Z2439,Z2439⟩,⟨Z3509,Z7055,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z795 76),(R Z5007 u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1726,(R Z5417 u90 90),Z1726,Z1726⟩,⟨Z2651,(R Z6130 u28 28),Z2651,Z2651⟩,⟨Z3732,Z7404,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,Z7416,(R u1 Z6 1)⟩,⟨Z800,Z5016,Z800,Z800⟩,⟨Z1735,(R Z5422 u93 93),Z1735,Z1735⟩,⟨(R u116 Z2693 116),Z6178,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4128 u84 84) u90 90),Z7609,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R Z5126 u84 84),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R (R Z5526 u93 93) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6715,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4385 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1212,(R Z5234 u93 93),Z1212,Z1212⟩,⟨Z2259,Z5611,Z2259,Z2259⟩,⟨Z3318,(R Z6844 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z647,Z4929,Z647,Z647⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5346 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2449 u103 103),Z5768,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3519,(R Z7072 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,Z7467,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5058 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,(R (R Z5443 u100 100) u102 102),Z1787,Z1787⟩,⟨(R (R u117 Z2766 117) u125 125),Z6318,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4198 u93 93),Z7709,(R Z295 u102 102)⟩,⟨Z1109,(R Z5156 u84 84),Z1109,Z1109⟩,⟨Z2167,(R Z5545 u93 93),Z2167,Z2167⟩,⟨(R u57 Z3019 57),Z6740,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z493,(R Z4416 u93 93),Z493,Z493⟩,⟨(R u121 Z1277 121),(R Z5259 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z5644,Z2295,Z2295⟩,⟨Z3353,Z6887,Z3353,Z3353⟩⟩,⟨⟨Z691,(R Z4947 u90 90),Z691,Z691⟩,⟨Z1588,(R (R Z5364 u90 90) u102 102),Z1588,Z1588⟩,⟨(R Z2503 u128 128),Z5806,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3575,Z7145,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3840,(R Z7527 u28 28),(R u1 Z42 1)⟩,⟨Z909,(R (R Z5075 u84 84) u90 90),Z909,Z909⟩,⟨(R (R Z1843 u40 40) u52 52),Z5474,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R Z2848 u53 53),Z6446,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4275 u90 90),Z7769,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z5194 u90 90) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2202,(R Z5564 u93 93),Z2202,Z2202⟩,⟨(R u121 Z3057 121),Z6765,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4564,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1375,Z5302,Z1375,Z1375⟩,⟨(R Z2346 u125 125),(R Z5678 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3412,(R Z6936 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R Z4969 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1649,(R Z5382 u90 90),Z1649,Z1649⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5962,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3644,Z7220,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,(R (R Z5102 u84 84) u93 93),Z961,Z961⟩,⟨(R u7 Z1995 7),(R (R Z5509 u93 93) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6586,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4315 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5211 u102 102),Z1182,Z1182⟩,⟨Z2236,(R Z5590 u100 100),Z2236,Z2236⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6803,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4910 u84 84) u102 102),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1427,(R (R (R Z5329 u90 90) u93 93) u102 102),Z1427,Z1427⟩,⟨Z2413,(R Z5725 u102 102),Z2413,Z2413⟩,⟨Z3469,Z6988,Z3469,Z3469⟩⟩,⟨⟨Z762,Z4986,Z762,Z762⟩,⟨(R u65 Z1700 65),(R Z5401 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),Z6046,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3707,Z7307,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,Z7436,(R u1 Z13 1)⟩,⟨Z804,Z5022,Z804,Z804⟩,⟨Z1758,(R Z5426 u93 93),Z1758,Z1758⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6202,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4142 u84 84) u100 100),(R Z7633 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5132 u84 84) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2126 121),(R (R Z5531 u93 93) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z6720,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,(R Z4392 u93 93),Z459,Z459⟩,⟨Z1224,Z5239,Z1224,Z1224⟩,⟨(R Z2267 u12 12),Z5616,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3323,Z6849,Z3323,Z3323⟩⟩,⟨⟨Z652,Z4935,Z652,Z652⟩,⟨Z1558,(R Z5351 u90 90),Z1558,Z1558⟩,⟨Z2454,Z5777,Z2454,Z2454⟩,⟨Z3530,Z7087,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7493,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R (R Z5062 u84 84) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z5452 u100 100),Z1791,Z1791⟩,⟨(R (R u117 Z2771 117) u125 125),Z6346,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4232,(R Z7734 u28 28),(R u7 Z302 7)⟩,⟨Z1121,(R Z5163 u84 84),Z1121,Z1121⟩,⟨Z2177,(R Z5550 u93 93),Z2177,Z2177⟩,⟨(R u57 Z3029 57),Z6747,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4444,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5271,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5658 u100 100) u102 102),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,(R Z6891 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z701 u94 94),(R Z4952 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1600 u93 93),(R (R Z5368 u90 90) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2522 57),Z5827,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3606,Z7155,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,Z7535,(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5079 u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),Z5480,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2852 117),(R Z6494 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4284 u90 90),Z7791,(R (R u71 Z333 71) u103 103)⟩,⟨(R u7 Z1149 7),(R Z5198 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2217,(R Z5569 u93 93),Z2217,Z2217⟩,⟨Z3071,Z6779,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z578 76),Z4596,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1379,(R (R Z5316 u90 90) u102 102),Z1379,Z1379⟩,⟨(R u126 Z2384 126),(R Z5685 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3418,(R Z6949 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z736 71),(R Z4973 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5387 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2589 116),Z5986,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3651,(R Z7248 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3931 u102 102),(R Z7588 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5108 u84 84) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R (R (R Z2077 u100 100) u102 102) u103 103) 104),(R Z5513 u93 93),(R u104 (R (R (R Z2077 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2077 u100 100) u102 102) u103 103) 104)⟩,⟨(R u116 Z2911 116),Z6618,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4334,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1189,Z5221,Z1189,Z1189⟩,⟨Z2240,(R Z5596 u100 100),Z2240,Z2240⟩,⟨(R (R Z3233 u61 61) u64 64),Z6809,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4914 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u30 Z1455 30),(R (R Z5333 u90 90) u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2427,(R Z5738 u102 102),Z2427,Z2427⟩,⟨Z3489,(R Z7000 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4991 u100 100) u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,(R Z5406 u90 90),Z1706,Z1706⟩,⟨(R u116 Z2643 116),Z6070,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3713,(R Z7353 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R Z7445 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z5036,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),(R Z5432 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6234,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨Z267,(R Z4162 u84 84),(R Z7688 u28 28),Z267⟩,⟨Z1077,(R (R Z5142 u84 84) u102 102),Z1077,Z1077⟩,⟨Z2140,(R (R Z5535 u93 93) u102 102),Z2140,Z2140⟩,⟨(R u121 Z2961 121),Z6727,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4396 u93 93),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1232,Z5244,Z1232,Z1232⟩,⟨Z2274,Z5629,Z2274,Z2274⟩,⟨Z3328,Z6860,Z3328,Z3328⟩⟩,⟨⟨Z657,(R Z4939 u90 90),Z657,Z657⟩,⟨Z1566,(R (R Z5355 u90 90) u100 100),Z1566,Z1566⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5790,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3548,Z7106,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z7508,(R u65 Z34 65)⟩,⟨Z868,(R Z5066 u84 84),Z868,Z868⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5463 u102 102),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u126 Z2809 126),Z6374,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4259 u90 90) u93 93),(R Z7744 u28 28),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),(R Z5172 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2186,(R Z5554 u93 93),Z2186,Z2186⟩,⟨(R u57 Z3033 57),Z6751,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4473 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1364 u28 28),Z5279,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2330,(R Z5665 u100 100),Z2330,Z2330⟩,⟨Z3378,Z6895,Z3378,Z3378⟩⟩,⟨⟨Z705,Z4957,Z705,Z705⟩,⟨Z1604,(R Z5373 u90 90),Z1604,Z1604⟩,⟨(R u121 Z2542 121),Z5838,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7204,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z7546,(R u65 Z67 65)⟩,⟨Z922,(R (R Z5083 u84 84) u90 90),Z922,Z922⟩,⟨Z1931,Z5486,Z1931,Z1931⟩,⟨Z2860,Z6522,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z337 7),(R Z4291 u90 90),Z7819,(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5202 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2224,(R Z5575 u93 93),Z2224,Z2224⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6785,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4616,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1386,(R Z5320 u90 90),Z1386,Z1386⟩,⟨(R Z2396 u102 102),(R Z5692 u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3427,(R Z6961 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R Z4978 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R Z5391 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2602 116),Z6006,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3661,Z7261,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z160,(R Z4067 u93 93),(R Z7593 u28 28),Z160⟩,⟨Z976,(R (R Z5114 u84 84) u93 93),Z976,Z976⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5518 u93 93),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u104 Z2920 104),Z6650,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4373 u93 93) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1199,(R Z5225 u93 93),Z1199,Z1199⟩,⟨Z2244,(R Z5601 u102 102),Z2244,Z2244⟩,⟨Z3256,Z6817,Z3256,Z3256⟩⟩,⟨⟨Z599,(R Z4921 u90 90),Z599,Z599⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5338 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2433,Z5755,Z2433,Z2433⟩,⟨Z3503,Z7031,Z3503,Z3503⟩⟩,⟨⟨Z788,(R Z5000 u100 100),Z788,Z788⟩,⟨Z1723,(R Z5411 u90 90),Z1723,Z1723⟩,⟨(R u116 Z2647 116),Z6114,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3725,Z7400,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,Z7454,(R u65 Z21 65)⟩,⟨(R u1 Z830 1),Z5046,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1767,Z5437,Z1767,Z1767⟩,⟨(R u117 Z2757 117),Z6294,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z285,(R Z4186 u84 84),(R Z7696 u28 28),Z285⟩,⟨(R Z1099 u54 54),(R Z5150 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5541 u93 93) u102 102),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6733,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4403 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1239 57),(R Z5251 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2281 76),Z5636,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3339,Z6878,Z3339,Z3339⟩⟩,⟨⟨(R u30 Z669 30),(R Z4943 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1579,(R (R Z5360 u90 90) u100 100),Z1579,Z1579⟩,⟨(R u104 Z2489 104),Z5796,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3569,(R Z7129 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,Z7518,(R u1 Z38 1)⟩,⟨Z879,(R Z5071 u84 84),Z879,Z879⟩,⟨Z1827,Z5468,Z1827,Z1827⟩,⟨Z2830,Z6418,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4266 u90 90) u100 100),(R Z7751 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5181 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R Z5559 u93 93),Z2194,Z2194⟩,⟨(R u121 Z3047 121),Z6757,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4530 u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1370,Z5295,Z1370,Z1370⟩,⟨Z2339,(R Z5672 u100 100),Z2339,Z2339⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),Z4965,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u30 Z1620 30),(R Z5377 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5846,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3637,Z7211,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,Z7553,(R u65 Z71 65)⟩,⟨Z941,(R (R Z5088 u84 84) u93 93),Z941,Z941⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5494,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R Z2876 u103 103),(R Z6542 u28 28),(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4307 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5207 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2232,(R Z5584 u93 93),Z2232,Z2232⟩,⟨(R Z3120 u128 128),(R Z6796 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4904 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1391,(R Z5325 u90 90),Z1391,Z1391⟩,⟨Z2407,(R Z5707 u100 100),Z2407,Z2407⟩,⟨Z3443,(R Z6972 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),Z4982,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z5396 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,Z6030,Z2625,Z2625⟩,⟨Z3670,(R Z7297 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4114,Z7601,(R Z165 u12 12)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5120 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R (R Z5522 u93 93) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2941 57),Z6690,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4379 u93 93) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,(R Z5229 u93 93),Z1205,Z1205⟩,⟨Z2250,(R Z5606 u102 102),Z2250,Z2250⟩,⟨(R (R Z3260 u125 125) u128 128),Z6835,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z625,(R Z4925 u100 100),Z625,Z625⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5342 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2440,Z5762,Z2440,Z2440⟩,⟨Z3510,Z7057,Z3510,Z3510⟩⟩,⟨⟨(R u76 Z796 76),(R Z5010 u102 102),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1727,(R Z5418 u93 93),Z1727,Z1727⟩,⟨Z2655,Z6138,Z2655,Z2655⟩,⟨Z3733,Z7407,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,Z7419,(R u1 Z7 1)⟩,⟨(R u76 Z801 76),Z5018,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1736,(R Z5423 u93 93),Z1736,Z1736⟩,⟨(R u116 Z2694 116),Z6182,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4131 u84 84),Z7611,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z5127 u84 84) u100 100) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2121 121),(R (R Z5527 u93 93) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2949 121),Z6716,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4387 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1217,(R Z5235 u100 100),Z1217,Z1217⟩,⟨(R Z2264 u12 12),Z5612,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3319,(R Z6845 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z649 u93 93),Z4930,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1553,(R Z5347 u90 90),Z1553,Z1553⟩,⟨(R Z2451 u103 103),Z5772,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3521,Z7074,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,Z7470,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R Z5059 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5444 u100 100),Z1788,Z1788⟩,⟨(R (R u117 Z2767 117) u125 125),Z6322,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4199 u93 93),Z7714,(R Z296 u102 102)⟩,⟨Z1114,(R Z5157 u84 84),Z1114,Z1114⟩,⟨Z2171,(R Z5546 u93 93),Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z6741,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z509,(R Z4419 u93 93),Z509,Z509⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5262 u102 102),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2310,Z5646,Z2310,Z2310⟩,⟨Z3355,Z6888,Z3355,Z3355⟩⟩,⟨⟨Z693,(R Z4949 u90 90),Z693,Z693⟩,⟨Z1589,(R (R Z5365 u90 90) u102 102),Z1589,Z1589⟩,⟨Z2507,Z5809,Z2507,Z2507⟩,⟨Z3577,Z7148,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z7528 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5475,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z2849 u53 53),Z6450,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4276 u90 90),Z7772,(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z5195 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R Z5565 u93 93),Z2207,Z2207⟩,⟨(R u121 Z3058 121),(R Z6769 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4566,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1376,(R (R Z5313 u90 90) u93 93),Z1376,Z1376⟩,⟨(R Z2347 u125 125),(R Z5679 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3413,Z6938,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R Z4970 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1653 u94 94),(R Z5383 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5966,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R Z7238 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,Z7580,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),(R (R (R Z5103 u84 84) u93 93) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z5510 u93 93) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2907 104),Z6602,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4316 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1183,Z5213,Z1183,Z1183⟩,⟨Z2237,(R Z5591 u100 100),Z2237,Z2237⟩,⟨Z3211,Z6805,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z592 76),(R Z4911 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1430 76),(R (R Z5330 u90 90) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2418,(R Z5730 u102 102),Z2418,Z2418⟩,⟨Z3470,(R Z6992 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z773,Z4988,Z773,Z773⟩,⟨(R u65 Z1701 65),(R Z5402 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2638 u52 52),Z6050,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3708,Z7309,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,Z7437,(R u1 Z14 1)⟩,⟨Z808,Z5023,Z808,Z808⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5428 u93 93),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6206,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4144 u84 84) u100 100),Z7639,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5133 u84 84) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2128 121),(R (R Z5532 u93 93) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),(R Z6721 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z460,(R Z4393 u93 93),Z460,Z460⟩,⟨Z1228,Z5240,Z1228,Z1228⟩,⟨Z2269,Z5617,Z2269,Z2269⟩,⟨Z3324,Z6852,Z3324,Z3324⟩⟩,⟨⟨Z653,Z4936,Z653,Z653⟩,⟨Z1560,(R (R (R Z5352 u90 90) u100 100) u102 102),Z1560,Z1560⟩,⟨Z2461,Z5782,Z2461,Z2461⟩,⟨Z3545,(R Z7097 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,Z7494,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z5063 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,(R Z5453 u100 100),Z1805,Z1805⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6358,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4255 u90 90),(R Z7737 u28 28),(R u7 Z304 7)⟩,⟨(R Z1123 u94 94),(R Z5165 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2180,(R Z5551 u93 93),Z2180,Z2180⟩,⟨(R u57 Z3030 57),Z6748,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4464,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1341,Z5272,Z1341,Z1341⟩,⟨Z2323,(R (R Z5661 u100 100) u102 102),Z2323,Z2323⟩,⟨Z3373,Z6892,Z3373,Z3373⟩⟩,⟨⟨(R Z702 u94 94),Z4953,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1601 u93 93),(R (R Z5370 u90 90) u102 102),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u121 Z2535 121),Z5829,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z7167,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7539,(R u65 Z64 65)⟩,⟨(R Z915 u90 90),(R (R Z5080 u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1897 u53 53),Z5481,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2853 117),Z6502,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z334,(R Z4286 u90 90),Z7799,Z334⟩,⟨(R u71 Z1158 71),(R Z5199 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2220,(R Z5570 u93 93),Z2220,Z2220⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6780,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4602,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1381,(R Z5317 u90 90),Z1381,Z1381⟩,⟨(R u126 Z2386 126),(R Z5686 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z6951,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z739 71),(R Z4974 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5388 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2590 116),(R Z5990 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3653,(R Z7249 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4058 u90 90),(R Z7589 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,(R (R Z5109 u84 84) u93 93),Z969,Z969⟩,⟨(R u104 (R (R (R Z2078 u100 100) u102 102) u103 103) 104),(R Z5514 u93 93),(R u104 (R (R (R Z2078 u100 100) u102 102) u103 103) 104),(R u104 (R (R (R Z2078 u100 100) u102 102) u103 103) 104)⟩,⟨(R u104 Z2914 104),Z6626,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z387,Z4344,Z387,Z387⟩,⟨Z1193,(R Z5222 u93 93),Z1193,Z1193⟩,⟨Z2241,(R Z5597 u100 100),Z2241,Z2241⟩,⟨(R (R Z3234 u61 61) u64 64),Z6810,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4915 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1461,(R (R Z5334 u90 90) u93 93),Z1461,Z1461⟩,⟨Z2428,(R Z5741 u102 102),Z2428,Z2428⟩,⟨Z3498,Z7009,Z3498,Z3498⟩⟩,⟨⟨(R Z783 u12 12),(R Z4992 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,(R Z5407 u90 90),Z1712,Z1712⟩,⟨(R u116 Z2644 116),Z6074,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3716,(R Z7358 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R Z7446 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z5037,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u102 102),Z5433,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6238,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨Z268,(R Z4170 u84 84),(R Z7689 u28 28),Z268⟩,⟨Z1079,(R (R Z5146 u84 84) u102 102),Z1079,Z1079⟩,⟨Z2145,(R (R Z5536 u93 93) u102 102),Z2145,Z2145⟩,⟨(R u121 Z2962 121),Z6730,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4397 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1233 u84 84),Z5246,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2275 76),Z5630,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3333,Z6862,Z3333,Z3333⟩⟩,⟨⟨Z663,(R (R Z4940 u90 90) u100 100),Z663,Z663⟩,⟨Z1569,(R (R Z5356 u90 90) u100 100),Z1569,Z1569⟩,⟨(R u104 Z2482 104),Z5791,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3550,Z7120,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3828,(R Z7512 u28 28),Z35⟩,⟨Z873,(R Z5067 u84 84),Z873,Z873⟩,⟨(R Z1817 u103 103),Z5464,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u126 Z2813 126),Z6386,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4260 u90 90) u93 93),(R Z7745 u28 28),(R u7 Z316 7)⟩,⟨(R Z1128 u94 94),(R Z5173 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2187,(R Z5556 u93 93),Z2187,Z2187⟩,⟨(R u57 Z3034 57),Z6753,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4490 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1365 u28 28),Z5284,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,(R Z5667 u100 100),Z2332,Z2332⟩,⟨Z3380,Z6897,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),Z4959,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u93 93),(R Z5374 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5841,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3620,(R Z7205 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7548,(R u65 Z68 65)⟩,⟨Z926,(R (R Z5085 u84 84) u90 90),Z926,Z926⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5488,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u117 Z2862 117),Z6530,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4292 u90 90),Z7827,(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5203 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2226,(R Z5576 u93 93),Z2226,Z2226⟩,⟨(R u116 Z3105 116),Z6786,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z583 76),Z4654,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1388,(R Z5321 u90 90),Z1388,Z1388⟩,⟨Z2401,(R Z5696 u100 100),Z2401,Z2401⟩,⟨Z3428,Z6963,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R Z4979 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5392 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,Z6014,Z2605,Z2605⟩,⟨Z3663,Z7268,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4068 u93 93),(R Z7594 u28 28),(R Z162 u12 12)⟩,⟨Z982,(R (R Z5115 u84 84) u100 100),Z982,Z982⟩,⟨Z2083,(R Z5519 u93 93),Z2083,Z2083⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6658,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4374 u93 93) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1200,(R Z5226 u93 93),Z1200,Z1200⟩,⟨Z2245,(R Z5602 u102 102),Z2245,Z2245⟩,⟨Z3257,(R Z6829 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z609,Z4922,Z609,Z609⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5339 u90 90) u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2434,Z5759,Z2434,Z2434⟩,⟨Z3505,Z7045,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z790 76),(R Z5001 u100 100),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1724,(R Z5415 u90 90),Z1724,Z1724⟩,⟨(R u116 Z2648 116),Z6118,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3727,(R Z7401 u28 28),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,Z7457,(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5050,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5438,Z1770,Z1770⟩,⟨(R u117 Z2758 117),Z6298,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z287,(R Z4187 u84 84),Z7701,Z287⟩,⟨Z1103,(R Z5151 u84 84),Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5542 u93 93),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6735,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4404 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1242 57),(R Z5253 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2284 76),Z5637,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3341,Z6884,Z3341,Z3341⟩⟩,⟨⟨Z679,(R Z4944 u90 90),Z679,Z679⟩,⟨Z1584,(R (R Z5361 u90 90) u100 100),Z1584,Z1584⟩,⟨(R u104 Z2491 104),Z5800,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3570,(R Z7130 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R Z7522 u28 28),(R u1 Z39 1)⟩,⟨Z882,(R Z5072 u84 84),Z882,Z882⟩,⟨Z1833,Z5471,Z1833,Z1833⟩,⟨Z2833,Z6422,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4267 u90 90) u100 100),(R Z7753 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5182 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R Z5560 u93 93),Z2196,Z2196⟩,⟨(R u121 Z3048 121),Z6760,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z531,Z4554,Z531,Z531⟩,⟨Z1372,Z5296,Z1372,Z1372⟩,⟨(R Z2342 u125 125),(R Z5673 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,Z6924,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4966 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R Z5379 u90 90),Z1637,Z1637⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5852,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3639,Z7216,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7561,Z88⟩,⟨Z942,(R Z5089 u84 84),Z942,Z942⟩,⟨(R u7 Z1990 7),Z5498,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,(R Z6554 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),(R Z4308 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R Z5208 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,(R (R Z5587 u100 100) u102 102),Z2233,Z2233⟩,⟨(R u126 Z3204 126),Z6798,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4905 u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1392,(R Z5326 u90 90),Z1392,Z1392⟩,⟨Z2409,(R Z5710 u102 102),Z2409,Z2409⟩,⟨Z3445,Z6978,Z3445,Z3445⟩⟩,⟨⟨Z754,Z4983,Z754,Z754⟩,⟨(R u65 Z1694 65),(R Z5397 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6034,Z2632,Z2632⟩,⟨Z3672,Z7299,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4124 u84 84),Z7602,(R Z166 u12 12)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5121 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2112 121),(R (R Z5523 u93 93) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2945 57),Z6698,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4380 u93 93) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,(R Z5230 u93 93),Z1206,Z1206⟩,⟨Z2253,(R Z5607 u102 102),Z2253,Z2253⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6839 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z629,(R Z4926 u102 102),Z629,Z629⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5343 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2443,Z5763,Z2443,Z2443⟩,⟨Z3512,(R Z7058 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z797 76),Z5012,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1729,(R (R Z5419 u93 93) u100 100),Z1729,Z1729⟩,⟨Z2656,Z6142,Z2656,Z2656⟩,⟨Z3735,Z7412,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36668 ok36668)
