import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s27775 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412553050711841521688) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 125356540198966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 101165002522644) (lf 1761367) (lf 1761367)) (lf 3293449)) (node (node (lf 253969) (lf 117658213859356) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (node (lf 193520556818464) (lf 855785095679164458) (lf 193520556818464) (lf 193520556818464)) (lf 3244363)) (node (node (lf 84023517546408279781031942) (lf 1144030862041055272) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576115755) (lf 9371981933915436531796) (lf 34638576115755) (lf 34638576115755)) (lf 129207851638955) (lf 3424627)) (node (node (lf 12819095703) (lf 1026922976333217844) (lf 12819095703) (lf 12819095703)) (node (lf 99740291233317385788735498) (lf 101166210138120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 135255098540210) (lf 15033171979))) (node (node (node (lf 1335431) (lf 8043744270026546003992) (lf 1335431) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 8855491097756464660534) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761493) (lf 101165136740374) (lf 1761493) (lf 1761493)) (lf 3277079)) (node (node (lf 927837191354318982) (lf 9150548916650155622428) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1080961229026328720) (lf 139652607492186) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15772442819) (lf 999903583229689918) (lf 15772442819) (lf 15772442819)) (lf 3473749)) (node (node (lf 101715094462613) (lf 1117021358502264872) (lf 101715094462613) (lf 101715094462613)) (node (lf 11732412989545260630046) (lf 9372062999808240975958) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 69826438324271) (lf 3473791)) (node (node (lf 123705863905425) (lf 1008918473160097844) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388921869) (lf 6979895304) (lf 44535388921869) (lf 44535388921869)) (lf 17114783975) (lf 1144026463994478603))) (node (node (node (lf 1220741) (lf 8855473066865280729112) (lf 1220741) (lf 1220741)) (node (lf 26941055131661) (lf 8265096210403906191418) (lf 26941055131661) (lf 26941055131661)) (node (lf 1558297154224275530) (lf 101165808025632) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162411)) (node (node (lf 1204243) (lf 116553870114856) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 131957099724906) (lf 1499191) (lf 1499191)) (lf 108203214782563847118798918) (lf 3342687)) (node (node (lf 14698143891) (lf 102266124582956) (lf 14698143891) (lf 14698143891)) (node (lf 1597507) (lf 8855473108646722584676) (lf 1597507) (lf 1597507)) (lf 131407411994799) (lf 1105960)) (node (node (lf 15235080355) (lf 1008926169741606964) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 8781316788803793485836) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640414) (lf 1144042956669141003))) (node (node (node (lf 1155085) (lf 9371720694350722990108) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 117661435084876) (lf 3288719399) (lf 3288719399)) (node (lf 69825364451415) (lf 828759099599880230) (lf 69825364451415) (lf 69825364451415)) (lf 3359031)) (node (node (lf 83417800140907063963435012) (lf 14362001448) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802505322647) (lf 9150666036628746534988) (lf 135802505322647) (lf 135802505322647)) (lf 66527500754985) (lf 3359083)) (node (node (lf 88521223348365) (lf 8634058105779951190060) (lf 88521223348365) (lf 88521223348365)) (node (lf 1745029) (lf 101165002031112) (lf 1745029) (lf 1745029)) (lf 1657386792661942320) (lf 12214255627)) (node (node (lf 125355869642884) (lf 1144040757645852724) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698586323) (lf 909804095912099852) (lf 14698586323) (lf 14698586323)) (lf 2040049) (lf 1008889885857480728)))) (node (node (node (node (lf 155655) (lf 119856968712216) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 136351656640566) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232641372183) (lf 999880488116797460) (lf 52232641372183) (lf 52232641372183)) (lf 3244301)) (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (node (lf 26941189365801) (lf 125358687682646) (lf 26941189365801) (lf 26941189365801)) (node (lf 1843361) (lf 8191264189316566958122) (lf 1843361) (lf 1843361)) (lf 3440973)) (node (node (lf 118209782145171) (lf 1144031961552699432) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824107) (lf 8486484176279750525014) (lf 12550824107) (lf 12550824107)) (lf 129207784521898) (lf 3424633)) (node (node (lf 53328528793625) (lf 14227767348) (lf 53328528793625) (lf 53328528793625)) (node (lf 120410282221763) (lf 91266444738568) (lf 120410282221763) (lf 120410282221763)) (lf 8121147479) (lf 15435874315))) (node (node (node (lf 1597603) (lf 8634040080386325397528) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 116560715481146) (lf 129204227498147) (lf 129204227498147)) (node (lf 2040023) (lf 999881586957139990) (lf 2040023) (lf 2040023)) (lf 3178785)) (node (node (lf 3288473613) (lf 9371972895929856196636) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 131956428636256) (lf 1466419) (lf 1466419)) (node (lf 195720049893474) (lf 12348883014) (lf 195720049893474) (lf 195720049893474)) (lf 3424599)) (node (node (lf 12416393367) (lf 819749693805723692) (lf 12416393367) (lf 12416393367)) (node (lf 105015911309471) (lf 9150593986731289870426) (lf 105015911309471) (lf 105015911309471)) (lf 110620845065368920025317422) (lf 83571943833624)) (node (node (lf 1008894837821472912) (lf 981901273039798324) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758980237) (lf 5903624713299868942348) (lf 13758980237) (lf 13758980237)) (lf 16577781943) (lf 1008923970718318603))) (node (node (node (lf 188423) (lf 774704900767809564) (lf 188423) (lf 188423)) (node (lf 3288703013) (lf 8412679170193105797178) (lf 3288703013) (lf 3288703013)) (node (lf 1558297154224275530) (lf 828753601907441700) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309867)) (node (node (lf 12013707411) (lf 131948911951912) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 139654083887216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 135805726941351) (lf 3490145)) (node (node (lf 119857371906194) (lf 116559775957036) (lf 119857371906194) (lf 119857371906194)) (node (lf 1859779) (lf 9150666049822886068324) (lf 1859779) (lf 1859779)) (lf 9372026984762366017742) (lf 116557292929064)) (node (node (lf 1351717) (lf 1117012562409111604) (lf 1351717) (lf 1351717)) (node (lf 62128917192781) (lf 828753600296828940) (lf 62128917192781) (lf 62128917192781)) (lf 17114783983) (lf 8412417942723020161048))) (node (node (node (lf 81000834017446539126980612) (lf 963856087936040988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 126457528238156) (lf 4228243499) (lf 4228243499)) (node (lf 105785658228184424395685918) (lf 855785095410728998) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3178813)) (node (node (lf 117108525670533) (lf 15435874344) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 8486466160781729382484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66528037642281) (lf 3506539)) (node (node (lf 4228128799) (lf 8855464070661142249516) (lf 4228128799) (lf 4228128799)) (node (lf 15369609349) (lf 999881586956746760) (lf 15369609349) (lf 15369609349)) (lf 974947) (lf 13690830855)) (node (node (lf 88858040197222780681601030) (lf 1117024657037197364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430134467) (lf 828744804740546580) (lf 14430134467) (lf 14430134467)) (lf 3187075) (lf 774702702281457688)))) (node (node (node (node (lf 286739) (lf 128653061865496) (lf 286739) (lf 286739)) (node (lf 57727649128485) (lf 8855401025763917086774) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430134423) (lf 738672807629848598) (lf 14430134423) (lf 14430134423)) (lf 3211535)) (node (node (lf 1433745) (lf 139648446742556) (lf 1433745) (lf 1433745)) (node (lf 62125695639569) (lf 136353804124246) (lf 62125695639569) (lf 62125695639569)) (node (lf 7181492323) (lf 101166881570864) (lf 7181492323) (lf 7181492323)) (lf 3211601)) (node (node (lf 7896026202252887867526) (lf 1026943867054456872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 483357) (lf 8486511197877514797142) (lf 483357) (lf 483357)) (lf 62129856929871) (lf 3539321)) (node (node (lf 87046200935750735069642768) (lf 15301640244) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129207314800843) (lf 96764002959368) (lf 129207314800843) (lf 129207314800843)) (lf 8523800631) (lf 16107044875))) (node (node (node (lf 1409359877) (lf 8265123213309972791320) (lf 1409359877) (lf 1409359877)) (node (lf 129205167022243) (lf 125356808634426) (lf 129205167022243) (lf 129205167022243)) (node (lf 15101239449) (lf 828753601639006240) (lf 15101239449) (lf 15101239449)) (lf 3309861)) (node (node (lf 5435957257) (lf 9372062967922403770396) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 128658162139236) (lf 12282388643) (lf 12282388643)) (node (lf 15369789605) (lf 130854232637520) (lf 15369789605) (lf 15369789605)) (lf 3440987)) (node (node (lf 828750302635278484) (lf 981879282806980652) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 140200551833775) (lf 9372026973210245202010) (lf 140200551833775) (lf 140200551833775)) (lf 132507192090855) (lf 10200743947)) (node (node (lf 2885984291) (lf 1080980466318344244) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 6493920523659648335884) (lf 5436465223) (lf 5436465223)) (lf 206716307161192) (lf 1053962166686400523))) (node (node (node (lf 1368199) (lf 1080949679992406044) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 8486484160886587736122) (lf 95119232770189) (lf 95119232770189)) (node (lf 122060489244874) (lf 792723701350400036) (lf 122060489244874) (lf 122060489244874)) (lf 3244337)) (node (node (lf 14161207443) (lf 954863182198259752) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 9150548943038434689100) (lf 135802505339063) (lf 135802505339063)) (lf 135255434215590) (lf 3424613)) (node (node (lf 1286173) (lf 125355869110316) (lf 1286173) (lf 1286173)) (node (lf 1745091) (lf 9372063010803357253738) (lf 1745091) (lf 1745091)) (lf 9372026984762097385646) (lf 11543085067)) (node (node (lf 55528894341157) (lf 1117015860944044084) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396716465226540220432) (lf 7453250294686092181516) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 17114587327) (lf 774702701744554008))) (node (node (node (lf 112710479126669) (lf 1144000075715215388) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 139651667968076) (lf 7449600047) (lf 7449600047)) (node (lf 8265145767599913156766) (lf 999900283486847014) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3547567)) (node (node (lf 954848893111279748) (lf 17046683688) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12416630936) (lf 8486511196778003169364) (lf 12416630936) (lf 12416630936)) (lf 58830516477995) (lf 3309935)) (node (node (lf 6375858207) (lf 963870381587218484) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 101165807435784) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 679987) (lf 14228185172)) (node (node (lf 88859811120685952352403462) (lf 7822257256844736544822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043744303020015894674) (lf 828752501322055700) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3482023) (lf 819738698689445912)))) (node (node (node (node (lf 1204357) (lf 7896125281440327368728) (lf 1204357) (lf 1204357)) (node (lf 10920940888539839889416) (lf 8486511180285328752694) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 122609976631447) (lf 828755799991205910) (lf 122609976631447) (lf 122609976631447)) (lf 3326223)) (node (node (lf 1695879) (lf 8855392004271011168284) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 126458467762266) (lf 132503030849709) (lf 132503030849709)) (node (lf 15369789603) (lf 96764003139632) (lf 15369789603) (lf 15369789603)) (lf 3342673)) (node (node (lf 13745439023113) (lf 1080989262411497512) (lf 13745439023113) (lf 13745439023113)) (node (lf 1423169371576303644) (lf 9371972927815693402198) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 69826572574799) (lf 3359103)) (node (node (lf 123705863954589) (lf 16643981364) (lf 123705863954589) (lf 123705863954589)) (node (lf 1053962173398221003) (lf 122058139484168) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 17114800375) (lf 17046683659))) (node (node (node (lf 10000375941) (lf 9371954879332323426328) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 136351925076026) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1843353) (lf 855785095008075808) (lf 1843353) (lf 1843353)) (lf 3260711)) (node (node (lf 10805715085) (lf 1080958476085461032) (lf 10805715085) (lf 10805715085)) (node (lf 837769598262853778) (lf 128658296356966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 61029942616103) (lf 122052770775110) (lf 61029942616103) (lf 61029942616103)) (lf 3211615)) (node (node (lf 12550643859) (lf 1053936877918650412) (lf 12550643859) (lf 12550643859)) (node (lf 1144019321196298398) (lf 9371972933313251541088) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 132507192058063) (lf 10470088732)) (node (node (lf 12013838499) (lf 1008923970718318644) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 7453151215494289850380) (lf 6375989323) (lf 6375989323)) (lf 2040055) (lf 1080987063388209163))) (node (node (node (lf 9740061028098951421958) (lf 7822194192156302082076) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 95119165653132) (lf 8855464078357723643962) (lf 95119165653132) (lf 95119165653132)) (node (lf 69825498701911) (lf 999900283352629284) (lf 69825498701911) (lf 69825498701911)) (lf 3424565)) (node (node (lf 29139004497941) (lf 1008908577555300392) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 9150611993433217990732) (lf 105015642841239) (lf 105015642841239)) (lf 66527500755045) (lf 3359079)) (node (node (lf 1946329101) (lf 136350985551916) (lf 1946329101) (lf 1946329101)) (node (lf 1745101) (lf 909804095508938760) (lf 1745101) (lf 1745101)) (lf 62129856716849) (lf 425995)) (node (node (lf 94569074278532) (lf 1117018059967332404) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 101164465651724) (lf 6107603027) (lf 6107603027)) (lf 1148553160883421374) (lf 10200875032))) (node (node (node (lf 112711552966797) (lf 9150404801462079504412) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (node (lf 9371950412022486253726) (lf 999890383050162214) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293511)) (node (node (lf 47832447000599) (lf 963886874261880872) (lf 47832447000599) (lf 47832447000599)) (node (lf 136351858475160) (lf 9150611997831264501844) (lf 136351858475160) (lf 136351858475160)) (lf 1630361895557480490) (lf 3457393)) (node (node (lf 14966595743) (lf 1080963973643681844) (lf 14966595743) (lf 14966595743)) (node (lf 58829979623499) (lf 792723697592205320) (lf 58829979623499) (lf 58829979623499)) (lf 2023603) (lf 14630469639)) (node (node (lf 819750800901554310) (lf 116560447045686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 186922681647124) (lf 747678908983590932) (lf 186922681647124) (lf 186922681647124)) (lf 3178761) (lf 1143997876691959832))))) (node (node (node (node (node (lf 155653) (lf 112160387203096) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 126456051843126) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232641470535) (lf 101165002719252) (lf 52232641470535) (lf 52232641470535)) (lf 3326217)) (node (node (lf 385041) (lf 119857237147676) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 139652204838996) (lf 16040452263) (lf 16040452263)) (node (lf 193520556703776) (lf 101166478835754) (lf 193520556703776) (lf 193520556703776)) (lf 3342667)) (node (node (lf 100615582834835) (lf 981902372551442472) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015911276715) (lf 9150666041026793046100) (lf 105015911276715) (lf 105015911276715)) (lf 130857656139978) (lf 3252619)) (node (node (lf 14966579351) (lf 1035930175722176564) (lf 14966579351) (lf 14966579351)) (node (lf 113813212455107) (lf 855775192826560520) (lf 113813212455107) (lf 113813212455107)) (lf 2023543) (lf 15301640199))) (node (node (node (lf 1597575) (lf 8265105198911463276568) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 9150666024534118629430) (lf 102816082665643) (lf 102816082665643)) (node (lf 16711868629) (lf 999900282413105174) (lf 16711868629) (lf 16711868629)) (lf 3293463)) (node (node (lf 1187857) (lf 8855419025868775440412) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 125359358771296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15772442787) (lf 104465953521726) (lf 15772442787) (lf 15772442787)) (lf 3490133)) (node (node (lf 10268893333) (lf 1144042956669141032) (lf 10268893333) (lf 10268893333)) (node (lf 11732696719070832476190) (lf 8412724223781565628506) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 69826438291535) (lf 3506559)) (node (node (lf 725166411895472272) (lf 1117004865827602484) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 182524299550794) (lf 1071978764487606280) (lf 182524299550794) (lf 182524299550794)) (lf 17114783959) (lf 1026937272333533268))) (node (node (node (lf 1351813) (lf 9371981900930087698456) (lf 1351813) (lf 1351813)) (node (lf 3020251173) (lf 8855392020763685584954) (lf 3020251173) (lf 3020251173)) (node (lf 190221820584018) (lf 999887084515278880) (lf 190221820584018) (lf 190221820584018)) (lf 3195179)) (node (node (lf 1543675923) (lf 119852807651368) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 136355146301546) (lf 34638307581975) (lf 34638307581975)) (lf 108203214782563847118798886) (lf 3375457)) (node (node (lf 14698373279) (lf 8412553061706957799468) (lf 14698373279) (lf 14698373279)) (node (lf 5033746499) (lf 9150621013826612281444) (lf 5033746499) (lf 5033746499)) (lf 140203773485263) (lf 327691)) (node (node (lf 12013887651) (lf 1026940568519524404) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 7453160222693544607756) (lf 16040714443) (lf 16040714443)) (lf 1720444884563640382) (lf 1144046255204073483))) (node (node (node (lf 42334217805837) (lf 819740897712701468) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228259887) (lf 119860458373196) (lf 4228259887) (lf 4228259887)) (node (lf 69825364418639) (lf 7010555472807673069606) (lf 69825364418639) (lf 69825364418639)) (lf 3408183)) (node (node (lf 83418980732527781374738436) (lf 14630469672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 9372062994310682837068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66528037642341) (lf 3391851)) (node (node (lf 87971467526284) (lf 8412724198492798189612) (lf 87971467526284) (lf 87971467526284)) (node (lf 1876101) (lf 999880487445102600) (lf 1876101) (lf 1876101)) (lf 1657386792259289136) (lf 12482723847)) (node (node (lf 1368103) (lf 1080992560946430004) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 8191264172823892541452) (lf 14295916739) (lf 14295916739)) (lf 2040033) (lf 1026904284635398168)))) (node (node (node (node (lf 155659) (lf 123155503644696) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 139650191573046) (lf 57727649128487) (lf 57727649128487)) (node (lf 12618104422856248672326) (lf 828750302432985110) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293453)) (node (node (lf 81605370723245044590002182) (lf 128653330300956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695688745) (lf 126458199326806) (lf 62125695688745) (lf 62125695688745)) (node (lf 1859683) (lf 999892582744703018) (lf 1859683) (lf 1859683)) (lf 3457357)) (node (node (lf 118209782210711) (lf 1008926169741606952) (lf 118209782210711) (lf 118209782210711)) (node (lf 104466155454634) (lf 8855419057754612645974) (lf 104466155454634) (lf 104466155454634)) (lf 1957999) (lf 3449251)) (node (node (lf 53328528777241) (lf 14362001460) (lf 53328528777241) (lf 53328528777241)) (node (lf 129206375243971) (lf 101166881308680) (lf 129206375243971) (lf 129206375243971)) (lf 8121147447) (lf 15704580202))) (node (node (node (lf 873787397950718084) (lf 8855401009271242670104) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129205167038635) (lf 117660227125306) (lf 129205167038635) (lf 129205167038635)) (node (lf 1761433) (lf 999881587628425238) (lf 1761433) (lf 1761433)) (lf 3244321)) (node (node (lf 5435957261) (lf 8855473069064303984668) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 136354475212896) (lf 3691421747) (lf 3691421747)) (node (lf 1603338648727339044) (lf 130854232637510) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490135)) (node (node (lf 10805780629) (lf 11543150636) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866551) (lf 8855464095949909688410) (lf 140200551866551) (lf 140200551866551)) (lf 110621361578709332567638062) (lf 819738704125280280)) (node (node (lf 1008894837687255184) (lf 1008922871206674484) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13758972044) (lf 6051198665889813790732) (lf 13758972044) (lf 13758972044)) (lf 16577650871) (lf 1053959967663112203))) (node (node (node (lf 319495) (lf 85765396955164) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8855401027962940342330) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245066955) (lf 747687705076613156) (lf 122610245066955) (lf 122610245066955)) (lf 3326251)) (node (node (lf 14161191059) (lf 136347495333928) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 139654620758136) (lf 101717107957927) (lf 101717107957927)) (lf 135255904018658) (lf 3514795)) (node (node (lf 119859250970780) (lf 117659287601196) (lf 119859250970780) (lf 119859250970780)) (node (lf 14161633475) (lf 9372026978707803340900) (lf 14161633475) (lf 14161633475)) (lf 9372026984762366017710) (lf 126452897726504)) (node (node (lf 29140078370853) (lf 1144034160575987764) (lf 29140078370853) (lf 29140078370853)) (node (lf 53331750395921) (lf 7453232280287582666764) (lf 53331750395921) (lf 53331750395921)) (lf 17114783935) (lf 8486204919017992585240))) (node (node (node (lf 81000834017453136398098442) (lf 1026906483658752028) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 128656551526476) (lf 7449468971) (lf 7449468971)) (node (lf 122610245099727) (lf 101166210400294) (lf 122610245099727) (lf 122610245099727)) (lf 3277119)) (node (node (lf 702645114753925252) (lf 15704342568) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651826838) (lf 9150548947436481200212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925227) (lf 3162479)) (node (node (lf 6375612447) (lf 9371999926323713490988) (lf 6375612447) (lf 6375612447)) (node (lf 15369674885) (lf 738678302235164680) (lf 15369674885) (lf 15369674885)) (lf 974931) (lf 13691314252)) (node (node (lf 88859811084653856798556166) (lf 1144046255204073524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134419) (lf 8191029990041315360788) (lf 14430134419) (lf 14430134419)) (lf 3318163) (lf 94568200896536)))) (node (node (node (node (lf 548883) (lf 131951596797976) (lf 548883) (lf 548883)) (node (lf 57727112224777) (lf 9150548930943806783542) (lf 57727112224777) (lf 57727112224777)) (node (lf 16577716439) (lf 828753600967917590) (lf 16577716439) (lf 16577716439)) (lf 3244303)) (node (node (lf 1695889) (lf 7896161312436369653788) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 139652339056726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15504023779) (lf 999900284157935664) (lf 15504023779) (lf 15504023779)) (lf 3244369)) (node (node (lf 7896026205551422750854) (lf 1117015860944044072) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 434221) (lf 8855446079352376918102) (lf 434221) (lf 434221)) (lf 69826572574823) (lf 3187075)) (node (node (lf 10625756950164884652048) (lf 15435874356) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129207314768067) (lf 104465953177608) (lf 129207314768067) (lf 129207314768067)) (lf 7986798679) (lf 16644104312))) (node (node (node (lf 2483101701) (lf 8634058094784834912280) (lf 2483101701) (lf 2483101701)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 2040021) (lf 8191102054232423186464) (lf 2040021) (lf 2040021)) (lf 3162407)) (node (node (lf 3288604689) (lf 11543085096) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 131956697071716) (lf 12282388627) (lf 12282388627)) (node (lf 15369781412) (lf 122058139566174) (lf 15369781412) (lf 15369781412)) (lf 3473755)) (node (node (lf 10671595667) (lf 1008900880973856812) (lf 10671595667) (lf 10671595667)) (node (lf 140200551833759) (lf 9372063002007264231514) (lf 140200551833759) (lf 140200551833759)) (lf 132507192090831) (lf 963853888912556039)) (node (node (lf 2886000675) (lf 1117009263874179124) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 828743704692031500) (lf 6376005711) (lf 6376005711)) (lf 206716307161192) (lf 1080983764853276683))) (node (node (node (lf 79790579942186610048679940) (lf 1116978477548240924) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390243469) (lf 8855419042361449857082) (lf 97318390243469) (lf 97318390243469)) (node (lf 1826911) (lf 855785095276511268) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 1466515) (lf 12482723880) (lf 1466515) (lf 1466515)) (node (lf 101717107859607) (lf 9150593979034708475980) (lf 101717107859607) (lf 101717107859607)) (lf 135255904018598) (lf 3457381)) (node (node (lf 18143888187405) (lf 126455380754476) (lf 18143888187405) (lf 18143888187405)) (node (lf 1876163) (lf 666609712007053320) (lf 1876163) (lf 1876163)) (lf 9372022478413690945710) (lf 100064618266676)) (node (node (lf 88255274378863047984037892) (lf 1144037459110920244) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12396716473473078771728) (lf 792710507210866700) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140204310388959) (lf 83566373699608))) (node (node (node (lf 112711552868493) (lf 100066027552796) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 117661971955796) (lf 11879702699) (lf 11879702699)) (node (lf 9371954918371161194654) (lf 101166210678822) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3162439)) (node (node (lf 1237015) (lf 1053954470104891432) (lf 1237015) (lf 1237015)) (node (lf 16644513974) (lf 8486529211176512684116) (lf 16644513974) (lf 16644513974)) (lf 1630363545429098570) (lf 3342703)) (node (node (lf 1319071) (lf 981884780365135924) (lf 1319071) (lf 1319071)) (node (lf 12027736550504854511622) (lf 999887084514967560) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1666396739890462770) (lf 14227767307)) (node (node (lf 100617059360931) (lf 8043618185729653817398) (lf 100617059360931) (lf 100617059360931)) (node (lf 1744981) (lf 6494001592850987663380) (lf 1744981) (lf 1744981)) (lf 3514795) (lf 10200973336)))) (node (node (node (node (lf 1335429) (lf 8412670144302153367576) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 9150593966940080570422) (lf 1400875) (lf 1400875)) (node (lf 135804653068439) (lf 828759098526138390) (lf 135804653068439) (lf 135804653068439)) (lf 3195157)) (node (node (lf 1433759) (lf 9150539909450900865052) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 128657491050586) (lf 132503030833297) (lf 132503030833297)) (node (lf 15772475619) (lf 104465953243198) (lf 15772475619) (lf 15772475619)) (lf 3375445)) (node (node (lf 18143619768329) (lf 1117018059967332392) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 9150621006130030886998) (lf 1564735) (lf 1564735)) (lf 69826572574767) (lf 3383707)) (node (node (lf 88521223381137) (lf 17046683700) (lf 88521223381137) (lf 88521223381137)) (node (lf 1053962173263995074) (lf 12348882952) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16712130791) (lf 981896874993221643))) (node (node (node (lf 11074117765) (lf 8486529178191163850776) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (node (lf 2039961) (lf 101165807747104) (lf 2039961) (lf 2039961)) (lf 3309863)) (node (node (lf 11879456909) (lf 1144008871808172072) (lf 11879456909) (lf 11879456909)) (node (lf 3557187621) (lf 131956831289446) (lf 3557187621) (lf 3557187621)) (node (lf 57731273252903) (lf 1071978764487606342) (lf 57731273252903) (lf 57731273252903)) (lf 3244383)) (node (node (lf 14698127507) (lf 1080958476085526572) (lf 14698127507) (lf 14698127507)) (node (lf 1144019321196232862) (lf 9150639026026098540640) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 132507192058031) (lf 10469212171)) (node (node (lf 15235063971) (lf 1080981565829988404) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 666609716033650700) (lf 6375989319) (lf 6375989319)) (lf 2039993) (lf 1144037459110920203))) (node (node (node (lf 106507) (lf 7895981168451274506268) (lf 106507) (lf 106507)) (node (lf 96768634421388) (lf 8855473085556978401338) (lf 96768634421388) (lf 96768634421388)) (node (lf 53332690001951) (lf 101166076461092) (lf 53332690001951) (lf 53332690001951)) (lf 3473717)) (node (node (lf 46731190542357) (lf 1053944574500093992) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 9371972922318135263308) (lf 100617327796375) (lf 100617327796375)) (lf 57731273498665) (lf 3408231)) (node (node (lf 10805813397) (lf 139649520484396) (lf 10805813397) (lf 10805813397)) (node (lf 1876173) (lf 76972793364488) (lf 1876173) (lf 1876173)) (lf 62129454063665) (lf 139646432870411)) (node (node (lf 125355869642914) (lf 1144039658134208564) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107619411) (lf 101164465848332) (lf 6107619411) (lf 6107619411)) (lf 2089209) (lf 954846689523728408))) (node (node (node (lf 774704907479523460) (lf 102265050841116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745452199) (lf 126458065109076) (lf 11745452199) (lf 11745452199)) (node (lf 1843297) (lf 91266445000742) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 47832447049751) (lf 981901273039798312) (lf 47832447049751) (lf 47832447049751)) (node (lf 16644513944) (lf 9371972926716181774420) (lf 16644513944) (lf 16644513944)) (lf 131407411962059) (lf 3482023)) (node (node (lf 1302679) (lf 1144014369366392884) (lf 1302679) (lf 1302679)) (node (lf 58829979639883) (lf 101166075904008) (lf 58829979639883) (lf 58829979639883)) (lf 1859795) (lf 14630838362)) (node (node (lf 1035923583015338118) (lf 117659958689846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 22817710100) (lf 828759098391920660) (lf 22817710100) (lf 22817710100)) (lf 3211529) (lf 100065759117336))))) (node (node (node (node (node (lf 286725) (lf 116558433779736) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 128655075131446) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834326425623) (lf 1071957876316946452) (lf 47834326425623) (lf 47834326425623)) (lf 3178765)) (node (node (lf 253963) (lf 123155772080156) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 119861129461846) (lf 16040583343) (lf 16040583343)) (node (lf 1843423) (lf 999900283755282474) (lf 1843423) (lf 1843423)) (lf 3375437)) (node (node (lf 118209782161559) (lf 1008923970718318632) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325107) (lf 9372062998708729348180) (lf 12819325107) (lf 12819325107)) (lf 130857656139946) (lf 3375481)) (node (node (lf 14966841503) (lf 1080966172666970164) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 91264163037192) (lf 120410416455883) (lf 120410416455883)) (lf 8523817079) (lf 15301640203))) (node (node (node (lf 1335443) (lf 8412679151501408124952) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 9372062982216054931510) (lf 129204361732267) (lf 129204361732267)) (node (lf 1843415) (lf 101165136936982) (lf 1843415) (lf 1843415)) (lf 3326231)) (node (node (lf 1140957193) (lf 8486529180390187106332) (lf 1140957193) (lf 1140957193)) (node (lf 131953275027600) (lf 126458870415456) (lf 131953275027600) (lf 131953275027600)) (node (lf 8634112179769926238370) (lf 1071961177267748926) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3539285)) (node (node (lf 101715631349911) (lf 1117024657037197352) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732696719070564040734) (lf 8486511200076538052698) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 69826438291503) (lf 1105931)) (node (node (lf 1008894837821505688) (lf 1144026463994478644) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1495239061920104460) (lf 130849266532360) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17114783927) (lf 1035944471588290644))) (node (node (node (lf 1105927) (lf 9371999915328597213208) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 9150539925943575281722) (lf 24741897609229) (lf 24741897609229)) (node (lf 190221820584010) (lf 999887085186564128) (lf 190221820584010) (lf 190221820584010)) (lf 3244331)) (node (node (lf 10134659219) (lf 123151745187880) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 139653681234026) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 108203214755541699262988326) (lf 3408225)) (node (node (lf 14698373267) (lf 8486340038001930223660) (lf 14698373267) (lf 14698373267)) (node (lf 1663171) (lf 8855491123045232099428) (lf 1663171) (lf 1663171)) (lf 140203773485231) (lf 112155286634503)) (node (node (lf 15235113123) (lf 1053962166686400564) (lf 15235113123) (lf 15235113123)) (node (lf 16040845519) (lf 7453205258689818394636) (lf 16040845519) (lf 16040845519)) (lf 1720444884563509310) (lf 6715317487938654404632))) (node (node (node (lf 80999653353768227677749252) (lf 10469408796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 123158993305676) (lf 7449485359) (lf 7449485359)) (node (lf 105784551419033653416149022) (lf 792724798580326438) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424567)) (node (node (lf 86321931657363) (lf 15033172008) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 8043744303011894837332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62129454227497) (lf 3441003)) (node (node (lf 1302559) (lf 8486511174787770613804) (lf 1302559) (lf 1302559)) (node (lf 15369674957) (lf 81370839941128) (lf 15369674957) (lf 15369674957)) (lf 16175194289) (lf 12483354682)) (node (node (lf 30239321546787) (lf 1117021358502264884) (lf 30239321546787) (lf 30239321546787)) (node (lf 14295916691) (lf 8781559983183671934988) (lf 14295916691) (lf 14295916691)) (lf 1974497) (lf 1035911484024356888)))) (node (node (node (node (lf 286731) (lf 125354526933016) (lf 286731) (lf 286731)) (node (lf 57727112241161) (lf 9150503894947532996662) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856248672278) (lf 8191075027137100775446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326221)) (node (node (lf 1187975) (lf 131951865233436) (lf 1187975) (lf 1187975)) (node (lf 62125695672361) (lf 128657222615126) (lf 62125695672361) (lf 62125695672361)) (node (lf 6913040483) (lf 855785096081817648) (lf 6913040483) (lf 6913040483)) (lf 3490125)) (node (node (lf 6715326495144419672198) (lf 1117012562409111592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 483381) (lf 9150566962934502342742) (lf 483381) (lf 483381)) (lf 62129856929895) (lf 3473785)) (node (node (lf 53328528744465) (lf 14630469684) (lf 53328528744465) (lf 53328528744465)) (node (lf 129207314784459) (lf 855780690384781320) (lf 129207314784459) (lf 129207314784459)) (lf 8523800679) (lf 15704342539))) (node (node (node (lf 1089541) (lf 9150548914451132366872) (lf 1089541) (lf 1089541)) (node (lf 129204361715875) (lf 119859250413626) (lf 129204361715875) (lf 129204361715875)) (node (lf 16711868569) (lf 828752502127362080) (lf 16711868569) (lf 16711868569)) (lf 3277089)) (node (node (lf 2214731785) (lf 9371981903129110954012) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 139653010145376) (lf 3959873587) (lf 3959873587)) (node (lf 195719848542244) (lf 122058139484240) (lf 195719848542244) (lf 195719848542244)) (lf 3359067)) (node (node (lf 12416393365) (lf 954857684640104492) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866543) (lf 9371972930014716657754) (lf 140200551866543) (lf 140200551866543)) (lf 110621361578709332299202606) (lf 10200743943)) (node (node (lf 1335331) (lf 1026937269984591924) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 6124985642184786214924) (lf 1695823) (lf 1695823)) (lf 9372063017957162926262) (lf 1144031961552699403))) (node (node (node (lf 581639) (lf 10469310492) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 9150548933142830039098) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967070923) (lf 828755800930730020) (lf 14967070923) (lf 14967070923)) (lf 3178801)) (node (node (lf 1237139) (lf 139646432870440) (lf 1237139) (lf 1237139)) (node (lf 105015777091751) (lf 8412670172889455689804) (lf 105015777091751) (lf 105015777091751)) (lf 1108016365720846502) (lf 3375461)) (node (node (lf 119859250954386) (lf 119858310889516) (lf 119859250954386) (lf 119859250954386)) (node (lf 15235375299) (lf 9150666050922397696102) (lf 15235375299) (lf 15235375299)) (lf 8855513644349823500462) (lf 128649974317063)) (node (node (lf 55528357437477) (lf 1026943867054456884) (lf 55528357437477) (lf 55528357437477)) (node (lf 62128917192721) (lf 747674510937079820) (lf 62128917192721) (lf 62128917192721)) (lf 17114718431) (lf 8855139800492854706200))) (node (node (node (lf 112709673787525) (lf 1035913683047710748) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243495) (lf 131955086458956) (lf 4228243495) (lf 4228243495)) (node (lf 140202699612375) (lf 909828290939273254) (lf 140202699612375) (lf 140202699612375)) (lf 3309887)) (node (node (lf 954848893111279762) (lf 16107044904) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 9076653868811560468630) (lf 8265123246295321624660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61030076801067) (lf 3244399)) (node (node (lf 4228112407) (lf 12214255668) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964814980) (lf 747685501624123400) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 811091) (lf 13690830859)) (node (node (lf 88859811120682653817520134) (lf 1144050653250650164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698569923) (lf 828750302298767380) (lf 14698569923) (lf 14698569923)) (lf 3350935) (lf 7895981166252251250712)))) (node (node (node (node (lf 548899) (lf 136349643374616) (lf 548899) (lf 548899)) (node (lf 57727649128457) (lf 9371909859828724056118) (lf 57727649128457) (lf 57727649128457)) (node (lf 14967038103) (lf 8191102048734865047574) (lf 14967038103) (lf 14967038103)) (lf 3260687)) (node (node (lf 1302663) (lf 8043735265026314502172) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 123159932829786) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15772459235) (lf 101166881767472) (lf 15772459235) (lf 15772459235)) (lf 3260753)) (node (node (lf 1253401) (lf 1144037459110920232) (lf 1253401) (lf 1253401)) (node (lf 434205) (lf 9150593984532266614870) (lf 434205) (lf 434205)) (lf 62129856897103) (lf 3219847)) (node (node (lf 10625756950164884619280) (lf 15704342580) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 981897982156300482) (lf 12348604424) (lf 981897982156300482) (lf 981897982156300482)) (lf 7986798647) (lf 16643981323))) (node (node (node (lf 1409392645) (lf 9371927857734559154200) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438178) (lf 128655343566906) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1745049) (lf 747685506053357600) (lf 1745049) (lf 1745049)) (lf 3211559)) (node (node (lf 5436088337) (lf 1008900880973791272) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 136354743648356) (lf 12550824099) (lf 12550824099)) (node (lf 1892455) (lf 1071978769453793374) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 12550660253) (lf 1026915279751774252) (lf 12550660253) (lf 12550660253)) (node (lf 860289795624386718) (lf 8855464099248444571744) (lf 860289795624386718) (lf 860289795624386718)) (lf 132507192090799) (lf 963853888912556043)) (node (node (lf 11208532131) (lf 1144030862041055284) (lf 11208532131) (lf 11208532131)) (node (lf 7449747535) (lf 7010429357724455305228) (lf 7449747535) (lf 7449747535)) (lf 25233924214) (lf 1144034160575987723))) (node (node (node (lf 9739988966106397196292) (lf 1144000075715117084) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768634470564) (lf 8486511182484352008250) (lf 96768634470564) (lf 96768634470564)) (node (lf 53332690034775) (lf 101166076182564) (lf 53332690034775) (lf 53332690034775)) (lf 3326257)) (node (node (lf 1728659) (lf 954865381221548072) (lf 1728659) (lf 1728659)) (node (lf 135802102669479) (lf 8486529206778466173004) (lf 135802102669479) (lf 135802102669479)) (lf 1108016365720846502) (lf 3506533)) (node (node (lf 2214830101) (lf 128654404042796) (lf 2214830101) (lf 2214830101)) (node (lf 14295867587) (lf 747674506507681800) (lf 14295867587) (lf 14295867587)) (lf 1974385) (lf 425991)) (node (node (lf 125905692565667) (lf 1053967664244621364) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 855785093665898508) (lf 1728595) (lf 1728595)) (lf 140204310388927) (lf 819738698689347608))) (node (node (node (lf 95118293049477) (lf 7822239228152575868956) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (node (lf 9371954918371161129118) (lf 1071957877524906022) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227975)) (node (node (lf 30238650343447) (lf 1117004865827602472) (lf 30238650343447) (lf 30238650343447)) (node (lf 136351858475160) (lf 8634103163766457532500) (lf 136351858475160) (lf 136351858475160)) (lf 1630363545429098538) (lf 3375473)) (node (node (lf 10805829783) (lf 1026920777309929524) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 87967909806088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651) (lf 14362402902)) (node (node (lf 127005875298467) (lf 8412553067204515938358) (lf 127005875298467) (lf 127005875298467)) (node (lf 22817710162) (lf 828753600833699860) (lf 22817710162) (lf 22817710162)) (lf 3547567) (lf 1026904284635496472)))) (node (node (node (node (lf 1597573) (lf 8855392002071987912728) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 8634103147273783115830) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1108007568553951382) (lf 855785094336987158) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162391)) (node (node (lf 1695903) (lf 8043744272225569259548) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 131956025983066) (lf 97318457409680) (lf 97318457409680)) (node (lf 15504007363) (lf 909831590682116158) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 18143619751945) (lf 1080990361923141672) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705591) (lf 9371981935014948159574) (lf 69823216705591) (lf 69823216705591)) (lf 69826438324327) (lf 3408255)) (node (node (lf 123705863938201) (lf 954875276826345524) (lf 123705863938201) (lf 123705863938201)) (node (lf 1053962173398212802) (lf 104460584468488) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16712130775) (lf 1008918473160097803))) (node (node (node (lf 1155205) (lf 8855464059666025971736) (lf 1155205) (lf 1155205)) (node (lf 26941055131685) (lf 7822338323837052616762) (lf 26941055131685) (lf 26941055131685)) (node (lf 1117015867253227672) (lf 101165807829024) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3326247)) (node (node (lf 11879587985) (lf 426024) (lf 11879587985) (lf 11879587985)) (node (lf 3557072917) (lf 136354877866086) (lf 3557072917) (lf 3557072917)) (node (lf 56631493189671) (lf 999910174930747466) (lf 56631493189671) (lf 56631493189671)) (lf 3277151)) (node (node (lf 14698373277) (lf 1144008871808237612) (lf 14698373277) (lf 14698373277)) (node (lf 1144019320927797406) (lf 9372026976508780085344) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 140203773485287) (lf 100059182333963)) (node (node (lf 11476983971) (lf 1117010363385823284) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 8191020978444014092300) (lf 7449731143) (lf 7449731143)) (lf 2089087) (lf 1053967664244621323))) (node (node (node (lf 352267) (lf 8412490002516081475612) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 9371999934020294885434) (lf 1433647) (lf 1433647)) (node (lf 69825498701903) (lf 90165322760228) (lf 69825498701903) (lf 69825498701903)) (lf 3506485)) (node (node (lf 46732801155093) (lf 13690830888) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 8855473095452583051340) (lf 105015642742935) (lf 105015642742935)) (lf 66528037642343) (lf 3424615)) (node (node (lf 10805813389) (lf 8043744281021662281772) (lf 10805813389) (lf 10805813389)) (node (lf 1679493) (lf 747678904554258440) (lf 1679493) (lf 1679493)) (lf 1657386792662138960) (lf 837769595309211702)) (node (node (lf 1026915284114751620) (lf 1080990361923141684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839151171) (lf 7453340366678639755276) (lf 5839151171) (lf 5839151171)) (lf 2089201) (lf 963853888912687128))) (node (node (node (lf 918820095555379332) (lf 7896044218846057807900) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (node (lf 53332689952801) (lf 999890383721447462) (lf 53332689952801) (lf 53332689952801)) (lf 3162443)) (node (node (lf 84022336846697872777953286) (lf 1008922871206674472) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1531963) (lf 8855473099850629562452) (lf 1531963) (lf 1531963)) (lf 131407411962027) (lf 3359091)) (node (node (lf 1564831) (lf 12482723892) (lf 1564831) (lf 1564831)) (node (lf 99739700883462732043010058) (lf 90166933094408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859763) (lf 14630469643)) (node (node (lf 1035927981061849222) (lf 119858981978166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916693) (lf 792714905257377812) (lf 14295916693) (lf 14295916693)) (lf 3227913) (lf 7822239225953552613400))))) (node (node (node (node (node (lf 548869) (lf 117657945423896) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 131953610063926) (lf 57727112241189) (lf 57727112241189)) (node (lf 65427317907527) (lf 999880487445512212) (lf 65427317907527) (lf 65427317907527)) (lf 3195149)) (node (node (lf 385055) (lf 125354795368476) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 123159664394326) (lf 1450033) (lf 1450033)) (node (lf 15101321377) (lf 101166479114282) (lf 15101321377) (lf 15101321377)) (lf 3391821)) (node (node (lf 100615985488019) (lf 1117010363385823272) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325099) (lf 8412697199984778100822) (lf 12819325099) (lf 12819325099)) (lf 130857655943338) (lf 3408249)) (node (node (lf 1318945) (lf 13690830900) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 999890383049900040) (lf 129206509478091) (lf 129206509478091)) (lf 8121147495) (lf 15436144742))) (node (node (node (lf 1597587) (lf 8486466127796380549144) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 112162668904506) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101255833) (lf 1071957876451164182) (lf 15101255833) (lf 15101255833)) (lf 3490073)) (node (node (lf 2214731789) (lf 8855464061865049227292) (lf 2214731789) (lf 2214731789)) (node (lf 131953275011216) (lf 128657893703776) (lf 131953275011216) (lf 131953275011216)) (node (lf 1876069) (lf 122058139484230) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 10805780631) (lf 1144050653250650152) (lf 10805780631) (lf 10805780631)) (node (lf 105015911309487) (lf 8855446081551400173658) (lf 105015911309487) (lf 105015911309487)) (lf 110621361578709332567834702) (lf 83571943735320)) (node (node (lf 1008894837821505680) (lf 963886874261880884) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 182524098199564) (lf 5534689831825006821388) (lf 182524098199564) (lf 182524098199564)) (lf 16577781975) (lf 1144030862041055243))) (node (node (node (lf 73735) (lf 9372026936926361485336) (lf 73735) (lf 73735)) (node (lf 3020251149) (lf 9371900854828492554298) (lf 3020251149) (lf 3020251149)) (node (lf 190221619183690) (lf 6494001601647080685604) (lf 190221619183690) (lf 190221619183690)) (lf 3260715)) (node (node (lf 1220755) (lf 125351036878888) (lf 1220755) (lf 1220755)) (node (lf 11437512784544503578646) (lf 136355548954736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407143526567) (lf 3440993)) (node (node (lf 102265185861778) (lf 112161729380396) (lf 102265185861778) (lf 102265185861778)) (node (lf 1728707) (lf 9371999957110039068772) (lf 1728707) (lf 1728707)) (lf 140203773452495) (lf 116553870016519)) (node (node (lf 8338730055520019054755) (lf 1080983764853276724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130856783569098) (lf 6494001588452941152268) (lf 130856783569098) (lf 130856783569098)) (lf 1720444884026638398) (lf 85772107743256))) (node (node (node (lf 81000833945388945089052676) (lf 954848888547082268) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 125358016593996) (lf 3154468903) (lf 3154468903)) (node (lf 105785658228184424664121374) (lf 792724800862027814) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522871)) (node (node (lf 86321931657349) (lf 15301640232) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 8265105231896812109908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 66527500738601) (lf 3457387)) (node (node (lf 2214846487) (lf 9150593961442522431532) (lf 2214846487) (lf 2214846487)) (node (lf 14295867525) (lf 101165136265224) (lf 14295867525) (lf 14295867525)) (lf 16175186096) (lf 12482723851)) (node (node (lf 56628540153895) (lf 1144042956669141044) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698602707) (lf 999876090070286348) (lf 14698602707) (lf 14698602707)) (lf 139654621692128) (lf 1143997876691861528)))) (node (node (node (node (lf 548875) (lf 126454038577176) (lf 548875) (lf 548875)) (node (lf 26940786647049) (lf 8486457137089800208438) (lf 26940786647049) (lf 26940786647049)) (node (lf 14967038163) (lf 828752501456273430) (lf 14967038163) (lf 14967038163)) (lf 3162383)) (node (node (lf 1302673) (lf 136349911810076) (lf 1302673) (lf 1302673)) (node (lf 62125695672337) (lf 131955757547606) (lf 62125695672337) (lf 62125695672337)) (node (lf 7181475939) (lf 101166881488944) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 7895918115861830975622) (lf 1144034160575987752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483373) (lf 8412724221582542372950) (lf 483373) (lf 483373)) (lf 69826572574827) (lf 3506553)) (node (node (lf 10625473221738958618640) (lf 15033172020) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129206509461699) (lf 96761721257992) (lf 129206509461699) (lf 129206509461699)) (lf 8523800663) (lf 16107233392))) (node (node (node (lf 872488965) (lf 9371909843336049639448) (lf 872488965) (lf 872488965)) (node (lf 129205167055019) (lf 123157785346106) (lf 129205167055019) (lf 129205167055019)) (node (lf 1843413) (lf 6494001599448057430048) (lf 1843413) (lf 1843413)) (lf 3326241)) (node (node (lf 3288473609) (lf 9150666010240467468316) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 126459138850916) (lf 12550856883) (lf 12550856883)) (node (lf 195720049893412) (lf 12348883024) (lf 195720049893412) (lf 195720049893412)) (lf 3391835)) (node (node (lf 12416458905) (lf 963864884029063212) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866527) (lf 9371981937213971415130) (lf 140200551866527) (lf 140200551866527)) (lf 110621361574202983892762670) (lf 10201653272)) (node (node (lf 2617548835) (lf 1053958868151468084) (lf 2617548835) (lf 2617548835)) (node (lf 5436465227) (lf 6272559594774731063308) (lf 5436465227) (lf 5436465227)) (lf 2039929) (lf 1008926169741606923))) (node (node (node (lf 1237127) (lf 954848888546983964) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 8265123232001670463546) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569931) (lf 828759099465662500) (lf 14698569931) (lf 14698569931)) (lf 3211569)) (node (node (lf 12013723795) (lf 12214255656) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 8412679180088710447180) (lf 105015777091735) (lf 105015777091735)) (lf 130857387704486) (lf 3391845)) (node (node (lf 119859250970770) (lf 123156845821996) (lf 119859250970770) (lf 119859250970770)) (node (lf 1679555) (lf 9372063008604333998182) (lf 1679555) (lf 1679555)) (lf 9372026984762365821102) (lf 139646432772103)) (node (node (lf 55528894308389) (lf 1053965465221333044) (lf 55528894308389) (lf 55528894308389)) (node (lf 12396644407632502292496) (lf 828755799320117260) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17114718399) (lf 9371648634557661675544))) (node (node (node (lf 95118293082253) (lf 1080949679992504348) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 136353133035596) (lf 7449468967) (lf 7449468967)) (node (lf 9371954918371161194702) (lf 101166210482214) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3350935)) (node (node (lf 954846693886673028) (lf 16643981352) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614297241) (lf 9150566961834990714964) (lf 136901614297241) (lf 136901614297241)) (lf 61030076604459) (lf 3285391)) (node (node (lf 6375596055) (lf 954863182198259764) (lf 6375596055) (lf 6375596055)) (node (lf 12027664488512300269574) (lf 792721498568917000) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 811059) (lf 14227767303)) (node (node (lf 88859811120685952419553286) (lf 102266795671606) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698569875) (lf 8191075026037589147668) (lf 14698569875) (lf 14698569875)) (lf 3449251) (lf 8412490000317058220056)))) (node (node (node (node (lf 1106053) (lf 139648178307096) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331929636) (lf 9150566945342316298294) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16577650839) (lf 747680008495218710) (lf 16577650839) (lf 16577650839)) (lf 3293455)) (node (node (lf 1433735) (lf 8412670146501176623132) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795094032) (lf 125358956118106) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15369789635) (lf 855780693203468336) (lf 15369789635) (lf 15369789635)) (lf 3293521)) (node (node (lf 18143619768341) (lf 1035953265466703912) (lf 18143619768341) (lf 18143619768341)) (node (lf 368669) (lf 8634103164865969160278) (lf 368669) (lf 368669)) (lf 62129856897071) (lf 3416479)) (node (node (lf 88521357631641) (lf 16107044916) (lf 88521357631641) (lf 88521357631641)) (node (lf 1053955576194228418) (lf 12348686344) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 7986667575) (lf 17046757502))) (node (node (node (lf 2483134469) (lf 8412724187497681911832) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578930204834) (lf 131953878499386) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 2040033) (lf 792721502327144480) (lf 2040033) (lf 2040033)) (lf 3227943)) (node (node (lf 5436219409) (lf 1026915279751708712) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 61029942616135) (lf 130854232637544) (lf 61029942616135) (lf 61029942616135)) (lf 3162463)) (node (node (lf 14698143901) (lf 1035922479140732972) (lf 14698143901) (lf 14698143901)) (node (lf 1144019321196298414) (lf 9150612004428334268512) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 140203907735783) (lf 1035911486239457304)) (node (node (lf 11476967587) (lf 981902372551442484) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 666609715362562060) (lf 5302214727) (lf 5302214727)) (lf 25233924200) (lf 1053965465221333003))) (node (node (node (lf 9740061023700435124228) (lf 94568469331996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768634470540) (lf 8486529196882861523002) (lf 96768634470540) (lf 96768634470540)) (node (lf 69825498701915) (lf 101166076264484) (lf 69825498701915) (lf 69825498701915)) (lf 3391797)) (node (node (lf 1220629) (lf 981886979388424232) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 8855464088253328293964) (lf 105015642841255) (lf 105015642841255)) (lf 62129454243941) (lf 3539301)) (node (node (lf 2214830093) (lf 131952938975276) (lf 2214830093) (lf 2214830093)) (node (lf 15369609411) (lf 792710503452475400) (lf 15369609411) (lf 15369609411)) (lf 62129856913489) (lf 1105972)) (node (node (lf 125905692565637) (lf 1080989262411497524) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839167571) (lf 101164465569804) (lf 5839167571) (lf 5839167571)) (lf 140203773386943) (lf 837753097467265048))) (node (node (node (lf 112711552835717) (lf 8412535038512355262492) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (node (lf 9371954918370892693662) (lf 855775195645329446) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3260743)) (node (node (lf 47830836387863) (lf 1144026463994478632) (lf 47830836387863) (lf 47830836387863)) (node (lf 136351858475160) (lf 8855464092651374805076) (lf 136351858475160) (lf 136351858475160)) (lf 1630363545428901930) (lf 3408241)) (node (node (lf 12819112095) (lf 1053942375476805684) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 747687700647411720) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 14362001419)) (node (node (lf 127005875364007) (lf 112162400469046) (lf 127005875364007) (lf 127005875364007)) (node (lf 186922681647124) (lf 8191102047635353419796) (lf 186922681647124) (lf 186922681647124)) (lf 3383707) (lf 1080947480969248792)))) (node (node (node (node (lf 1204359) (lf 9371900836136794882072) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 9371981917422762115126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101255893) (lf 101165136658454) (lf 15101255893) (lf 15101255893)) (lf 3227927)) (node (node (lf 1695919) (lf 8412679153700431380508) (lf 1695919) (lf 1695919)) (node (lf 131953275027628) (lf 136354072559706) (lf 131953275027628) (lf 131953275027628)) (node (lf 15504007331) (lf 104465953325118) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 1261021641035644936) (lf 1117019159478976552) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823216672815) (lf 9372026971011221946454) (lf 69823216672815) (lf 69823216672815)) (lf 61030076833839) (lf 3441023)) (node (node (lf 123705863938193) (lf 981896874993221684) (lf 123705863938193) (lf 123705863938193)) (node (lf 1679437) (lf 122052099489800) (lf 1679437) (lf 1679437)) (lf 16712130743) (lf 1053954470104891403))) (node (node (node (lf 11074183301) (lf 9371972893730832941080) (lf 11074183301) (lf 11074183301)) (node (lf 3288703019) (lf 8043699252721969889338) (lf 3288703019) (lf 3288703019)) (node (lf 1794139) (lf 999900283084193824) (lf 1794139) (lf 1794139)) (lf 3522857)) (node (node (lf 96767761850508) (lf 112155286732840) (lf 96767761850508) (lf 96767761850508)) (node (lf 1387137825643986964) (lf 139653412798566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 61029808136231) (lf 1071978764487688286) (lf 61029808136231) (lf 61029808136231)) (lf 3318163)) (node (node (lf 12550660243) (lf 100067101294636) (lf 12550660243) (lf 12550660243)) (node (lf 9371806279240076607646) (lf 9372063005305799114848) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 131407411994831) (lf 327687)) (node (node (lf 12013854883) (lf 1144031961552699444) (lf 12013854883) (lf 12013854883)) (node (lf 7449862223) (lf 666609717644263436) (lf 7449862223) (lf 7449862223)) (lf 69826438225983) (lf 1080992560946429963))) (node (node (node (lf 614411) (lf 8486276978811053899804) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 116561923440716) (lf 3288719403) (lf 3288719403)) (node (lf 69825498701855) (lf 828755801064947750) (lf 69825498701855) (lf 69825498701855)) (lf 3522869)) (node (node (lf 46732801187861) (lf 14227767336) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 9150621000632472748108) (lf 135802505322663) (lf 135802505322663)) (lf 62129454243881) (lf 3457383)) (node (node (lf 10537312397) (lf 8412697176895033917484) (lf 10537312397) (lf 10537312397)) (node (lf 1876181) (lf 792714901499052040) (lf 1876181) (lf 1876181)) (lf 1657386792662138928) (lf 12214919222)) (node (node (lf 125355399856260) (lf 1117019159478976564) (lf 125355399856260) (lf 125355399856260)) (node (lf 14430150867) (lf 909804095509413900) (lf 14430150867) (lf 14430150867)) (lf 2089185) (lf 981868287690604568))) (node (node (node (lf 918828891648401540) (lf 116558702215196) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452267) (lf 131955623329876) (lf 16040452267) (lf 16040452267)) (node (lf 193520556818512) (lf 8781650069469870669862) (lf 193520556818512) (lf 193520556818512)) (lf 3195211)) (node (node (lf 84023517438318590189256710) (lf 1053958868151468072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341803) (lf 9150621005030519259220) (lf 4228341803) (lf 4228341803)) (lf 131407411765419) (lf 3391859)) (node (node (lf 1826975) (lf 963872580610506804) (lf 1826975) (lf 1826975)) (node (lf 99740291179273090748661770) (lf 792724797103849480) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1728691) (lf 15033491552)) (node (node (lf 1035927981531652230) (lf 123157516910646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1745045) (lf 855785094202769428) (lf 1745045) (lf 1745045)) (lf 3260681) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p27775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99c31a4057808e015a029c04700a50156023805480b3011c02c41e9809607a2034c05b00d1087e02e821e86e301341b8406580b601921bfc05f06fd0dbe026836e86eb01341ba4373809a0dca0f6c04b03d907c602581f083d7012c0f541ef809607ba080c049020103fe02480fe81fb012407e437d80be0df2033c05b00cd01ae02d806a8dd70f241d1422180ba0882373ccc911191b7638587008da31c2c36e46a98e161aa2332c70b0cc91b2e38586d08d0f1c5c343460f8e26183a33ec7130dd519c6389867c8cbf19c432f463f8ce218fa364c6cb0d911ad636586b48d471b2c351468d8d961a32370c6fb0dcd1b7e37d86de8d171bec34546d38df61b4a2b9c71b0ae51b6638d86e08d831c6c36c466f8cde1bca35fc66f0d811a6633786988d7b1afc37846318d7e18c2334c6ef0d7918b6377862c8ae71bf42b943198cd20c6238ac04b0e2935a60288d6883f301440fc420180a208020fec05103f907ee02881fa83ff01440ff410d809e0432089c04f022504460278110821f013c0874cc580a233126dcc04f02ea04940864db7894200aa336c6bf0cd9257622c895c8d0719bc3414db580b602a4125803700c936ce061811701f9363e013836c8e07073c670461f82ea028230ac27f0aa5022e30a808a8bdb17b40344613808e022c02386130e06187c6c780fc9b6315641e84daf80ba35526d6c6730bf117ae023805f0bd63662697c6ff0db50e061a183808e2b099c697467f8e2a19fa6d5c273014136a614d80a09a9f022c6a780fe9b4f0b7419f4da58176368e02882750141368623d83d29b3f0b0c3114d9d81260a926cdc02f00d136661d7804706860dc26cbc04706e1364e6c9808a9b2b1a3c1e84d938c2617f402b46198c32022a6c8c047023603fa1c0c4ef0701363e16081f899d311f46744d8d8bfa1a4a6c5c5eb06e5183e307808a9b1307840f546ff8e2e1bfc2b94d3b8bfa1942327c11b015a082413086228c7711f41e94623808e188c35f863b03d200440028d3a8c47011c30086230c9d19ae377866a8c931afc3244d8784f2153a6c2c04f030610540874d8383be36060db82568cf719bc33d45ed8bda022a6bfc03b04a235f60db81d88c2318440454ce981160f4c674860e9a8f06d46a34d7b808e029403280551af317f43044d7787b635d622a84429ae7115459c46f980a21be26b8c277067535961ec83f4843b017410e4a359aca28d26b7c30d146935b634c866f0c19182e32486bf0c1535ae05d8253053901ee05d825300f535a613a81f89a4b0f6469245f38be61a8a37cc2750df11b1e36384809acf16142d94d65861a26526b1c71d0d5f1c5c3574d6189021b1c2da47098e161c2230bc61701151aae35586cb0e451a7638b869c9abf163c22c85c49abb05f419f4d5b89b2338238cc71b0e32347a320c7130c8118de38186368bfb1c0c2fe4d558092022c6a781008c0f1c543034d2b9a560a526a5c4ab1a6b15cc69a86cc80f700ec03d463580ba012c0d98d55043e18d4321c7150c8518ce0258d548bdb183c38986048bd719ec04585ed0c3117a6319863b0bd217ac2fc86791a953566309808a9a97352c02b46758e0619d26abc63b0d7e19e26aac1b303d5354e1a1840906e9193e029800301f90a4e03282930c0e1c543274d4d9a9a022a6a8c7030c3d353e30f87030c25353630a8cf901f9194e2f586529a97001c1b8461d8e2618726a4c049006602b408d8d2980a6022c69485f89a8f0a0402882cd03f133f667e82929a6f34dc3194d4585020ba26a1c7130c6519ce38986729a8318a40c84d3f816634f60c7808b1a5218a231cc08f0539188631086ef0c7134ee07e80531a73187469bc7130bf1186e38a861a9a6b1c6c37e4d338bd618ea698c71d0dc71c5c37141e18c76022c2f5861683b7076c00d81e09a5f06cc0f44d2d852634ae045864d1a531c4c3074cd980a20a0437cc1b503f117c62f886f899ab33542d84667803a00a40ec43398b0a336219bc33901360cda2fac5f50ccd349e0df81c10b0134961fb8d238d4616d42f9c5f30e1d17de2fb87189a4304141744d1f8b0a171232bc7170cad17de2fb87050b6934760c2833b013e11da68dc5850b6934662c885c48cc31c6c3304d1788fe1a7438b86c49a2b0f6c2214d1387b20fda688c0f9058d1c0638085728d3f1c2c34f46278be6189a687c69b0d5b1c6c3564d0d8d5a1c6c38245ef8bde19941634d0b8ae61ac438587009a131a6c353c71b0d4d196638586589a0f165c682c0f90819340e13e82329a0309ec11a4adf8b82157438c871b0de92b7623f86c78e121c2c3634ad987ae0fd256acad515b2135c2718ade95b32b8426c8adc95ab2b6456b84dd15a933fe14a8cfd8c661c4c3264cfb8cee33e6377862099ef02640154cf5837206ec2c04cf387820e72678c3c501411ade0bc847083571c4c35b41a58356023c0d24cef8136069a676c0bd054533ae05e82a499d31c4c3474ce784f21542239c179034511be239809d08dd33960de823299c70de427b4ce18b6612ac66fc7070d9f1c5c3674cdd8afe15dc0bd817d05cd336e1bc844699b316cc66bc5c319ab1c14669c71b0e3133462c485b4999f03540a44ccd8af615dc26884cb050607e2665c58b0b69332618b8956998f0f8c1f2802a998b06f413d820099871154660c3db0881) (ReplayFast.packedGroup 6 0x10cc08a808d009e007c00b8b6316d206a4606811d01de2faa5b1c5db012a026421484771ca610cc5f78095013211dc08a808d003e005c0d48b73022e03bc5b14bef822a0254046801f002e046408d81a901de2fba63cccb918fa31e425b8c7e99733c2c65c84b919753c2e25d84bf197d394e21d872e8d87394c36142938b820a4c3914b9184062e425b7c0510a6e134a5b6cb6d04162dba617c20d042a30ba5fec24d05392d7e5fe8b5f041a2fca784c30d0ec930ee028804f06560abc1764c1f809e307c5ca811b18753c1e1048205189d3c160288f0389261342684c3d71e0234246834f0181ba393a77fc5ff0cee0dbc00380549dfb13fc28084ca8bd3098438d41eb8bd207aa6d9c26f03d530de1e78db30d2530d661b820918693bee29f849b0995369e1408da69df30ea477bc34507293bd669381f89de701240b786169de30fa4777c34d0b013bb60468345008200aa775c26703e13ba602083ff06d903c60af80f09dcf05b40804de9870a37a2772c163018e053a27dc3c309f60d341cb48978dc21aca3e4cee51dce1f2406e88969dcf036406f881a9dcb1fd443580db13593b8e38386cf09513b862c385b09dbf16ac2c04edd8ade0afa76dc48f0951197622b865d0ada15ac2798d310b81197622b82a71da1196e0e782bf0cb6197436986a3095615b41fb4ed98ada12b236ac68d0da93b5e24a82250a093b561c383aa9da7143c722c48f1c8a13ca768c45708813b3e286849109e53b3603c82569d970d4c1b1802a9b1f00646c74ec9850e157a763c1e718e53b1634d86a708193b0e2d184709d83142c2e14ebf89ce338275ec31d06713aee24784aa9d730de42794eb789ca12aa75ac379088134462cb8d109beb0de427c46a58cbe1a92388c3b71be917be2f7871e8beb17d43884eb388ae110a758c02f00aa35e43774eaf8dba1c7a756c27b037a07ea755c2751d4901fe01e807e9d53070c0e285809d4f017412f86169d4b06d40fd4ea3890e11da750c4bf06e53a7e02f83b90c1d3a7610a8c729d3709b40b88d589d3302ec127807e9d2f05f418381469d2b16342e14e93817a3a460bb80a09d1f02f4746c17901413a2e139824d1d1306dc1194e878e321c12742c48f19c13a0e1ec84429d03337c2d94e7f891e12b273ec55f1cf717c43864deb9bd60dba6b1cd63088539e605c8bba9be30ec46f883729cef00bc1d080668c9719bc3254e75807e03ba6c6cd8d07a139ce6bc80649ce3034c0a74d4f8092353a737c043005539b624e8e6b8b521602734c0930122175c2a74e6780e6095a732c25f036208f410f4e63877a12dc1b842978ab20a5a730c17b019a044a72fc17d060e09f419a4e5d860e340a72dc4f513d30c6c10d830a854f1ad439186b30dc2143c27985690b810a7e1538091053d232e03c8162918f27a446388cb09ca2762463c4e909c6231a4f4c9e91192139c4eb4e5980fa095a72bce4f08b2395634d8e5399a61702728c48d0955393e1eb83f69c970f5c7254d4b891a352a726c4591abe120436487229c97357c1fb869f0e3d392627385b081e3031c0a340ed81e200640764e478a1e170a722c4a91c871b2c3724e418d160e9a71fc69d0d9e12a42b683f4889311842244e3d87ae38ee34e83f49c7316ac20e4e378b560b9a36cc6d91c6138d622c84809c671b8427c4e318a1e13da717c4950a0538b61c684508db31b643424e2b8d8a11fa714c4570889389e13e833a9c4b1c1c2da4e238932125c0154e2187c211426d4c2991b5106660cf81990141387e11585049c3b12542594e1b84560c2a70cc68b0d65385e0db82349c2b017c02d8e0c9c27017c02e8e049c2313e42d88e0f8e121b92706c3c90749382e6bb8e098d62381e38485b49c0b123c27c4e0387b2111a700c5a30bb137fe02586790cea34cc6ac800d03d537f605c80a09bf700640ec4d2f9a5e130a6fcc03d00f937de01f81de9beb0d0c6f9c3711be336b402b4701809210243808cfb020137be01a8049014e37bc37d861d0c0937be0a980649bdb126c2814deb9b5a01525efcbe5097e2f7a6f4c46b07ce11426f3c17b019a051a6f2c557096e14a26f1c16d058603f26f0c147029603542284db7894636da6efc67b06dd088632182209bbb1b7435884409bb709e46b54dd987b2110231cc09b0c7134de69b81e881c30c4c0704dd78766183a6eac2770539374e6bc80668c3f013c30f4dd18bca0a926e7c26b1ab133c60c28cf09b9b15442a7849b0a11372e29980a09b9300541b84dbf878a36fa678c28519e1371e24a85089b7f175c6df460b805e02943054dc58c1e18642fc867b00ae370e003836e99ff33fc0f54dc1881204026a0c60f1a8136563078d949b7f0a142a8452b8d7a14aa6dec2c1066936ee69b87149b6717f402b4d9b818a04326cbc48d19c1364614285cf0675362634783ce9af7175c142833c9aaf0bf419a460b80ca182c10f4d5386920d1c2c04d49850a173c19e42938d9211fa01bc0a9006e092c14942eb821e16ac17242e385c615e41754cc99aae0dc2309c0510c250a4e02d82928bdb016c2f6471b8096362238bc0b71b6117ae1db85ea8bd301342f4471382ce352231dc3b30c751c2e13182968703017c1c047018772354a37ec05b1af51bee0b38db28de7059c6c8464f82ce193a378c3b11b2d1bbe02d8d9a8c6b)) (q (ReplayFast.packedGroup 6 0x3fa61e18fa88ae315c41fb44f79fb23dfc113822304360ddc4cb898d1fd63b3c27b84f91326142c2458fe89fd71ba435a8e029fd3168426a85d9065607e27f3c315111d3f96271855e9fa73f4c4cb48af862a22ba7f0cfe113693f764e1865d13b5228e7d58dab06b6228a7ebcfd11335228e2f185db04360ddc7ec8fdd1f1e3dfc7e88fd711460c544534fe38b1a144c2e04fe1936219744d54fc9891e3ada451c48f09f20c543748fc911453f7e7b4855f0406130a7eec98f1336265c32e898c9fb7166c2654ab99582144c55c4fd9911626527ebc65d1fab0c544414fd3862a2232602cc050ab230027e8c31511213f3e464865d11853f360f382c895cb115c22c8ae48f9f037c06e87ce9de30d2c013859d083a3bc4157810c9f97143c28e89dc9f931ad47e3c3d91da13e664c68989131e26644cd83d91da216147cc4fc580560adc7dfc3eb0b013eae2ee85e106ee3eac445835b1f7d3f0e4438fc189ce21327dfc3151f66223c448884d091e16143814fab8bc2086c1ad8faa939f27144e789e71a1f0f647688d0f07e92c462308b109f7b0fac0848e389f7738fc3834fb981be03743e34fb788ae3c427dac04303bd3ece18a88869f630c544394d0d87b2332c6868ed09f5b02dc6ca4fab9ee62642381c4e70e053ea61a2839c9f43036c6924f9d803a077a7cccd0d0b653dee3568e029c67380c2478e330d6536ae7bd8f99071201e409e813b1ef23e8410d83771b56096c0e481b704723e7413e827f03ae35bc1868fa90bb6176451c85a50b420bcc46989ef1d8e28ca7d4ca3b146e234c7d68a309b573e641c2813d026e113c7d482731f5636ac11c80bd1196035c7548583061a28a451c8faf9a460fea7ccc389070a04f409d8f991f5e06dc0218f9c9f5f3ea403c825b04e608e40cc801b119610e40774f999f4204f41c4813b089e3ebc7cc827d1cbe08e42d28ea89f5f01e44ca8fb11f5e096a7d8cfab0bcd3ebe10d8377039206dc7ce81d71336265c45e89911f5b38c424784e51f153eae13982390b723aa27ccc07906ee26547cc8fab04b53e662ed821b06ee06dc11c8f9d04fe075c7008f989f57176c10d827304723aa42d1835b1f313ea6010809704713e9e4c48fa5861a28a27d1c09b03513e861c48385027a01e409d81371f4208e47ce82730086096a7d0c021036e36a412d4e879d0e16d27cfc50f09c633527cec239012e00aa7cdc50f067117de2c285f71abd3dc62478f7119953e664c88999132e262c24784e30b1238427cbc99b1c9b263c432898b1c9605547264f958e12359a7c9c5131d293e460b980a09f1f0c5444248a1862a22827c6ce0f1dc13e2e72184aa9f1316146704f878b7216027bdcf7b1edd3e1613982a49f071c1c2d84f6f90f63dba7c0c18b10193dfe4c48f7d862a21fa7bdc227028a0e241ae802b0e731ce43ab4f79837a09ec11c4a4d861a293239cc3150e7121ee18a830d10f5222e18a888a9eef09fc2a7497b8b0a162c4bd4f7393323dcc7bac4e711793dce4cc89951322266c6b3848f1ee3383c27c4f6f90ca0c444be4eff82e6069a61bc0b1186d3b8e26c8ee2986b02c477f4c2f985e30d2763c4e11d8d0a5e05b82969d37012c74d4e578b1e395a6f8c0b11be11c060b787009bcb0ef46f24f6d876a1c5a2f5c0b10bd51976287865c9d430ef47504e9384ee3a4a751c1791d4511261ed84488c7702d431d470b81661c2a1c0c3b707011bf601786fc9e6f05fc79b4f6b82fe3c92053c035014d369e0c08da69ed3135c7284d7b830a35ea37dc0490df51bbe05286ee99cb09ec6724f67868a0e5a7b2c4bf03d53d8e1e2827f01413d861e4847e9ebf0c343b34f5d86261d423d5c05f0f56330c3d84f5b9e0217ce2f98cd09eb306d40fc4f57855e0b9275bc1cf1d6d3d562b484f89ea709d40ff4f51804a00640ef4f4f836a07f263fce0f0b6907b663f81ec9e9b16a41748f4b8afa13427a4c0af03d53d1e2bf82e89e8b34e402a4f43878609fc27f854c83d731fc0f54f41878a06142eb84749dd706cc7754f3f861a1fca52bc4e309ba295a5a7c5930b12163c5a74f3d8b52124c2654e73805e39ca0eec1b703b93cee2c08d531e73127c0154cd58b0a33542e04d01837a3402739c0a51ce6014a79bc3c1089a11d26e8c0bd1ba206a22a5c181067915262a4809f0a953cd611582549e6709d40fd4ee38b0e123477185b29b6712fc6d94f3182d23c42797c15d00f93cb62fb85c09e5739f42d84f29887e11c2793c531099d3c9622681489d4f08743248ea69e470b0472f4f2182de102407f40a782a6029c0334f1f8b560bb2327c2c30c9d3c762d3841c9e371c342db4f19835e07a278bc5f307e93c560d9871a8c67099c3194f1385820cf2788ce871acd30ee2d28c3a9e1f16c42b987049b3f19dc33a8cf91ab2002c07f4b91892612ca5c4cb911711134e1368d9e899f134c2ba84ce9e1b17cc56c4f0b8c3a03f2729c5a71e0937ce2c285c09a770e342814b6f8b422dba69ac34306f932ee364848099730254046811503522faa63fc015000a37ca5f5c04f17d531f606e83fa98170aac6054c0d9a760a52605c48d1ca2165469a4beb97d22fac5b0804f17df045c5b34beb809e2dc45f4cbeb023604745f44beb97da04646054b7383e218840804b69823630fa5b1c5db012a026421484771ca6) (ReplayFast.packedGroup 6 0x14742794d0d8626252242ec31310b903ce68680f31f8239327e6c31312a93f06189813d10ad393609e88649a1b03cc4bac315111f0c5c4954885807601f2079c5e101e513b6642833c81e703cc7fd4159839e23ba079c5dd01e604f40ac85e5110905662f2900901e704f47ec8fdd1a1a04f423d8fc1190a113c0ac8891111e219442685850b6a1c1466986611c9a21cc17982ab09da22044ba833d061615e415a82b7083a3fac0798fcd11113216048809f05320e5c12b801d00f913b6669858507ae11642b98df309da3212726c88f0b0a0abc185844f0636357c2e188810a161474800888882b33f74686813d200e0c541bb899b130e22f4726896d199605643834e4da01a1c7c22787091c9a359c807c4e1132540362c282af0616113c18d8e4d0b86402e28e8992a0130c544c74fc1827a3f6409e8fc11fe5401e18a89989f8304f47e08315133626442478f7520093f064438891091e3f04802c4a919be359a801c5891525393615785a90616160418d84fb1c9a40062d4841d05ba133a44dc31511353fee09e8f7e9fd7124c25981d7068a33dc1cb4fdd9fba04f411381450e723b2a728c1cf1ca13b6676c83f482b31a1c34e81589fd3018412d4fdd9fba086c09e83771fb20c544438e050dca1b2c73f8fe1839e21327eec3771a1a04f410d8f7f130e264443289951c0a1b94374869f0d1a05661fd8159074d3f3e2d384ca9f2f0abc7364e4989ce212a686c13d11070d6c2f288831efd25d60be830b0af205ec20e48839c9217742f0837712ea220c7c74d0b855e0ca418549759c923e5c27b817d0bba17841bb830b05520abc4ca898f12ea123c4cc898d133616141ec8d0b1f8d25d64e189d913b634344ba4f978bc213dc7248149004e0adc1ce830b013e177418d833d1f7a3dfc7cb8f8f06ee3e5c441c3151fa2223c7fb88829f030c2c0be81489e870bcc0984e4989ee0e241c28143028a1ce46d48e491e8609540dc830b050a159a7a1cda90056399e03b82569c9336a473380a08eb725dc3ad4e338b4e13526d5cf81110d2cde04e833c9117116458344f79b5613dc4458b37029d38ae2d785e69a4b0c3451b4b5184e608e259bc025004e08e404f839c9117026c04e888a948b09f451cc17d067528863578e2a93cb0f644f1cf170b6d275e1868a4493ab0c3451749ad861a28e24bbc30d147525ce1868a2c9247178456144f789ee36ac1bb892312ee25cc4eb89ad06b629fc53c8e33150526b64eb897312ee086c1bb89d51fea26b453f8a7913c627e24ebc97312ee086c1bb89ad13ae279427c85691fdd275e54e89d70dca1c2454b84e30b6d275e7028a9692e725dc1bb897313ae29fc5408a751506178c32e8a7693af25cc2ed8a8092e726b44bb897304360ddc5108b3713ca275c7188e0515652cde54e8a971542123c71886e50d963adc4714a2184360ddc2ed8a9f13ca13e42478ab4943b0aac15f497794fa26b44b98977044e008c1bb8a9b143a28845538ac50b0a2d1c59b88109443343c5624a1d95360f644bb89d51fea3c5c51085b709c6332c50e4a219996288259bc19d1196039c07289cf868a00aa4d6c2271ffd008e011900292ef26b454d8a7d06ee25dc55385e3158525de1ec8977158926b62ed8ac2924736ac27b822704360ddc7ff85dd124626b44e78b3716a229e410d848f09f21ba435a8e290bca29da5a8c58506ee3fba5a3c0dd1a492cde541837713ca275e27c848f156d273e2f08acb15020ddc4f28e050bc20ddc4d985e5166d26ce1ec8976935b089c7ff89ad1542161410d8377152e123c63f84f8935b178454f49239b5613dc2ee8227153629f47ff85e507b20ddc4d69005168e3c5c2db84e7124526b61ec85e106ee2cec5a8897788ae3b4435886af0d3e1b1424083f7030e035c465497386b6086c1bb89cf12e626544bb8e4913ae27944d689b1136a38cc4d949d789f2123c4ed8e3113ad39264e189c9138e272c719c4e31da525de1bb85e31fc225dc4f284f9091e27347ee89d693cb0ddc7f549779386271c4e589c11da613947e74973939e086c1bb85db12ee27547fa897313ca26b44d889b313c625ba4f2c9e507b23fec80089749c233c5c2da49e59c6627624b9c9c31392271c4b989e3891e138c2c58e1093ab0f0c7a1839d0b420d2c1a683090b0126be0cb80a092ef273c2ed89d5138a26bc4f189e507b2138c7f48ff512ee162c78b85b2939f086c2ee89cf131217941bb8e4907b2401c6878e331399401e4ed8ffb891e13e47fd86e49c9317841bb89c31392272c247858509f21b943848e491185273e4e789aea00b16147f74fff86ae3ffc801c0990739400678b8cca9feb0cac7fa4fff86ae0da47fec13900553fee34f83f49ff31ad439185c0939f0ddc2f289ce89ef13dc7b74f0f8922161c7874ff58b4a17627d5c897088d228e2d084d4838b07140db84b2911708e4014839c89ef36ac10d83771f56228c27b888b1efd3f864d48fe1135d222e7e98ff31fea222c7e88e310b0a31fa7fbc5851c1338247e34ff5932a266c71886e50d3e35944c64ff39fce26627cac4dd1fc63e5438f4ee189ba3b827f8c17b019a052227bc3770bbe3f6427b83151f1e3dfc447888307b23fa47f885d91c02160c2d285a1110221cc4448cc3055612446854ff1865621cc2c58fef8b6a1c1c7f6c6af1c05))) (q (q (ReplayFast.packedGroup 6 0x11c2687c28d11bd0e9e68783a71329343e68783a7131940fe14688e28deb157c37b90530de9343e68783a7131d343e1ad8d0f074e40fc2f08996a0b30f041cc505787d2160282ac50f1cf9414e3718cd31fcd345e68b8d64a0a311647f150438bb6410a1d3d0430bb60e9a827c3db08aa341a1d3c13d13b2410c18983a71f9a25341ad894706f219742f089568ac30f242b0504d859a0c2a825c3791d9d396e72d894ea09306d42684e5b851a23922e3c6f70dea1b8c66985c10b8e15a472d50478a1e16442e0504587820e5a821c13d1a1f343c4c6835b1a1e0d7c4ca8989130e40d681a903aa083124c7e7503f93363fac4c350358d621a7c6b24e0781ba344a687ce071a1d40ce7e78f55850607e2703ce0713a108d60db82349c0f0d6c81989d9062640d47aa903f20821ac4703858b127d41061898fcd06f2330c49f894b0b162d1c21587eaa07f0c4c4a34f5586260f6462e821b1f9a251c1bc8cdb0d621acc70386e11ea90b1e15582c6a07b162c6918d649e3f041478f503b87b2336a81cc3c9206f143c2ae4e6b892639aa81ac3a7062627647e68947129a3fde1bc8ff69d670f64759503386be3432818cd0d1311283e2c58587141d40be1468e7ca05b0ad4185502b88ae2b7a814c2ab0b160b12813d0190615409622c8d08a04716142c58587143d408608782e2944335dc22a8a20a03f124428684f492e3162c2c489709397407c4e58455137d407e22c8457136d407609c8fef026a043a80dc09308e1406615a82b7005540162da8fff8b1616244fd423584e608d27f7c2af0656169468082ec9fdb143c6f94feb86f21972149c58f05253f9e248851d1cb63a5256ecadd0b693f1e22c8a849f6711846f94e7d9cfa359a7cbc51309ba15727c6c45919a93c5e23085c098bb0abc195830a98230f6478b49239822102462e46a98d621aa468340238bca008c4918023154e17740118f8d1536008c56283770b0a16d438480f29f1b04f47ec80238bc2008a445c457111522d60e881cf11693dce2d4849f0b013d9e230845716293406680830a89db15ec2bb8f66804713b40118f71868a0e6a7b3c1f509a93afe2308b0e9c9b3d440a44c7f8afa0c2a447c1cd119913b609e8ff3004613b409e888f10ca215c09e814506ee3afc2ee88891122161c63f488f862a04f40a284ed06ee223c2ee899b0b0a3afc4c98c7f98fe393275fcb9103aa3faa642c5a70b0124460e5891089db13b409e885709da04f444744ed89da008e1ac802292cb0abc193830a89db04f42768fe709da04f42ee8fd10b0a3ecc24783150e062132276c999027a17744cd814306ee3dcc4c8896d1d7e3dc464284ed061615e42be82b512ca0f0c7b34ebf9d7e264a7b8c37704363dc27b9c2af004604f42ee899b028a0f841bb875713223afc4c985a91f2e16041cb849f012600ac6fc804304b2086c7b940f38d6238a2011c02314fa17840794ef1855e167c2c040f38bba008c07983771de2179453a8a8314ee115c7f68f8d1f8d3fb61bb839907863f047e3ce2514f53e367e083c306ae0e72778c0231de22a0c54085851f193e6656e8d669f1b008c46f84e71d033a0476d4ef1804629e275fce4d09b23e32712ce4d1a6213da011c5dd0045279e1eb8b0c93bf215c44749c583a2073c459488f911e219242bc31510ad217618a885c92d70c4c4a9496583f21352011c5e1004525862168ef080471794011488392c20c4c4e2415993ce0c4c4b5402381e6008c1bb8a9b154e2b147fb8ac2804717842f280f302b2008c1a2839d07863f044d0837712ca2a7c4418aaa92cb0ddc4ef8e25152a0c4c4b28fed0e0e359c27088b49c4b3fdc4e849df931a263c7e384571fee1ad44ef872309ed220e7e384570d6a1c8c55e84f78a3a16342e0402382b213dc079802289ef13dc441402380460e6c01480271d9513de0798fff09ee01e40ea82589c130aac37f8e2493870f6424785851f8e115c35886b30d6a1b743708723055238144f48d1e82b3056407989c29a1f0c4c4ac49d98626253a4e1c3771342270c4e88313129e3fdc4ac49d1862625324e1c9911f323dd44cc49a193360e9e189895a82b303cc80c89a102b20e9c55580f306ee220c27b807904b2072455a8a9f1f8e26ce35886cb1cfd242e273890a874f0e9c2c280f306ee220c27b807904b207244d9848f1d7e23924d9c5851fde2c8a1d3c58501e60ddc44184f700f2096468781c9152e2764471415986ee0e9c5558ab5153e3f1c35886cb02b239fa1d3c9b3152a0f6455183a714c926ce2c28e09152e123c80284e711c5268680c80f306ee268444189c3139226cc4e849c38b0a03cc1bb888309ee01e412c81c91386343c4e689d91189270e4e188c313b3123c75f49a186ee26844ec89a3203627224d0d01d139a268480d89c0a03b161480e848f1c12401427388c2a03b161470489c2a0332b2c0798ab7154223c41ec9018a0370f641d3501989ce278a1d3c3f50d421b4c34586e11cfe0e9c70281c900c2086c12c50178b3a16023fcc0db0ff140560e788baa02711642e0486b862e21aa808c6c10e09356e24685871ab5403615585950ae5402e15790098b520ba2803c44f0b0140064ac831313313fee18989509fbb402c4cd46d5874e1b5425648578626215a777c34b1ddd3f065c884cf0ace3cf437c4e4d8922) (ReplayFast.packedGroup 6 0x20c42308822906b20d4851c455105d2e2e6308f071715428602080eea13f26b44cc509d833a179a84dc30d136938e60858e38a1272a7c22b8aaa92ef25dc4cd46658cca1c7a065c0c9019616027c3c0d31f0d3c6e2c28f1aa123024c04e81a8935f066c4d7498582ee0cea464c98518c208345c546359f3e125428483c309660d1402181d50c6a23241ca908f1e121d5a782c79312f31d042708786919315947664635892a12cc0ea80430a120d1431a83c312f223242f39091092a166c782858101a600aa4bcc34507860e547668279054a023405e802b018e232a31ac4950a120f0c7cf85e512f207540eb90930c6a0d141ca909b0b523c14847509b8bca0d141e1909107294266027809506760b8a84bc2fb20412c762c38b1ca12701e4766838d04f20a94047819f1dc925e612c825500de09e415246359f3e0cdc2f285e3092a14241e1815109d607540eb82f3068a0e5484986350a8207e484b89791a4a26b4274909492f3265c4bc8998a12f08ec6398c87194632540d9826d04a62f6c305c60b173523261e1857707de00ac04b8f050aa118d624a8509078608ec7cf85e303aa075c1a2839505e617942759093096a15040fc88c90c6a261484ac30d11a526161058215170118d66398c871736082431a48c985e60cdc4cc9095119225e627488bc919326144f588c912f20c741058c68a12b0cdc651899b12da0c744be50938bca0f0c848c551012e423e09d802a9f3f04f47cf84950456141428483c31ded3e7e24a822b0a12141403c83691d9a0e2c12c82790aca0754152808d1ff93a1e1ed84469b2b17542c042a184e60a8211fc1590bca08fa4adcf9f1c8d08fe8308e87047e3654247895b1256161438188b2a11b0c6c723508b86ee0eaa11fcd95134208fc1898996a11316142c48b1ea10f136427189dc886310c417d5085849639ca4d9c9b319b52c6e2c68b1aa1070bec171507b8122023c19e507585f60ba2832c48f09e534162308d0496170f641eb8b0aa06b09dc19e4fcd8bca05627cfc9e920e53cee27388ec9e730f641eb8a849a0b0f6c6824e879d0e40021bdc58f06f6170278dc58f0b22284a759c60700d53a1e2f1815891730c4c45c4d638b1e11841ed8d630b8138ee049847895d70f641ed8aea9b2b177c0ac4897912e336a0acc15920c927462798897088924562d38f3a8d57127479c45c788c241ea0acc15913b11036273891486f71aac206415982b23f341bd415986f6171c0ac848f0b0a1c0c447c313116505660ac842106f6223c2e383131c16252a11fc50f047d270e1ec907a92af02d46ca437b932a255c210888f0b8e0dec0ac45218b0a3a1a1bdc4571f3e16144c487550eb2270c81a837b13a21b1438e847f0902347c2e08169016a14846ca49d1931225c61ec8e3a92af223c2e38e0b131524ee78d84aa9177098c05b8d2c911f223c09e89d0911f04f44c642438656169468041598b8e090c0ac888f11763acc66f488f92760c4c4478cde9277139c18988cc9177139c45d4939822a0be2494c2ab0b221b721d3c3e9093a3212121c243074e25441d3824306262642221cd6d079d090e4b8813d2062171c12190830b4624a42d18955129a41d41ec8c5d0436110c38385b70bba24c62718956925324c449c83d9210a24a462e821b08861c1c2db84e30bba24ea842c48f0b16332c38386ff05520c2c10d8442a1070cac495907592aa253449f848f07b23822121d0310b8e25c483a8242847f138c11f4243862604f483c83d90b4626541218c5d0436110c38385b72103138c83f4243932a04f483c83d90b4625b42c5907f09c616c474287070486110a83ac3130b8e0cac83a907f8bba265a83ac96d0b1626542718e85039a22f278dc6d31e3508fe11f86f70d9e1b8c75d824320e5337e66f85b688871abc371844320e64076229850b0bb13a9e12f8ea69c13162c704497193b204f481885c70bba25c27f7c707200925c64b8832b0b4a40747f781291a0125c64b88313129625544ab858909c641d415e8e8492e3265c4b8898b131a138c1eb84550b6241ee38386af0885171e2e3900099bf337c75d50758b6a1c1c34e8e4f07ee0f64542504792c60c4c4e64d01855e34047ab50158b1e0f6c2308d630b8927664ec898e8b8f171c4ec85c7131d3e2e15585970db9196e272865a9d67405449e45c7874e3fec2f0907120f610b483a907b027a171c3f5894d1256108c4a480dd1a261a6c3568eb28b8f41fc09e907b20ea41e422b8f8b0a1e411c189896d055e171c11f84e5062622f2823c457208e1c743578eb2a0ff0c4c4ca4f8b884640c211fc48f0abe08fc1248f8b20e541f62478eb70fcd41ee2f0813d20ea41ec838d071132d41ee7e3907d1296253483d8954a0fb3f1c83c83131316265483dc58f1aee143c7fc507986262632361c6c3090141de22b84591615257622b895c9043115c22c88209f8f115c7e350758bb62682839c48f09e91f4e0e687d2a0e30c4c4ab506f89221654286906d83ce130a835c3c108e141a67019067912e13ca832c3a71ff50e8e1bc83a29ff73fec4c8506393a22632830cfcd13291aa61ed84550d5235da720ce410d65417e01c80ee9deb0a0c77a505d80860762762c3d71d89416e2048df0a087024c23b43a7827a0e9a66bccd70b69382e2c48e0a874f410c1d35053878a)) (q (ReplayFast.packedGroup 6 0x245e5a0891d1232137448b491d89b2138c48e4b4189c2139c2748b4096872d345a484df16852d3626d84e516992f361048bcc985300cc6144d07842a0162664c03300a932e60ff81fb05aa349a621c02f00c930fe67a8df698773aa41194c338782113477b4c29841e014a613c343076e0dc260fc02f00a930560bf8146981b06f413d81f8980f0334866471b801e005438d4bf7955a205c0c5889097d709e46ce8ce6973f0efc1da847e8a5f0efc29745198092012c164445d8a3211742e04b87850607fa5b4c69d1e012d8e2c38d96917702bc60680568be717cc56c47a59d5e17123d1c3c107291e2e24d84cc8eff0ecc0b888ba8ef71b7c39044c1872611421dcc50f0b0a12446b3833919aa40bc383870d02e21b8c36f85f109ea130402682ff07711dae24786d30dc241cc25547658086273a3aec6c50e3a11fc2ab85c08ea7013c066802a8e9312fc25c8ca88e7309847a447378d9e1a7425783f9857a0fe2117c22f04460562397c0471b251cae1db834306dd1ca60668f6a8df705bc6e045ef89fe3dda1eec4950a090f2e2ed82f6813302bc02b409598763c22022c757008a17bc3ba877f012a02643cb8cd108b22c342858728813301142f78775079616bc17d409587ba01142f78775079616bc17d83cb0132025423b877f022a04b4097879708b24414028804f08b22c343958c1518662e1c37d8bf68e57013c25f8b9f188630a460386fb815a1bec0188f448e5316247868051086a1d243d284d50926122c38187a287bb0b0402285ef0eea0f2c2d782f28797026404a847707ba1d7c3bf8cd10e0a334c3cb805108b20f2c6af43dd812e014402783dd21311c9624d8e1e8bdf1dd43c9877f16c611643cb44bd8b1e17bc6af43dd855e0ba21e5d10318e10116022877f0f262d8c2cc859d0f2e11643ba4045803e005c2d783cb0e5e01143ba85ab08420bd40778cb8808b01143bf845507ba1dea1e5c04507960f763ab8739061a04f43b243cb8efe1dec22a8728808b1dfc2c18575008a16d438387050e1e1abc66986c90e560f7416085a90b4a1d5c39287870f2e13dc2908b0d0f16142c13885230a060ddc661877b071a1dac23f8481079605a4045866b22110f7639583dd0efe160c25e84350ee112f62d785b50e0e1a740278e4f1ac2035c25e472b87ba1ca62158774897b061c7a143dd8b5e0254028801f07ba148418d84bd0b56425a25ec4bd0e5e023404a81a90b5e007c00b82f517d603bc2108774897b1cbc1ee85bd011a02540d485af0132013c2008477097a0bd46118b69173112f620083dd012a16bc028801f0a420c6c84b43dd87ba1e5c2d1877487bb0f742d2879687bb1ca43cb808d012a06a439785a10b0616bc2da87050d4e1984383865705ea013c00f8017183e2fac06b80eb0eae12f418685d307ba04f43ae43dd855603e468382bf184e0b245b383dd040a0ef40d78cc88e5310040468095035216bc04c804f08e21e5c2d085a505ea12f43a98c2301f21ca225ec051009e308c6538c71173230fc202811b0e6e12f43955109861a0c82704c3770a052e8e27f8396973f2e7c25f8ba2897b12f47045107855a0b12205c3d7081544162858b0ca207013c1618c22a203115c4e150ff89c63f9473dce7b0b6543f620486f2a1f70abc70d5073a0e6072410d8254a1f33c3468d4fdf891a1c7438f87210d9e1b442f88fde9bd7387c1158c7e8773144c2c38ecf092213d47cb8e7d0772130c0d98deaa05f13a48174deb816e3a9a6d9c56504b530d61d88c34852f099414b4d4d809235326cfc0491b3d332625f8cc91b651bce08d8c3519f21bcc00980031bd543de36784aea1eb09e474750f388ae3462878c0910126153a877c10905d143b663b90aea1d70b442c050e98a723f3a873c071075543962be857505cd2c6e2c28b1aa1c713242c050e1830a0cea86fc5a909a1437624c81d50965436e0e282389f4702447d1505782e6053a7b3c163018e39d2572cf6715ca2ca25f7c49909652d3e2d59056963b2d3c58e49ab935635944e04be984b2096c14c823896e32fa45b88bef16c1436629885049f7f169c7df50d782ee42b40d450d5992e159a869cc771dbd43461868a2a9dbf0f9c76f50c9813e4322867c27304f21412866c17b021d429e24a84b30086429a865d0ad1ba94326049829ca18f06e482e50c582f603340864dfb804a37ea861c6ad1c5103fe06180fea18309f411c434b86960e5285fc2e905ca06040874635892a18d271dc08f1c752c6e5a78b1aa17b0b9409482eca17704146908e3721730a040fd50b7850a154a175c2eb05c52bbe2288397027633da4f3caeb13ce2bba854c5a918ee1602783d0a9119d2e2e5c58b7b1e0e312285ac2e9216703442c050b19aca243a856c091011e0cea207c40f215942be2d58fbea15b104c67a50a7892a14246be84b298ef0ac463b4417882e10442c04c978122024c2a94b8ba14e2e2a31ac6350a0931de159802a973b325c5ce820918ed42ae1868a4ea1530c744694f2d850607ea66bc58519ad2c362c28f2c95cb1164586483195ca20c27eecfdd1329193e6118c7119262e64650864f187d429e1078203170142965cd8c95041231ca84dc5ab07d60acc2c05095a12a22f20cbc163032e053a690c5ab1a412bb684d8a4695cf01e41d5483195ce118457648219042) (ReplayFast.packedGroup 6 0x44d6312867b226544a65d3912902e62ea2899c40906e544c60078baf06ea12d4756512996a605fc5de9129176d44be606805d175d44a6056840907761bcc5dd4de3858207e26d0c0b10e5d332612f8bb104d636825e6c18102252d26160804d076202c45e685f90bfa19cc6a18b4902522e9c0f68bad059a3ab45da9129175d07b610684bb03d92f3605881151a0e01646648bb1041a2eac5d681b50df20b4c5e68ba6969304541d88b53016212d402686f11b320dcc007800700262ee402a85f90c0618746a18699169204a45d3840922562ef407d860f1bc60f441cf8c329bc7155c5e08d7b176a378c1348bad225b30345d74b49858244ac5d382d3059e2eb45da820d169144ae08a80fd02ce04bc5d44bcd816209d4028811507620b0416682d5059607ec5da84b502da2f345d58cc90bf219cc30e86f1002603f25e6c16d1cde010c0ec80c1049a2f345d7512982da4452893c115180d4496876821317562ecc16986f8a24702f430f5121896a2eec13d8baf00ba09d45d882831782012412e809f013602dc1da85590c3219bc294852d09de16f42df8bb9177a113423c401182da01241618b731ab2355431b801103e12dce005800d16e5362e20084b5176e01346c54fad8ab23eb26f8cba70e270b745da426b96a62efc05180330426015c2fc860104d6194c5d8825f047a0a542ad8bba84d72eec89080bd17522eec051808f0c3a19cc01984b500ba2edc6f886f10802004c389808704d209ac5da8bc1098e13248918ba70236102407e8bbd058235ea891c2dd022642ce06790b28e27011c389860f174e05a45da82dd1cc136fe8908bba9b432eec8908bb7017a2ea45a9811b02ce01740238bbb0146024c04786f3081233242008bbd0bf2180c2fe860f0d3244541358bb5178236fc2eb85551b4211da890c3b1176d447e0868ba69aaf097c11e8d57043943d6200840921e944260b58ba922122d4a88ec6731e2a33145db84b506e533a61d98ce89a8f2ecc6a38baaa23712ec5df51198aaa0a7a88bc16904c6183a88ac05d04d23562889cbb305a62eb2737cd531cdd44465d9910f85a62e9a885c183021d44260268bb1016e083c01980570bf219cc6a19109175a09840d7871703d22f0416083c507862ef45dc8e9f0e5605bc2008e61174d44265d880b7041e00cc02b86010ca617e43399109096a442c5e083c507862ef45dc872b080210245d3910d824e301a885cbb1041e02dc13285591d5a0a5411e8baea21336645dc83c30ca22f02883ce7916a6083c881c03321d943d60898ba682ef09dc0bb8dd0a1db02c402b50d9816e156c1e950cd85a62eca325c26b043e192c29450a5981a3c561668bb29cc7017478a4de59cbe2eba394c20b177d1c5e05b826f04122d0232ac5d71d45088602c8b52833f0e7c1108bb502da2e9c394819f0b9a3cda110c3c10102021c0b285d71b7e42dc19d855509d613fc17e83d1175e08843484651852e2efa326cead175d0a5e3268297042a2d4a326c4b704ca156405b83b10ca2193432a86750cfa1a6473183731bca14b438b83d306820d0c22c84eb073e2ee48228bbca13304a45d950979af62f02806c06f02c53cfe4a0830f12f93ac6500831d1461207e21582fa8f9f1f3c40f4c4798ee38da617c3db20cd2506189830d12812fe653a8a5f1b2629ca5f9cf3f0ffd2f4e01481c109660db25e6c05d20192f1e00d807c96fb02947584b7980460f1a3c5c5310f152dd66a78d9f16db004c1b74b5b840e316c63982051735081e5ad820d040e2dea5adcc4904262e025abc17d06152d565ad8b6d16ae082c5aa4b6d841a08545e34b5b97a62f345ad48c9919242923fccc2f16da2dd23e7c7cf0ff221c25afcb5f0fb12d960e48f3496bf23940c5884c96bb2d7c5ae8b6504122fe25bbc0d3028d2d765f9820b16b908465be8211188e2ddc5be8211188e2de25bfc8bd138a239a108cb7d0422084c1038b7e96ef082c5bb507387be3212836c3c90905419e1bc9067088140361348d4c97e7083410a8bf29f5715e42be84ca9b9b37342834f8b9872046c60e4c47841a08541098c469e9715e47a54f838a1e40ba15cc029004e0ae27b5c3db06f23e2c37284f2982b009c1f68c1508a13d9613b817d01413b4e1d583771da527364b18227204d258e0a2802a8ffb1254013822b1c3e371c1e1814507291fc61158f3504b202ec03e47c58fe21ff406f87c4926706d47da4911889a1ada462c8c5139a073449948b5916a24444b14dad9b5a1caa5b1c2bd16c53d26246900c99c705b407f4aff836e1d9257ccaf91606135c57f4af389ba138c5794afd95ee136457e48358176058a410c821106a20e24e8c9d106f2338c2b68faa93a30de44e84f45893614127a1c59520d93c266398c250586328a75ac49b0a7a14123b5c2870ed53abe71f8f8298cf43b40154b89878a43d22fac31d0b1613845c485f51acd31462d0853d0999312e1f3834a9713079c8834b7d98962e245be4c4b989608241028c509897312c1078c669cf710bc1b6419388fa064a6e0c047015e097c045403784c600da452c4e31149365e22b8df29b270f6c75a4d618936436256fc4d70a26163456f4b4d8a6237b25a4c26d03dd2d0e55f8a33063a280a5a0c3bd1ec924960528056923b09fc11c491b922e2d0c48d892509ae247a48cce7b0ac5)))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c5dd401181f609ec5d68bb7019a2e9c041826b03c22f0425f8011176a09dc5d886511775078607d827b175a03345d3808301820a1413f8bb5175e05b41618dae81f709ac5db80cd174e100413d8bad06ea2ef4060801f03c2059c0b680fb17522ed4243865516a618945e08bb9097e0d0c0f28bbb0e2e1bc45d886771d1e33e4848912b176507962438091013e1adc09d8efe83c309ec5d68bb703e22ed40f0827704fa0a145d88baf178201740d984bf0e5217a20f0c40103c208e40f78bc083c303345d3827b175a078416081f1176a2edc1ba8bbd0092020c89486190c2219bc3218325070207943948bb11af62f0472f8335067a2ebc17e85bd043a14b411d9118870309ec5d680831cc50c9616084bf212d07865db840104f607845d641f1976e03345d3840104f62eb416181e183c20c945e08239223603345d380830092356431b867504f62eb40f88bb6864b078413d8bad176e03345d38049010612fc6e481ef976e09ec5d684bf0a160dd45de8027003e44a402e805f0f122ebc5dc83c1089a0e740508e3b0a02228a0f0c27b175a0dd45de8bb7004e44a404f81e100ba017c5d78bb904fe11341ce8bc108f2140425f88a30f1107860f08bb104f62eb40668ba70092020c6ac863703de2f0413f8baf0e521c520f7cbb7010612fc39481ee83c309ec5d68bb7019a2e9c024808304f209cc5e08baf097e01740f08eea84f717ac192827b175e01740418275176244ec0668ba705022ed40b68d8b22410c961ba8bbd0bd609ec5d78283178201740418275176244ec0668ba700920a045da816d0c321a0c1c0860f0c52185c336809f018200948948613175233ec0b6840108e211e423d85bd032a03e41924381976e10fc22683811771184e2f5827b175e01740418275176244ec0668ba700920a045da816d0c321a0c1418bc1013e0dd45de8bb70c26100424386250d6e2ee421f83808c2717ac13a8bb1227603345d38281176a05b413d8baf00ba020c060802519f517ae2f58bb7019a2e9c06080250e0212d41b9867719f207e41608ee7227117ae5dd8375177a2edc0668ba701060094200861301ee2d4c08d8ba9090e18945dc89390bd5184e5a980cd174e10045dd826b0106030401286210c2605b45da802521c519561e286548c4b0f04488462186ea2ef4013912900be00045dc8055078211341ca860308e20e7c34c847b079d0dd60128621175a1c6c1408de30c422eb438d8281019a2e9c0b78bb70812035406980830182009437d86250cf609ac6aa805d00be003c5d78bb906ea0c1c25a8f790402140416f8580927312d40fd471b976a2edc06080cd174e1c6c37d86250cf635443108bad02de1024024808304d6355488a91308e3718845d682c1019a2e9c0b7845301aa00940fe81f91e3a4482310c0cd174e1c6c161862117691c6e5db9135178212fc0668ba702de102404180c104d62dcc6aa46218e362ec45db9135178212fc31080cd174e020c060912905822ecc72f833d175e176c02e826b02de102449c8d4e8c432edc0668ba7018209cc13b8baf176a0b0c31086faa26b1c6c5d880cd174e05bc5db840901060304894827904d608e46a78d55226a045416082c317522ed405e83350272068a11cc027004a017402f8baf04722ee289ac26b019a2e9c0b78bb70812020c0608d4f02362d4a38dc71b16a537fe27f891c8e3744ec0668ba702de2edc20480830412446c38d4239878613fc11c814507391c6e6ff871b06e9372630b86191a6619ec0f8cdc903e1438e78a81f8a15f17e402c4e639cc63792749c307175d389e08d8ba89b4f082404c800503d118863108eea99f7355416081fc96832d045a9433f841a2d4a135d13f1775020e12e8025010607e419f8bc1176e09ac0418089018244a416082b319f612d4263853d0a7e0f2c85780d107de2e9c23c8bbd226a1bea67dc08304ba1c0601281fa867f020c12e802503f209c45da8f15010509ae041825d004a07e4041826b178209c489c41018e020402135c08304ba0304012826b078a0f0c5db8bbd17720cfc10082c1019a2e9c20486fb0e0333ec395433f8106009c00c801f067e406406a83ca867f09ac2a384b507862ee41e28bbd176e020c12e80c1004a44a411c8baf04d22ed419f8da70582152e3808ba684d7020c12e801f004a44a4050854b04722ebc1348bb503f609ac6a3454b84ba007c04180270032009480c80d503f60f2e26390e281072eb41368267176a2ebc1838bad04c22ec4894825d0a962d4c1368bb5003e3a4c5d48bbb04ce2ebc1378bc10112020c0128239066a389c15985d707962ef40688ba721fa2eda2a5cbad04da2ed412e91290a960cec1338baf04da0c1c5da454b84de2f041338baf04da2ed412e80250a860c1c11c43cb8baa13f42c042cf859e09741e5854aa29705ac674514989de2eba276c2b109da3dca8a1c16d0bfa012489f9115175e17e4339800b0026183c1368bad16a6450c756464d82da012489f811b228a451c2fc85fd0ce6187407e8013176e0ec43789115096a19328a3d13f00a945160b68007000600cc07e8bab0c4a3aac33d9143896a1bc45db4099841202628a0c115035134ae02e823d1a55367e6cf836ea27f02c45a9513d8de62d4a754cea9047144ee0578b52a25305ec89451399e2a2ed289bc3bb2265) (ReplayFast.packedGroup 6 0xb0419d87151d25088600f80a3044107be0f681ef003d0c9600a8ba7003e028c5a9805d010a2ebc7918622860307b404c8015174e007c0518b53017a2ea40b3862305820b5402e8de485ab00545d3801f017a2ea40b381ef81462d4c023860f215d07b619f8bbe813300545d3801f01462d4c5da816d03da2ec405e8ba9023602640f78bac813307b45d88099176a09ee5a986f9175600cc00f8015174e02f45d4811b177605b40518047181a2ebc88a85fd228d07b600f80a316a6011c00a8ba7176a05b40f68d590c6e183c2fc827b175a0b0c6d3427b81322d4c13d803317560b3e0da801f012207e213dc099002a2e9c5da816d16a6011c00f80a303da183c2fc80911eb20b3c5d541ed803e0234008805d00be2ebc5dc81ed15fe2eaa0f6c099002a2e9c5da8b53041e07b45d682c30e7907b68978099976a02645d6827b1776004402e8baf037a017c5dc801f011a1d945d5800b00020b0400a8ba703da2ec405f82cf0bf218747738401176e1bec5de82d3890e1892167cb53041e015e00f80a300ad0a5e07e8d39185109ee5dd8015174e05b45a9801f0146023400881ed17622ecc16582d504722eac019820f0e5d08e60da8e6e83db007c5a980bd03d9026600a8ba7176a05b400f80a316a602640f7c2cf09a502661608015174e2ed40b6801f01462d4c08d8ba9017a2ec41048bb7047200040068d37013107ae23e8468802b005414b8bac802b2edc00a8673177607ac20083b122360dca00ac01f002a07ac5a9827b175a07bc2d384111a4e35a4889827b8bf22d4c13d82cf841a2efa13dc01f002a02f45d48bbb03d610040518b53082a2edc5de83b102d6016414a811504da2ecc1678bb4802b2edc0f5840104f617e43398bb1052e2eb41308b53003e08246a18011177602fc1d8836f002a07a41608db9176509ee008912904f64264086427b97620a5c5d681eb08020b0413d826116a6082400f83bb052a05ac5d48e7921da369c0038ddf0c790a5600f80a316a6011c14a8bba852f00448949099219a043214acdc5000243b20f5c011225207aa00fc01f176d08760b38ba883d7426408740f585820044894811501ea447a080c115002244a420080f70439007e5dd801f02022eb41308b53041244ec1d8911b03d508e6023860f1ab21cbc6e285f90c6e001402c80f903d108760878ba6820304041418bc1003e2eec3288bb682032eec028801f16a644a45df821501420a545db8297178208e41e283c304022ef45dc82c1043a444420481010e56000c1ba4295977e2edc25a83ad16a6007c2ad913b22520a5c5e083c507862ef45dc8d990cea19ec349860321b218ec683847b22822ea211ec25f0479007e5d8801f177d09ce277864a84d709cc5fe41f1981a1be412c41ed83ca2ea20e9c205035e00cc87681d30c62180200fcb53002244a400f84b5052a07b45d681f11d5609ac5d58033176e12dc5e0805707860f142fc8bb9177a19cc3958bb30812443c87a41ed803e12ec5db401f96a607b40288bad041a1d2c5a981ed00a22eb4106801f0602013c5d3809716a644a41698726860316a40288f4b009e0ba45db8b5316922eea00fc1ed003e025c894833d0bba0a9200fcb5300a22eb41068bb704d62ed4136801f03d507b65a9801103da08341098bad17562ecc37c81b505aa0b2c73741ed83da0c04267830103da44a46d18bb71f562eec008913f064a2eac37c81b50b5239ba1bac67b0c0643b2180cb5306022eb40f88eab175609ac1928bb6866b349c0fd432596a600cc1d6801122521c4402b8bb90bf20f043398bbd06e644cc88890f4860307b45e08b5304de09ac5db83bd03d507b65a9912904f22eec050913f075a0f0c1e28bb717722ef46cc805f0cf219d469981ed052a1c440198bab1d562eb474d8633176a2ebc1838e8a852b2d4c1068213175a3aac5d541eda2522eec5a983c317722edc6cc867b0c0619e4699867500be0f145de83ad227e09e42a381ed175a132414a912500aa2e9c08a82d39ba2389a14acb530022000c0198bab0df206d473782c105b6152a0f6cb5322523a6c0f68f13176908f611e829484f710545de4239850e2f041e18bb9078a2ef41a1805f035a013489f83ad002244a40f181b5037a2eac5d7825f047a442469586171ab23a9c2ad86490cea39941b7837109e243d42038403081234bc5d383010e2508760b781711be107c68948da303df3d4c05e8ba9177607965d982c105a60b345d3864d1769049e093810e83c310fc0a7419f84ea438a07dc25b1cb9020e0b58e9e80232edc008801f87622eea008cbbb002207945d4401183de00440f08bc104720dd45de826b01f609ec5d68bb7019a2e9c0248083003e2e245a98bb11b8a067c33c867b1a66180c6d380f500b1067e5db827b175a007c0f08bc106ea2ef45c48bb103de2d4c39c84b5019a2e9c041804901f6004413582391b8a44a41e280a1004e1cac1b78bb9002a11340cf839483df07845e0827b175a0dd45de801f03ca2ea45c48b5304122ec20f2c26b01f62edc066913d174d078613580fb176e03345d38bbb03c244f45d441e183ca00441ba8bbd003e07845d880fb04f62eb40418bb7097e3a3c05e8b53078243241528ea1040a2ee42aa867917561af412691490a5107965db827b175a09ac0418b4083c32edc13d8bad16a6)) (q (ReplayFast.packedGroup 6 0x15641e942d58d3a0b525e6c0fd0786387a5b2c03b03bd06861438b64817f068405f4bc18366099c10f4bbf894608a42824ba38456095a5bbc3c31745020e1d780b5010636224e9c17d060a2dda4dcc9d308c226e25decebf16712eee7708e0f203d0126024804b182d1fde07c88688e9332dc3a48c728f9b0b343e680df0fed2ee61da8fac976f31dc8754bb5853e32425d9c05d04be35625d8c22b07b92ebe2bc857d09992eb611481c697570e346f64ba98792158a2f6c0ab0bd92e9e1e18394971308942834b73a1ba3b2a5a9c84d09d22232140c21d05021c025a4cc770b56351462345ed87420ebc2f647cf8f9e2fb25a0c57d0c212cfe53d851d14f909b6136826918bd2cce7588ab6966315e42bf8ea8964f033c5e6497f863a357a43ec87d12fe0c44434487d862a0c3443e4b258bba288a50ac58b0b0a285258fcf1b0b2e289258ecae5166518f62c6863c9637163c809438987123052584c05d1b812bfe0578d069273082474e4925876e34d2488c23b1e7d049e0ba81269133126c6284897814a307a437c02f124917be1e185ee8ef716f458d47398b5e1ce2269c15b09a51d2e15990b48e7b163c68247398b0a2c72394c2b11ee51c9e05c8df88e3702e47974221889a088238bc24118851c56024816d0c2d1c4e2268cf28e2309fc27f8e168e0315dc7a346fb8a723f02379c28103fd1b1e7dd85b68d870c247339018855b03e415646b78d8e3342141cf0317220a0c7ac44bd80de02fa156c31d055a12f2341cead0615153e2498f030a9e132a33cc2af0b01153e141854e8cdf07d40e346558a263f7c7f14651855a34422a7c3c50a9d19367b3825a8c8712347a142018402331418546419f162e4a175c2eb021918f6248851d098518de0b58f308c6714f46f646318a12140c13f85508c4b124c6424623817a06a2310c5131f261dec261461389be41ba308c2e705d20a0419a45eb9862304c08d8b8084030a0410044f386f2225c27945e98392356a2b4c48b0ad23b0428245d19b06076a2e3cdb70a1117061d886f28ad7059c0c8454b85660ac4765454781b2037443f453584561ff47cf8f808a53185485b830a89e3031c0a444d3818e05cc0a444c988ae1b0a234c50904b210361e18ef8880f2b9459f4403894603d21bdc4e30671045e2c7901306f6395c391811719750e06115825886eb0f242ae434d869a0e6a19fc6cf0cae3b742554325969a3bf46b043018a621c92178c5351b950b7e2ef858515410b562b583f685a33ea41d542cf804e007407542cd859a036c06e886e859b226406c89b0854f0f0474642959842300408c8b9684f7115458f423d961211645924239964e41dc598422182fe41aa10ec5770afe0b9a0f7cf2d0a0907b61bc82a7088907a6028823883cb0f6c2e341bd84623b2a0d8c37715cd06be7a282550a163b220cfc40d167104060c2847681fb08ac28440fb85a2172c19e40f5871a142204ccae50b8102262be857505c902161d981710c1d015e1428e9080a704540768b70803f1fec40b831d0ffd005605a8dd6802300f44e7400d8a9215441e18508801702b487e4005870e37b2001c00b058200345d68015174e000c00f80050df22eac664912c800b001405f801e801700345d680050006007c008800b1762097c1318baf00a62ed2005c00d175a000c00a8ba7003e002c5da8057175e33245d581b5033d015e0058bb5001a42945d64053837a00ca005c01f177600345d6800b002a2e9c5a980051752046c0018089010e028c8a280530bf2450c78540339d2e403472e400d800a000c1368bb504ce2ebc00881631d2d002e00581ed1759002e0028ba9000602245a9800b176a098c5d88bbb03ca09ea002c003003e02f45d88263176a097c5d78265178209845d68089002a2e9c5db80050bf2447420084090caa2ef2002c01f017a2ec40018263176a09845d691071a8d000e6df8099000a2eb4001800b9e2a2d4c66c8bab04262efa001c005175a0264001811517660b341784003802a2e9c001821d0006088430086530bf2190400a8ba702de2ef404c8005175a002c16a8bb1003e39e400682d705be00cc5d58057175e06f407d4057803e028c732823d09d615542ac8e69178100ce00f808d002208e2006c01f044217e43208099000a2eb400582d5176202448948e5f175e351c0d88d56800702640028bad001600545d3801f01462d4c0238d29000600cc6a68bab05820b3a005c015174e007c051809116a644a402e80850002002c5d78053060e17e430e8dbd01f900168948005175606bc00f8091013207b402b85f91a8607a4160800d0c820c045d88d571bc900360028bab035e07b402b85f91a8607a404c801f01462d4c02380f5001a183a02bc00517562d4c01981ed00ad00160f6801f011a00440f783250bf2001431e86370cf6040402e805f175e2bfc5dc410196a6007c00a8ba702362ea473c80a3008e35640808bb71b8643b2002c1ed003e00545d38b5303de046c5d48e79064a17e400281e901ea03e414a8bb6800b2d4c00290ec864b02645a98015174e07bc0f6801f0146011c6a1800d0c1e03d40b78715177a2ebc18385d12159003602e800d175e3c8c0f441ef86022ec40f68099002a2e9c00f809116a644a419281ef02de059c5de8ba91cf208842fc8d43176e1c5c5e08d7b0bae) (ReplayFast.packedGroup 6 0x3626273890296f3116454a47cf8b6a1c1c34e8ad91efd08466bd85dd16f2084418d8d7b1b121f3c2b34d8982fa35c2108cd7b042236242b28bae9b13060c2d490bc842335ec2d4878b16f2159c29d8d890e523aa4108495d934224444ec895d16192de66bd85dd1b922de26e5ccd71fad37260c1831b085636f4267850b0b6a335c38389091b531a746d3cad91b4724042738afa9a0332ec6d489de96f316a415790bd03051f3e2858d0084232d940ed821109db250445e446b906237ca103c9a112822444830898713b226347fb892c830716a46bd85af1b46081c0c185390ace13b4265849d0bba10f420a846b013e432484883c1013a114c2d782fb21ca0c6c870852116f233dc6c78ae70f9d2de600c8307029201d47b382588307368c2d7843d040e114c6bd8183055e3eac2ee850b161a25da0c1c183040e368c2d48b790996369c2d485af05f60b9c7a083e70795369e20c83ca96f3081c0c181f71af6131c2b384150936114c6d185a90b5e0bec173831b0a42177466290e11b521f3e076805317ee1f3a0c1c2071b4635ec2d78b790306177408041838bba11dc0c1908296f316a42d78f4b082a41d2208c0731dd1081e6d185af040e10f216ec32706520282103cd7b1b4616a47de82dd040e43a429c8efb2122159c24f8da70d5643246f380751ece2fa2103c5a9040e104416dc57f05b61072208c2071af6368c16e8b790b5e0bec0fb85dd0796104451c8e3699d305c4026805d04d233a2680ccd712ed2de610381f71af63ef42d48fcf0af6369c71c85672246369465d90a102c6277a103cd7b1f7a17747a5820685bb16a416e85391df62de216ec2af1f7a17742d485af05f6081c0fa8d010a62131c6e482dd065210741f38479007a07a40a481591b52096a6e4c2af1b8b38dc20883ca9a0316a47e7857b0936369c71c82dd0ace32ec68042078b5e0bec2d484cf21be0b9428586ab0636335c021820711e136f62c28dbc90f721ec6df4dc391c2139c5444dc191e2139c55b4dbf917a139c4c84dbd8b12242658c84e7121136e60bf84769b6f308408d8b969b5f0abc5aa4b6584aa2d9412b4da9865232ec0ac4da78af610726d1c5e51af5367e29c84ce982f138c60b4d7b9af6138c2d78c169b173fc41764d898af6437a6c1c2af180e0bb26bdcd7b15651d7622c8e4f0d3a1d726bdc4e911cd35b60db8c429abf0c544c84d57818a0ba26aac74b217d354622c8b0c922b0fa448a4d4f863615a26a6c53f0a8202826a3c3db1bb9351612b8cf516c9350e07c8c2499430f6c7a44c1d983a2e4c6508c9f17fe326c018905a99df02446774d398b4214f42ec4c1b9836303c1078b66832f01e40cb4d378302107269ac25504b234ce05d82a4802f005c7b14c47802e311a621c017188511e600b8478976f005c5db4b49802e2d225b9c01716e51b0e00b86c28b8f005c2e341bd802e06f22a5c0170a950a9e00b82a68d57005c3554915802e2452178c01705e1004600b80109a5f005c7374765802e1d9202bc01700ad34ae00b8f64939b005c4e64d29802e42a24b1c01712c5344600b8e229a0f005c7e24d05802e409a67dc017211d26be00b89ae99e7005c7fe4cf1802e434a63bc01718ed333600b9018939f005c4e74cc7802e3b2a662c0171d1d32ee00b8da898ff005c6fe4199802e0662622c01719e1028600b80a08057005c0154c0b802e331a5b7c01719992d5660382e692f31dc470f486b89c61b1a3cbc56d09511e4e0e784db18151e3e03c82588ed717c43b5855e8f0f0de4722406d802e0514716838d060e171c2838cf100da0eaa3bac22b18fe03f2260c017188613040154771802e36da3afc53d0e491d5e00c807504b200fc14bd05702c502be05782968e830c1c0a54385802e01e412c805105320a6c4658f9115ce0e1c1e083850e82008c5f44741804a089c82b46a5817a3e1204bc0c5021d0256859810e811b1a9450e40818ff2054c5aa405180f2096a027c08100a901160b5819080430ffc8504017802e011404b808d00a21d0415288c8802f013c3c3809516de1e5c43580170042077c1af8e530ee243e43ba4095808a01445ad8740809f12d443585af1e0a011402780510e91013e435804f008a014404a831b05c61e3c3af40958a161e4c3af89790eae025443583390f2d25e625a897910d51e4e435878f808a01447638740808b1e4c3c785e10eae01143cb809505e51e4e3a08cbb0f2613a46628c45199310d417d4c458f261dd42c485b30e0e1a746224cc5903e32ee02285db0f2d314669d857b1c59311656c8770985716bc21e4045985601143ba8c3b8852207a615c5e308720bea022c5bd08020112435c5e10f25217642e886b126930262c0830918752f9e2be85790afe134477a8faa96eb3ab47ab49cb81b6393a4e0c499036a12ca462c3a10ddd002e6598ca9077632a46208caf184a002c5cd48b5916a23124dcc9cb137227025a2cc2b188a2f9c6f78c0890b30c5442c4b2b96ea003c6cf444b88960f041a54af78a063142041c47d01050ef61de83728a5b0ed413285590a592b5e5a28b2b15ee40ec56b4a158b122852633c3af07420f3c6b6806888f32d3c633447188f211c2642c5891d0931467bc8256988f1604621c3ef07da00aa614ceb30d2111e62ef8478983f43e44f54c1795663cec5634c15876a))) (q (q (ReplayFast.packedGroup 6 0x16bc016895d097a052c2a585ab05f61adc0848b730ead12f61fd814b12ba00b41ad84f7092a0d8c25e8f9f214e35f4282813d0e4f14cc77b44bd8e4e2dcc31a8e8b044a04cc2b38533097913de215814b12ba00b43ab8b73027604e44bb881f061a13dc46c84e114a913de40f873909ed207e4dc8fdd161913de18685b50e0a334c6b78fc709ee28ca3abc1590e4f13b44a0900e8c2b16ac24a909b16e616041b190a71afa312c1e1850487f725742d7802d06be1c9c21e802d12ba052c30a84b3093215d42a58103026604e41fd809f03f60cec17643fb8eae159c65d83fa8eaf3cb46c882ec8e4f18542598109103e1f820a5c02d06be052c2d7843d12ba052c2d7802d0a9616ac17d86b702122dcc4ef461597de331a0a5c43502950fee8658f3305d9052e016895d0a9618542158739029616d438387050d3a334c1b183530962277c5b983fb15e2051439385670a1611ac7eb4727849a0c2c06a8bb687f71ce42da870519a621f457488fd15da2c6c2858567049a0f7459f414b92ba00b40a5842b0e72027404981a713be2dcc08183fb026118560a5809d013e00b44ae854b09662fbc1b185751a2207ec08182ed067610ac39c85b50e0e1a745788f7e829700b41ad895d0a96277c5b98727029612c43ab87fd01aa009c00c8bb7027e0c2c65d86150acd1d5e016814b0962257421587390eae21f457488fd15da354428585051d16159a43ec5b50e0e1a7456c887c8eaf00b41ad895d13be2dcc2158027072e1d5c0a084771bc11d5e39c8f7f1e7238420a5c02d0a960d6c4ae89df16e610ac3938103004e12cc70e857b0aea0e5c3ab82ed216e052c16e829b0acd052e259857b02951d5e65c8ead0e8309d412a43fb8b6a1c1c34e80d707f51c9e01689df16e6040c86e835b12ba152c3ab8739161e2c8c06b81311212051409f872705c61d0465d8256961f00b486e8b0f01ae2d525b5c1fb1e5a3b5a5aac73916452c3e098890919de2c3a591c5b50e0e1a741fdc3fb1efd052e0be814b1a3a1142578cd6515b2051454248fd95e2138447e4ae995d2138447c4b0f826226141714831906224024d7d0d11315257601689238b52152c78181f5198e0354735490b910a095a484c1fb19de04c23f0c57d0fc124161b58d108f9f15f43e747e18aea1ada3e7d0c709651ade17486b705cd1d5e85d89c11a411ade4e090b88d07024c04e81a68a6f0abc3418f1e805b00b4265802d0991132e55784e111cd132626c84e711d1127622c8adc88c72ef4591434d9816160216bc08f20850b465c9821318a50a766cb8d8884231f7c26487e0840f0f842c04183920a139c587402d805a10d40c1419f92162c8a0c1cd7b030614dc0cf84530a162c346e0419f805a060c2d4819f040e07d426382d70b020d8460542079af600b42d78421030614ec0cf831b0a6e142c17d90df1e9a127c24e8181021e0cec00c8cf31b95067e0c1802d0b52067c0fa84c7040e0f84710858105660d844e742079af616a401685af0842060c2f282fb1b5e14dc2858dc3053a37020cfc5af05f6065e2d48f4b05c9060e6bd802d0842065c2b381830bca177418d84530a4206146b8846f1212067c09e8bf70d6d065e6bd85af05f600b421085a90bba065c04f809d1df637447d5802306762d520cbc5af1af600b421082fb0b52060c0cb81f70bca132c24d817d1af617742b38d010675065e2d48baf180e0ba20c1c5af005a108417d85a902bb3eac5aa402d805a114c6bd8183085617740ae850b1b7a16d46e18b0d1b521c1a0aecd7b030610ac2ee8211005a16a40cb80930bca3bec2b384cb08de43240ae87cf0276081c03a86aa82bb07d477f815d027a04ec5f480430d55065e0c1802d1af610ac2ee817f032d081e0b1813b01ce1aaa0cbc5e508ed0536298849b1c3e277a038ce3d0e3900b66bd821103ea07dc2d48da700e200b477d8d610a6208cc2b38cbb026e21ea016cd7b0bba060c21587cf1b4e08447bc80710b5235ec09d802d0a72159c26590c90d5601d40218258805b060c03881370276369c1088f791af617940fa81f7085617742d48555135e028425e80a303b6053428584c71b86370466b8b0d1aa222d40cb82cb03b6028405189af02a2045466b8b0d1aa205c423188b5032e04a449183d3188e1a4c34a802d0bfa18b402a819116d5065e62a8c4d185a33a462b414d8ace36940b180e70d56132a038cd7b0b520c946bd8183085601c42ee87ce80e305346d382111ef216a46bd80710a72159c864878f1ea21d5a038c14d1af6369c1088183085617746de85e50b6a1c1c34e81f700e2028409982071f56142c6e1829d1b46393c4ae80d7032d0a766e48b0c840f07dc03880a1026607d421585a9040e0f2c1a383f0840f159c6eb829c80e301c4168414d9b4e08446bd85e50bba16a4103834d1bbe07d47bc8b650536053400c8f5100fa2fa21a6c5391ba20d342654ddf9af617740c185e51b4e081c10881f503ee16a425e81331baf3de45b285650eaf132c3ab86aa9b4f35ec0c1842b0b52369c09e83250bba36f42da87070d3a008c22883d507ea3dfa6c4cd89160d369e6bd8183085617746de85b50e0e1a746eb8da71211375e6bd85dd030610ac6de85b51b8643e40f28a749ba314e41e344bd935e028465d84bc8f9f36f43e78dc29b9326e423084592155) (ReplayFast.packedGroup 6 0xd3c1ad8ae700f20e7c135802d0bba0cdc42e8151047615542d782f3193e2f54055806b0c1a1a641e883b1193509ae38980228307222c231401b826205440a5823b0aaa00b42d782f30036060c5b990dd0032009c0fe813b07360a7404f809d075a177419e8cf304de10746b5826b193e32745ea83a1015630a41e8441d805a027c04e833d094e00b481185b50e0e1a742e1841d16862a0c27090b08b87327c6348c5303a62e4a137c14b0036060c0988b73004e00b42ee90dd003233cc81181fd0b5e09ba14ec5dd029604c400d818316e60a740a585af005a408c0988b73027243740fe826f85e6159c285826f005a0cdc2708b4318d2082c64641838992006e0a5813100362dcc37d8027072e060c14ec1331975060e0a58b7321ba1bec09885670a76060c14e806f026602820c1c027003233ca00dc1830aca006a0dfcc0d03f206fc5ab4183803614ec29c850b029617740988183014201bc12d855380861742290cc0d03f212f60da82548037052c2d7802d05e6159c14c846b1b3e21840fc801b17a511ae26782738ace052c65d82990bba12d411d8555005a30340fc81bf005206b45ab839710ba0cdc64f8c9d194a32041da827284df16d43828cd30b8625da135c41d12ed08468168b64830704d40c141ff923a2d920cfc30d146504c6016814b02620a6c2f280930122023c2ee85670aa6142c19e87e516e643740fc88b31fae346c38387050d3a334c0cf802700322734578846a8307217466b8dc0826304c41ad84c9026200b40c1809d013e177419e835b0a72367c7d58c0d061621ea098c5e5005a052c0c1821110b22dcc00c807d004e437404f87e703fe177404e833d0aaa1a0c098826f0b5e00b4179890f139a1d4c135805316b61f6c3ea903d0fbd04c6016814b0bba16bc34182f316e6009c00c809f03fe027419e855502620934682826f9fae16bc01682f3083a335c2908c3917aa31a464f80b500b6012c137914a82632dcc013801921ba2fa44e6875309e204c2108c14b10b22dcc00c807d004e43740168183013e1f9c0ff85dd204616bc2f2856704ae1a0c28582f321b605143a98867085612f4464805316be0842433cfd7005a408c2da870519a62c3449b84e1047921660a58183005a13243f3c09f0a72367c2b381f9178e07c20c1c5dd03051f967e183151b7d13b665d824d16ad04fe0138019027e341220ec02d1686138478341838306052c5b9835b003201f4016841d033e13b412b813f844604fc05044ed827e32ea14ec493053a14ec57b84ce853b436c12b419f942a21f47bf4183899217940a581831976028429d8566830710746e0887b005a28542da870519a6219c285829d03063ecc0cf429d9be6050c14e419f8286067a20ec5dd029600b42d7841d16e6437400c84ed204607f42f2842b05ee06943f3813f19762324862814516be014c25e82110fca30c23f3c02d0b5e0bdc0d28b73003213b43f38de700a513b686e88b306b630346b48e58883b052c21584c9005a13b42f2885917ce169c0bf8b57044e2dbc862841c90cf3eac2678c0d16ad21660d2802d0b5e0bdc076885d066e30e45ff8b5f09ce1f22276ccbb014214ec7e784cf093e30345b244cb89b220920a5c5e5029508f611e84571621052e0a58fcd09d9052e2f2814a89931324265414b82961384424c8fd10920c4c425414b90b2052a276c85909da13840a548598bca211c42c429d88b20a72430c5670df2133a187c8d913020c3c49a485d9b8200b478384e71665216e8248b6e90b321741af85dd17220d8c0ec81b51166219c42c893d125a43e4497485990b20c5443090f910b5219e189831710d221c487c88669167169c781485d9216217427388b292170c4c42e83171c910fee48582548297052c1fd49379be63f1c472490f9a0a095c14c833c921335944e34903917a0c5442648fd862e22ca2e1cf070b8523661868313128522b6062910a8e833ab43a0486d80e60eaa016c95d005a1c62068c0d105cd217e06a8b7290ab22f42748996908f0564421c941122224aa40fc03b007e058a3f3c7d909c2203a3abc02b1a222d3a38cc757103d00b62ee802c8d6f03742b844f7855e3f9a1fdc937061e0c5c4c1815910d9052e189830d062a25140ac885e805b13dc217802c8197359456c8902805b052c06587570296032c01684e90d6e26c44f583fb0e311ade016814b01961adc27483fb14fe153e844854f01ba3eba2a7c54f21f2211a38cd0f913751ade06584e902961adc844802d09262e44021835309d234a41ea8e1114fd1ade21384f68ae316d4383869d0cae15c415f40cb8296032c40f46159e3e426c0f440cb8b5e210c17d85a90d6e00b4021835318ee124c4218615188e331c065848909ed032e016835318ee00b424985a9029634a441580cb01a20b9c5b8831b0fce1f6c3ef854f1aca118438c869a908710e427b482b892616a423c81f51e05207e40f88ec8fcb12e43f247418e8207ea40fc4dd11d11d5e27484e11575153e41584e90fb90fee2d48f0303ea331c1fd854f1f791ade5c8802c8c2b16a44e08f0289ef052c71544bd897a13dc2708b2f16023e8442144f792021f9c7d0890e897b215427088ac829717940a543fb892a426a0f7cead03dd052e016835f097a0fec2d7802d06b6152c0a586150879052e25e85af087a)) (q (ReplayFast.packedGroup 6 0x1c1c34e832d0a22262c1868a2b027a3ce41fa45118b163c342d8432d8e0e1abc5398989061a28a409e8a7508aa2fe218fc58b0632006c7408a7915120f5c4f14319886a047a102c3131315074e4c583131295047e08f8a0503a6047c7ec41d3823e418408f81d3156226544338d6e83a7047c00d858b0b62265447587070036073c87b411f823e1fec0e9811f065a25b20f8cfb112d9074e08f85af05f2006c0f88a0106be25b44fc85b701ba1c1c16a85710392074a0f8c8cf12da123c0e7893a823f07c408f886883e3047c4ef8205023e1f7c00d835f0b1616c438686df0e0e1a74481861303fe03b42d782f903e2300c38b85470ffd08163068fd3023f047c102801b0b1616c438687d90e621cb40a8870519a617c42d782f9063211ec2ef88171f36143c82a8fed02e20c7c2ae8291076635042448c408633047c398872d0fb208140a887df0036162c2d8870f0d921c342f8880b0632158c2ae828b052214442418add02d634f218cc3c906b6200a102c11f0c1a204a08fc85d040a183408f90710632221c102811f117a0c662c5831312922d1c421813d1299047e42e801b0bbe047c313823b02a2162c2d8870519a61c342f88759117a1d544cd8f9b0a1e41547f6831d063e157414880850631189e08f860d132d047e30687df10ba081400d87e510fa10942c585b10e1a1b7c309873d0e1e189c38286a70cc21c1c32b8b9103920c3435b811f14511cf653d8f5b1515047e2ef811f143a037409e8a7315061cf453a487d8b1616c43828cd30e1a17c443e485d90ba08143ef860d00361b9c2c585b10e1a1b7c4cb88bd0c2630ac0f8899290bb222c10287df00361b9c2c585b10e1a1b7c383869d10ba184c4478c2a914b0144352878e911f07c40cf813d14f6381c54c485d91be2174186813d11a5222e30682050fcb162c53f87e5027a118a443c92b1f06177c4cd411f8556162c0e482bd023e03e45c88a8a90fb1cfc3a188bd06261dfc2ef88f0840b0d7c3ef411f823e0814164487b84b22d4412d48719f723dfa434c7c7062a1fca306c5e510d2006c3ef89df0b5e0be40d28c4116be074c30685af05f23d3c76381fe90d3179437385af0fbe21a400d82f903a60d7c17c85dd066e10f40f88f4f218a3c22434c8670fbd074e11d8b9117de07f42538c5b18e62e6c0e98cae90cf04e45b9486183ce264a42ec7d9117a2d1c47148598412323242ac9cf15cd211e048829b16620952418cedb02611ffe43287f3139626223f3c3151fc11f7e00d87ff0fce1f7c2108a78903b27145bf81cd12551ffe00d881d100e1fcc40687ff0fb120762d782f9003643146a187e715111ffe0e78c848fcf162c740477f8a1e41547cd8fed0efe15723e6ca5f06f229d2166c7cd059a20723f2c813168e2a723efc01b0b1616c4383869d101a264409880dd1a26107409e8a968fab14341ba471793161c4e18a88808df736ac55146e7908e277a16dc57905b5195605b8c148c9f162458f43ad8b1a0eb22e8c0a50e2d07ae1d981ea832702d40c945c1815a17022a7c27719d9148616c8b2688d311a4282446b84ca2ee21dcc4e51fbd0eb62728654869b02cc88b401582d600520f5c16b03d5064e0b58192865f13841dc432d862624fa188c7c7062e1faa14ec7c706221ffa139c5a10d560d32065c32f065a028200dc521003600b4065864f21ba10d41d6871903e22dcc09d843908d629fc139829c88d71c641ad84e911ba00b447283c908d628542da8add0e0e20c434e8ad911c111ae24985a117ce11aa065c521003600b42e8864f21ba0eb438c842f03e2331c2ef813b019629fc547854f183d032e0168a1509d216d438387050d3a1a9c06588d10fb623e4480873d11f5193e00d907109d2192e44788bc8ba3006c2e88718853b348c14e45d18a4200b42d785d10c1b0d7c0f8843c8ba3006c42386e709d223f45a945c392d6264a29dca5b09b22962290c01b1af511ae5b7858088c734944cb441d946210461868990861f056418743ad875a006c42a42d185a2137445243ad862a006c5a94351844e071a168c8ab09b2229a14ecb0b07e909ce2c4858b142107fe4c98315111107c686e81bf892640cc459414b89c63f4a098cd5f110d006e00d835f0992052c00d835f0bba12d401685af05e607c429d81bf10ba0cdc09841bf83e2006c0a5835f037e00b42b2836103fe09be0be8d4883ff17440ef8251205907c60df802d10c106fe00d826f029616bc01682f306be177425a81bf10ba0cdc0f8853b0263159409841f1899e00b40a585dd003609bc0df83370b5e0bcc1af885d193e32941da85670532108425a823b0aaa30340fc81f10f1e32040128029035a09cc325809d09de044c64e904501e20b4460e41bf837e15946d9825500ea089c1a88cf2837f17742b38299037e367c09a8cba837f06fc60681f9067a40b2098cc9f04761554646852103fe02dc63481ad04c204c2137c26f00360d7c43d426f84de159400d8359029600b400d826f053616bc179835f0fce11aa137c14b00360d7c2ee826f06b23d44016804300d617440148227110a41ec682426f805a052c2b3853b0a42006c2f2835f0bba096c12a822706b216bc01682f306c201f4035907b0172009c21a89cd08221d4c2108e3b16e220843274131841633fa035c3510055006e00d81310296) (ReplayFast.packedGroup 6 0x3dbc1bd81f08d8708ac79a8381094201dc682887312110dee7eb858b0b661c342f889df1fa608ac250899f06f6157c18d82870d86386a4cfc9df0a16144c39281fe92f717744ef85e5133e22444bd8f6f1f1e047c4d5831b1fae3c4422b8fd4935708ac2508deb1c361594361497b92f616cc3828cd31ede3f5c4c7811f131a22dc4b6499f823e22444ef806d1edd0f9e1c683e71bd238b40bf83ab00e602841788b88930708ac43e4981846234124bac45318a1228e24d853d1d6a303445149698a161c924aecd9713023b42036c38d01fa1dd42bd806c8d7b08ac392854110f914be35e852e92b3009c0a4489191220c547ba8891062a047c4ae88910cde07244cd8d5b12ea3dbc3af89929123256433781c9023e22446ad888913be1d7c7b749598cde07244b4801b12b125a633781c91ab6257427184e710a222244ef83011edd257633781c912b3359c49ad0f70e0d19be04481310cde3dbc4ef802d126a1c5c2c487f11d023f6249bc461185d24d6337802d0d8e10847bf47ff893634a2321c5130c8519be08f89df1ede3cd411582871dc607fc75a8f4506023f5c2858fd30b0a43fa321c4db0c85127e24f866e8c9f100432744a189421ffa498c4d916c524be05a914a921302ec69548f981fa2f341ca45638d9e158a45bd0f31b2e0c6c2858dea915324c445b84e912d11d06454831513b50ae615c8eee8a6f0cac6d7408997220222083c5df0dcd02261af85af011224dc1b18107096624d4688410786c60d4c49b89590e8224bc29b88f9011216dc083890918ee169449684b30932344408182ed0662430412c825500de0a92484c36306a6169424a8c770b0224b45d68c431211256629b892f126e041c49e8c5c8e831774083c0890a6e38744978b7317de12cc49b85af10ce15d42be8741020e24d62ba895d021210f2497c0891c3a1b9a1a8c1090c2102262ef8088820f040c099892e8113260c1a885af0bca387449b8363087212cc68884b30aea0bec4ae892d126a02240838958925b24b43a0498390860d462f285371c3a24dc47c898302720abc1b18cc71a2224b41a8499d8156319a4c1c2af134216dc3828cd30e0e1b8c8308fe70b8526062858e0892d7144462e453786be14da4aec2fb12851c9e24a85090e4e0f724a2c5a506562dd462e45379efe14dc47c85b70e0e1a7456c8716925f25ac17648479e223f5a29bc93711f214dc4978fd91ede07fc2db87070e0a1b8c669894518ba086c5dd8fd28a6f177429b8bef13be24bc3a085af05f624dc2d58847055e0ba40848b72908f2fa44c0884712b926063a085ab128602240c0896ba18225666b882548a6f24dc47c892f12b23dbc195853692bb00f423c4847908e37e24acc5b70e0e1c143718cd3128b3f647eb8f6f09ee07fa225c503089617624a1c57b1681250600c80e9052d19be158866e926b3de425990dd218202223f0c7e10965242638389090d3a0c3449a41f383e6003249ec22706c624ee1a98cf2926b24f449d49098e0e1a744d58935123a242249fcad9149524f6383869d127a247451f8d65147924f65278d65148124ee5298d65148524de70e811e921324244d8491d8e1a17c43838687123924d64ce8d65133d11a61158468925f277c7b787f18fe200f41c045a78b4e341a48ec6eb06ea0ddc48e492d9d5a07cc69a491d8a1638ba48ac529121f32ec2b3490ba13a058a480cead209923e670e801a91bb14c46b08c0d099d227644e88ee846f344462341c7838e1602119c233046d071e0e38c0a91b3023c80d489d913a2b1a469ca6f15860de454f48d18a8a150c05048ab91ce1b1c46f48a78be21b2418f489d851a256244acc0d1e89224e0f38a50911f223c44983db1129223e1ec83d7113911c64e081fc810304bc04042338466340c04d809f0a8a11c42ec488b8a0a141c25083948b8f00ac1c985c68c630f14318453b94ae14ea443c53109363f3a103c771040d21f61858b57067921ce04f8b3687d30fa480b485d8122024c2a8431d952627ec18e8a2a90b72bf4581427f8a1209fc28148339ae62cb20c2c5790afe061469b47ff871614223f2c3c10a0d1f7e5cd8c4102363092203cae5080e2c7422a8b208587308464f82c318dd02060408b5c8f2f3efc48a802a8e7b1cf425c84bb19551cf663584b718e90036006850484ff09fc11947378e62339c00684a119ed1cc63b88504848b31245e4824518bd1cb6414883308c2211211ac24d0469000e018802f00051c4e056819489df15ec2bb885a84f732fc64584ef197908e613d8238871323d41bc890c84732c4c59e8461047109ee83b827b04710cb680885b286330abc1c48c76823f0c64502832d023e0c6400d896d13f20c3418a89ef10e604f44f289fc823f047c1b28319003616dc38386cf1db6280208fc31913fe07c400d8319023e16dc38386af13ee25b418689ef027a27f41bc8cc3085627ea313c9f10d8e27d22b1c7970e6d0c6608f842b06310c7e1e4837520da3d842b18b9f04ca05ac69f4319863e2a3418f858b003616c4786831914f918367ea898c8ae3261c1868a268a8f25cc4c6431f863e10ac08f451184362eea18fc31f023e006c21a858b0b621c1c288898b0be62622288cf7d1c7a1c4a18fc31f065b10e408f431f86320c7c53b8a870036144218fc31f06b60c6400d858b0b62))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6542ea84fd022a0252000c0bb18c231bc1d98001001f43646394001817230c45c0804d18de0ecc05186930d1e19d41a080150002003c08a85eb06de10046034341817631845c08c6f0126098c132825f18d231d462f84ff07520e5c01483411dde37fc37885d5096a14a25bac93910dd000602386930d1e17f400a800100a92dbe5c0802f008e318402d8c6f0766028c04883a1133a0f3c61b823b04821a3c5c58c5f010a3a241838c6896db2fd46368151018e3c925b1c71118bd025e0918096915b04542f5811d082a22b45fa4b5580d2019c12081511d2e317a5a9c09717e92d466188b810bd604746cd8bf4938327047aa4b4980f23b4a5a0c2a715cd2cf62a48cb6966f00b478848c783aa075c11b48c184b6095403a88c68fb7213c46080d90fb5214e18a885291bb23744094b338316203a598cb310a1a2b1a56ec35715b92cc608f8ac2965f433c1fd472786b61c9a596cf510aca010c4bc423f844e08c411f4b278446095a591c35d10a9171e0a285c6963f163c2878f16944b16542c68a248527116414947a3889a1e8a483c3db120d2c7602e8dce8a3f147c1bf4b198aae0f42589c43f08dd260e4c184b28c6318c42284b11903e0762057c0c3015d2c3e00d833896172f9c3cb4b0186ee142c717899495fb177c62e836915fa08c4113815895fb0d5c6794af7981a0f72332c3db08c23772234c4951f3e08ac23480f50fe116462c882c50cca34624b5c96b023d2bc615789011b052bbe0f888f88adf15bc75b4aed80363e22574c01b20a92b960eb89cc8c730d1431c839b072a387404f809307861c9c5fe85668c7318e42b3834509f612cc5bb80431a0a2b9409d8f6e95cb12cc43dcadd108518e643d83450c7204ec09e8e8b15ba43241cb84950aca141256ec1d703aa00aa31cc87b068a18e40eb89cd1edd18e643d8add0c7237ec0a34add90f617942ee8f37028a008c02181bd0aca1cc2001c00300a921ee25983451c3a0e5c24c844f0bca177479b8e1d01260d8c57789631bf221ec8644a5b972631a41068ca294b3043c678810c94af010c03f888503aa130210aca57042a2e841058b84842b08541048c7a94af32645c7820d18c929562c08cf501a61d92056c0ad00b125465ce8951042a08346314951971a082c5c14889809a017c1db8d58840709841018f18903b20745bf8991039625420c5c88903162a9246ec88d03162aa2192c325003600b446e4325864a16dc38386cf095e294e76d8833932a073c47541818302025a192c3250b5223720c1c83303062c624c1c1b720b921e618a88788747123c66d84f30d621acc365868b0952155c1d1411788b20f5c08b44c580da12545d8822b06d212846828ccd050a2d5c4c18ccf1b29106e26d848d0989106620c841b19e9294638387050d5e334c4ae40a981522eca0f9cead03e607ba527c0ed17d918761828e7087771874339840907762db47904833830620ca3f5ca4f0fd50a9604d82a4949f0a3440942a5811e0a92525cf0711e1290604f8d9c924f249c0b14a3f8c46026c6754a3d9dde0e524e5c047009a2e52167cc0517f503ae16780eb18ee355a490c5771395247e016833891eb247c490849111e9250e2ba894293cb089c24f436b86c60d4c1b58cc68d4b0964352825a926f3ab485c830a86a316ac63b835100550dae084890d169207ea17ac36b18150a0614082f4924f05cc311490d8b562792310c58d0c4103460688580920f115483348f5920e249c47a890d126e2482508c49513e23872502c495001927d624a8d3a93e306d40f747e98966010c23c4737a19e1cda3c5c5a91ac233943c547d1951e392c56441d183a21f440e787e893cb0acc87749db9dde0e6a4e5c57b0afe3552038c0711635271e157832b1c3504fe16e813e938b38b469d80f505ae1f4e0bf801683a307443e945378b4a14da4a0d101131924262c29002903b129c40e48cb9a9a141241acfcb13290a8e1518ced1069231e11484c09153089c816455380ea25021c3cf450a1214fc1a542f586760872028c8a905ea032c08f84a700a215945df8ae7070e32ec1ae813310a9014603c855300a1052e1b38355029522a6065811f05ea1774421835d069e052c83d8dd5115214c42b348a98196047c0a584a703b616bc179907b0de637544e245e9918e0c4c45442f58196047c2f488a505ea232c2448079085e3d9a2f4c2f5091217a42d788cb05f20a7c17a80cb073e11ec0a88908938b2e2c3254909992a31046578485016e32cc1d983cf0d2a18b40c948cb88720bd2318c6310a050bd62d784a7182e0bd21c5c38b00550bd608f80cb094e242417a8981114a3d4403c83591ece39d414b81350c462e8a452c079114a1e3c02888cb044a08a406382a51dda0eaa45cc19f13250bd62d7890905ea129c0ed829f117126061c68ae6921316bc065890900f208ec1798115073e2f6c5be8b9a92f704f4421492b8b6e1c1c71f90309213129c0ed829f0b5e0bcc45ccc9518b6192c12481cf1255130609d84c08bd3139c27185af094e22e4463437b818e42820f8c0291f39053638786c90e1a17c438386871c2a0c7a0a5c98119e5032e065814b1ede047c0a680cb09b207fa065c11f112207c44ef8f6f0ebe01cc2f481fe80e708ac1c0807700e612846668d0516ae032c46883870a0d07c6448811f12f6) (ReplayFast.packedGroup 6 0x5c41438241170231bc0198c71076600042be85790afe011c0178da10bda2e2c52a8c6c810f00cc06680a7186202f404a8bc9006631c4078808716de31ac00ac01518d903c60518c6f006631c41d980951792029c6188b81017a3184078800108ca10040808c130a4231a413181dc81e300bc35d86b90cd217f4303869510de019414683d2814f31bc0198c7107660004051808f030e11f40b580f118d2029c609810108ca1afc31785eb032104060198c71081231aa078c03318e231bc04a8bc9032600cc638816b18de11f402d83b3014618a431781ab0d32119c31d83cf0b7a16fc2aa83a118ea43c463684ff04da183c0268c6a812b31bc0198c7107660004051808f017602e45c08c611862011c23e816b012a029c6348263032618a40d5808508ca1e042008439180d029e067816b0a420b64200810d08ca045435f862f03210256637803318e202e4618847d0146304c2f5856b0c5617f40cd40339702087c61881011826059c04a8047000231bc0518c6b0762029c05d8c61033617f45d98c5f038600cc02f8c6d01a60042019c001043e30c463580a70176318402381011826059c63783b1014602540cd85fd1766317c0e1808f022631a418180d301e200ca089c21f186231ac05380bb18c231bc1d88095008e0d342fc819a82030254023821f186204040008c6f0146023c29080cf022631a4158824717ea00c402a8c6b0bf20ec405380bb00223184636805f0699091e0008101019e048c8854095843e0404000857d0af2023c08a80950bd5087e08080010afa15e4049808f1702087c08a809518260464751848717ea0ffc2ed843c843f024c0488cc518c2023c63f8bc9170231bc1238b7d037300042be85790afe024411d8241037104066378101076231aa0dccc0918bd066e5c08897015a2f2405d88c882030004637808f03722e040808c31090e274c182861d033611b486b41dd970200bc630805b014624e439741b998d2024c048821f18623314630826303ba2f245c0802f008e016c2008001014610546358c1302da2cac30c872f023219ec5c58bf50e5606e4064876518d9087e5c0810118dd077663780b9170230c4080c21f18d502a61d78c6c800304045e48c6f18d60ec4000809301222e040538c31198a3184054839f000204045e481dd18dd029e5e48b81005e31bc1d880a303d6087c30486810d26029c1e78247873e07761d081ad986631b2053cc6f08f6236421f80a70742113463640a78146023c0538067124a2db2080c001017602e45c08c61035a040457f8c72820331bc0008c6b170202e4618821f017631841d880a3012617e430086030cfa194c34c81dd07a611ec63988c90e1631a408085bd0bae31d439e852c843f100420a85c11825077605d8c6103ba31ba0d6cc31115a2e020b7c3b51631000600080cd80c631aa054cc6f014631cc5ba855b1b19018e0478091012631bc638847d186231fc5e48b81005e02f463080cd18da05bc1cf83c9015231d41a28ef704ca0e5c03189391175018e630824b0482018c6248c5f008606dc26088c90ace21420b7c0cd18da023c048809318de11f46188c7f1792016c5c08047017a31841d9816f0476092c1208c4918be1c4470b8c7509d609942ac846b1eda117c295869682df023c048809318de11f46188c7f17922e0405e8c610dde0ef430440cd98de11f461880bd18c2023c048809318fe2f245c083b306860e8406688c50c12181433a86710e5611541be40cd98de0e8405180910476092c1208c4918be385c275837f0d0219c42fe868f10de0a341e8400198de31c41d98c6b00022f241238c31017a2e04630802f002a31b41d08b6f133a0a2461b4015970200bc05e8c61002a31bc1d980a301520f3c61b86911716181c377823b04822d8a054c0bd18c22e0402d8c6f0766028c049808f073e0b8427d8c5f068a3bdc12f839709d602a432286490bfa3bcc44b83411826045402180cd14b102a6120825f009a087c73281ad18921d941de80a902de033460943bd8bfa2dd2123c24717010b861cf834516ed091e00a8c6f0766028c01781eb0c121a4c1e7839f074231b41a28b7718be091c0ab806483d7061c2fe8897010704542f5811d17ea03140104015809a31bc1d980a318ea005463080bd18622e040f58c6d06860e841e780830d261a441de867f0a3d07ae63a801518c22e0405e8c31009a31bc04782e109fa18ec349868f0bfa0ef40d588970a4a07ac08a85eb023a10045a944fd802a318405e8c3102d62e0463783b30146024c28b851b077a1a4c35d83cf08ce0e7c21f8ef6877b023c33a85fd077a44dc44b84011826045408e8b5285c330c463a805b18de24bc2ab8c72802b016c0268c6f0766028c049808f050e099432a86930d221a3c2fe86070c1e02141a0816f18d22e045b78c13005e225c63680cd16aa04541cf810d180e0b846258cf50ec90006635804d18e231bc05d80b918c230c40008c6d00be005463a82650ab224ba00acc7118da017c05c8c31017631840268c6f002a317c12f892f03bb156c6394015807a31b405c8c31017631845c08c6f012200541a082511c2e429c0ee434197022e2c8818c48802b0d0c02f816b009a31bc1d980a30126023c04885f90bfe180c339834d0c5a1a646cc836f18d20f4c25a84010812155442e854d1826)) (q (ReplayFast.packedGroup 6 0xc66dd886e805f00bc2498003036a06fc84d8cc6805f000c7a781b506d5000e2598b9106c6000c61d87e102123442001c02f096612645c881fd00062d6a017c35b011210a4477401397e22fec1078b60801f12ec64740078b0e2892001c42905e500060008c6b000631b40208bf5001e31bc5c08031016200ba000c401000230c4886800680130c1c8604007982631ac0018c6d00822fd40078b810062001c004872a800f2e040038c1318d610042048c71000230c4243817900822fd4018800318da31ac1a183b7001e31bc05880550bf2180c33986710d32309c492837f07a2143421f905318e9001e0038c6e801319dc33d8cf90c06013c07f4007873e000c636800118620e845e4803d0e35000663580091792004c637847d016a05ac0078001000e18ac349819102a201646fc4013802631c2004c04100122fd2009c00318da31ac1a183b7009a01045fa800f000231bc5c08c73016a00c402a80070bf219cc1b8873d188a31a40b491150fa6317a004c1530011004621f839c800701045fa800f00222f240098c6b18de0024055815318622e0400185f9221a304c1dd82d318e100461a2804117ea003c0008039075200f403e8151170200c463780b100aa17ec30d801106da0fcc21a80e301860112008c001075201fc86e8011006a00cc637803918d62e0405880070dda0ec4639803d00020ea403e83c1078631c409d8c750e7a133c7b88557047a13ac293403580020ea403f90dd002200f403e813b1df100ce6378c6b170202c40038693076231cc01e8001075201f403f834508f6179473d83d321b2155c63085df18ea3a6431a83c31b0d00be6d680548013003c02b80431702002463088c91ce608ec034400980f608ec5c08057008601045fa80650186304c00480c100ce31bc0558035001e00040238897073e0e842fe8c6d068a273c3d181b718e2317c1d9802f186200cc2a78c7518d205c458e405780ce015c03dcb81001e1bf2034c2411afa317a02bc23b00c2000402b82a1048901965c08c6f015601045fa803500c2003c00180650df9019e2aa8c6f015601045fa8035001e2e0444b80470bf2180c1d0869918da004c63583b107a611ec033822118e1019e007863b077630c48868c1280af2e04624800f18c22e2c842403998d600f41d480011bf201fc1a2840100822fd40078421170231bc639836d006202c41d890dd00aa00442fc8673027600e2009c3450802003c000805b18d62e044e58c6f18e602c444b83b1000e17e4349867306de0dcc009873d00ce0f0c609841518e200bc61880570c3d00be0208bf502a611f4017405780ae09740428c6880cf003c61a8cf9076201045fa80010b82338c7908c3118d231c415387a3188a09dc1cf8c751b623182032c5fb0c360382031c0b3031d01166038c1280830104022843900c90116022806880b30e7c1d480a9079d0116020815108f62e040ad8c3118de00be052800f112e00bc2ff8c710c5a0112023c897014a374a017c0b5001e00bc44b85fb0c0e019c73b839f035901066358063025630c40918c1302ce2e0463780b5085617042048c710082011a003cc731702003c33a85fd112e015402c8bc9000e23245ad86f11bb61cf2023cc731702011c007822102fe31b404185fd112e01645e488c916b6057c03d408387620004349888904ba02841e28c7502de2c74132839f0742317c6308e99179101a60af8bc880c70ffc1bd4015904e132c416400f98de04540008015001e30c403181a3001e30c40ba8c13002a04545c0811917ea019621780ec80c7003c6188115034a005600a800f18620454000816117ea2e0408c8c1302ea06a40078489186100e6635872b06e631b4206873c802b003c6188173002a003c61881150912188a019c2790786187a00ac01502a22f245c0802f18c200cc6248b8b1b6a35e48764033802a05445e48b81005e3184055804316ea17ec30385d100ca317c11d8d7c802b31cc0008115170231845e4800f18622dd4301869908e631c41d990d908f60692007cb81030e020a000c08f000215e400a8c3100c62f245c0800f02a200cc08a811d16a22fd401c80ea8067018c5e48b81017631840198c71002a30c40b58c6f08fa028c0498c5f00d209445c580ad010e17fa049c16b08fa0ecc58480878c5a0652034c0010afa15e42bf80911811003e0318bc9017631840198c71002a30c4637847d076601a43178699001d01a60198c71002a30c40c98c6e80c700cc6388015186231bc23e83b30146018c1e786950c5a064c0348bf5010e023c0a884f080d331bc0198c71002a30c423e83b3014600d40a980630886019a031c08718de024c1cf83a11dee31b200ac093011e024463f80bd179231840dc80150c12023c048809318fe2f245c0802f010e31bc05188c500d231b41cf8ef6802b02545fa808f0122024c63f8bc9170200cc63880010cea17f444b81191826033c093840118d6018c3958014812b134c043c43f010e0544637803318e20ecc000808f01a6274c0a38c6906120abc0b88c5f012a2f2405d80b9170231846188b0908fa18b4389811516a10256000808702a2274c63480d3011e051c1848c5f006631c40b88c6f0766028c04a8c61017a30c45c0804703d6445204ac001010e0544069808f028e0c2462f805d13a631a4136803318e2) (ReplayFast.packedGroup 6 0x16cc383869d061a297c5138a69027a298c4988d128297047c45185c309b21b1c210903081d724440e880eb0842052a0bac4e709c623b20a5c313027a263c4c58e0b131903ae07583130476262c2f9903081d705d40a58313131e0c5c11d8865133626240758843027a25020bac189047605d4271892a8313047c44384a7031213646ad81cd115506262538a7b09921b1a0bac8ed09ce1b1c53f414b862642040e881750b6e1c3c364870d0be216f418b823b0dce1d643aa84eb0296261c2ee899706ea0c7c7b08ba920da09945cf8189031a092430b8d5b0a5d052e11d884300a20cac0a5892a83bb157480e847e83a308ec4ef41cb9a8a09520e1c9591a0906ee6c0825a83733fcc0658130805300a40d5c4a3035506b60ef81bb035708a40d4c505174e14220cdc6fb09ca2372017c5db0b4a0d4c1b18c77033606a42588615005d06a62ed835b033602241b183531fe6400484f893d1a09068e1b1835318ee20aa0cdc32b0336426c1a985db10f60d6c044909e833712c400141959e36193c59041938326136c26f883c832720ec2728840832330347a9825480cb1f14032887501ba218a0b6c1e70556165424681cf1d6e1b3436b86610d8218fc32f82c50592130c20d8217043228740b682710a2a0a4408c8b2a831f1fcc18a87ca80e3144c038417790b62bcc57c415b82b603b20bac313131d05be24a8505140a21745974167827212843b88d0504de14120b0c3150f8d057e360841a82af36e4716415394fe237c2728d670e0e1c1436786af19a626247d38f7f1d6e04f4245856d12ba29d20a3c7db01b60374425412b8b1216c438786c90e0a334c71a8f8d20a2116431b85250a46255c23f4127862a22f2091c6a502c5044e2c582c680c705a4031410d89d62ba2085c17d0c39001629f8004810304b404041098b1e1d72082c57708950406165890081ff124c86e80930f2e0abc58540f1855e015c29a40eb805a359a071c2b516c903864ea898e81b3124475c40cf85ba43ea022cd61044a2d3418085dd008903362ed8b3c81870bcc02640c1805a16da05dc299164d02e602b8468816b1fac3ec40b385921984366408d81ba023463e40b18a26137473e40ad90e22192055c50f0525011e4e48047137902964688978808f02944d14015886a10cc40a8435002a204c023835f086a203426c8325101d011e023843506be2032023c421086a011c0288891064a16dc38287f301561fec403880f19422022055c13d17e5011e1ac80470b6e108421a80ad17e6177440380ab102d02b62db87070d9e19bc0e48ebb1021011e21a80470bba205a023c3590b6e10d40238bf3084210d440380ab83ca04f440440478e0a334c33781c9053a0abc18885851c3608ac18d856919c1005621a842f101610842198435008e02ac1af80150e0e1b3c4068f69101d00562db8cd1002902ae0e48059086a203421a87f3039e10d43ec40478aaa10bc21985e7015a10bc2108047063602ca023c0b1086a1fcc2d080ad093614f426a81e3015616242d887050cc210cc81487fb008e0bec65140b38c66088469c40b1886a13a4271835f0fc502ae05680ab084210d441787f306261fb43af8bf2815b108421a801b015a20a43f980b110320d6c4128cdf039e1f72058c7f30e661cd400d85b70e1a1c3c18a88a6815b006c2c485b10e0e02ac2108433086a0d7c0568845107e1fcc367907c815b1fcc05880ad1add02c63f9801b0b1216c438380ad061a1fcc36788011f921f5a056c11f05f614da055c5bd015610d41ac8802815716142178421086a0f241af80ab09c6127441240ab879216142d88f990e0e1c3438784531042116434385f10d92388439a873320da0ddc1d28157063d00be17d802e8153433c69940a783b619ba052cd931329028e16e811e812b22c418a89ec8127010c2594087855e362a042c859172501f62d5807c81071cf43a4407b80f601fe09e89de80670744019407d85ca3c7c17d407b8286051403f80831976095456e85e50bba01fc03e83ab028601ec0418cbb04aa01dc6dc840f03bd020e2ee807d075601dc03d809f00fe01e40a185e101060c64185831b08a602140168ff2810b211c7f94083867a0d3c4e6407f80fa0eac03b8145044e0d3c015407d889a01ee0368023028601ec2b283c7197501ee09e845107da0eac03b89cd0636177403685e10ace142c7f98b0f1fad01a66a6872480cf3b14780406581b603644b7405986b6022202bc49501fa07540eb87fd072600aa02ac4530981013e1ec8a50809b079c000404786562fca022ca390c7100e62c3832d098500d603a8256806320747fd9001006224d42db40338fde1fd40e587e2806317a4800402f805e22cc2148001007200cc0168abd097600d4022803117ad0116019802f000210a4459802d157a12ec020c20d172900c601788b3006600b42148001157a12ec5ca8033005e000421488b3005a2af425d82c10062320a019c039005e00041608b9b006600d45ed8031190d00e60178003121a16ac01d8d1116e6199c63b841705d100d601788b3000606dc1b54033805e243400188c9006608d40de8e8a806700cc0858105005e232445980030002012c4868c8700ba099c01a85550a960bac0bb8c41195e24bc659841906d500d6017890d16e600bc14f88c8806700bc2d5854b05d1))) (q (q (ReplayFast.packedGroup 6 0x1d647ae803f023e08643c28235062a1cea11acf9f1ebd086601f87610b1606b43c8805f0196138c2d987070d5e07ac09e877d1c06111c3b983db08421dda0d6c5e5035a08d43c282190eb108d60e48059007d06b601f82350f1a006c11c8785048a1c1c35781eb035a1cec02f835f0ee6380c09e877c848b00fc00d85b684733aec7218e12846b1e040d6873b007e08d43c2805501d61d443ac830d0ece0abc2ee813d1c361e643be831b08ae2cda11ac759035a1cec18687671f3e3d7210cc1cf0e8507b601f8ccb0b6e00b43b0403f807e074639d81ad862a1d620d5c9690f1100fe3ca85e3007d067e06e8a76807f00fc7ae87588237102418e405b8b36133201fc1eb0356016c02e803f060e16ec5e7403f915200fc04ec139164500fe0d5805b00be027402e8bd1045608d401f84530bc2176c0f6876d17c20f243c8403f813a017c02d81ab17c601745e8822b0bb600fc2f0842d046a08e40e8819f0f01027611a811b045641641cd8399004602744b082350bb606b208dc03f046a06ac09a8219023609142ed90590736008c4b081ac8237042c08d85db10e5086602d805d05de2f3a08dc399147a2e8c2cf8599206900fe2ed811b007e08d40d5824702fa042c10c8399147a2e8c2cf9034843306ac10c4247835608d408d8f71048b0e047cf8deb09f62bba08dc1ab007e176c08d8219a122058a08dc1ab00b6017c02e8bd1060e2f7409a822b046a178410c403f846a06ac02f805b00ba00fc5e88307045604d45ee85e10236176c10cc05b00be01745e88f7708ea2f945f185bf03a21f0a08dc1ab0bc2017c02d823509a601745e88139026a088c113822b0612176c08d8cf301d22904326411b80b6017c00e811b0d561e242a48bdf03f62f2a08dc05f00b6134c5e283e9021e11bc5e18be31042046c5ac403f846a06ac122809d0bb60f0401f839b12c208d42f081ad8f0208643b6403f87023e7c1c7803f035909161cc838100523e7c6fb424184b2095c73a892683a3017c3dd87b50f42074470a84230d0a3dec3d3419f80be067c3cd865d0f3d08d609e81eb8ece0c343ac41ab8bb617840d582350f0204dc09d8241027a01e40f5424180de01d43b885030a1208a400b84c0846b17842ed807900be016c11a878104821a143c88e0d0ed909063be86ad00be38a43ad4235835617842ed807500f2017c09a8139047a08d42298475078a11bc21181ed0eda0904122819f0f7e38947e78788833f017c02d8e0d033e1a1486187b0848b017c02d87c30f6a1e9c7068e191d05090602e86ab1a221e2412087c30f6a1f0428689d08483017c71287bf0f7a0f2456f41ed8f3a1edc3dc87bb03da1eba11ec77101f908d60d585e10bb6017c02e82350f6e1ee43dd87af1c62143c3748d630d6a1ea4701842314ed08d603c805f00b61db410c859d084608d43e187b50f4e383470c8e02846b08d43d8819f0f6508d603a805f00ba115c6448309044e087e6a98cf283a3017c02d87c30f6a1eb47068e191aed06ae2f085db00f23cdc0d587810eda07441cc839b013a009c0a7896104331e643c8805f00b638340cf86850d5a1eaa0e8c76d027a07420d5c1ab0bb63cdc03a8219089e13042dc8cf48433176c0d582510c6a01e43c2825104321e242cd849b070e295210cc1c90eda017c02d848d0da9085e037807500f204f409a813904563cd403480290ee21cda0d5c2170bb63cdc2f0807500f20d1410c8255035613045208394835701bc03c81ab177e04dc1c88d4d19cd086603a82290a0200ac06a8f86842f176c2f080790f021db40e8813d1ee107ae3b681d18f221e340cf875a839b036c3f941a1828e1f620cfc05f00b6017436c8e0c82a708ac3ba826f0a0d044e2bd83e507c20f8c01488f90aa600aa02ac05502a6044c06585f3029628a409e8e0b14e9052e1868988822701540a985f314ed01560a5900500a203ac02a8a65128e067c2b840558296401438286610e0e1abc0a9811f019603ac02a894f13fe10d440580f9131e044c186831b145e1dd409e83771d0e2a5202ac0cb02a603ac02a813d033e382c4a6419f819604f43828153086a382c4fe8809019616bc08f843505f2052c730822b027a0bf4353866102a63ffc27580eb01f2413c60c898d0556044c164831b04d22f043ba8deb0c8e0884285866b1846354422d832280ab054c0a5811f0196067c4be88430e1e1b2438286a70cc2334c2d7843505f239844b68bf312fe03e4827865112ee263417f85dd06c230644cb822900aa3d820cfc153029616bc18689ef086a0be45f98e6101f2309418684d909c6067c1928a3682a7052c0658153150a04f44d74189861a262a0a9c14b150e27ec075894b023e332c4c58705061a334c5158153116e2a4a0a9c14b023e03ac4a5898b061a28ac3af8ee31515052e210814b023e054c54186c709b2138c55f88871591054e08f818914ee054c0c48585023e221c53d848d09b2129c4c48703115506262c2811f1dc621ac68d87071f5e1b3c34e8ed9057a265c443899282ef230440f84c08297047c451814b1dc62a920a5c11f0296177421088a30312073418685dd02ee1b1c26c84e3157505de08f84a70b5e283c53f8177145229ec1e48d5b034224620e6d0870d8e26220c4c051130e01444fb84210b5e129c08f88a300a2177456a80cb0b16) (ReplayFast.packedGroup 6 0xb1c53f814b14be016c0558a8101821c342f887070dc600b4818803914f629e47bf816d14ee0dd42858989061a28a40b48725150629f462e813d04361f34702416d93120b1c53f805b01562a04060870d0be200b4160876f061a3e9c2ef8a8302d239f42ae891f19aa098c05b83b302e206ba0b4d031007229ec1638a7f0a16143c170414b82960d6c53c414b9312016c0558a8101821c1c367802d20620c345148f7f00f212bc76d81c9070229f2055cf7f2062237c2f182c714fe02ac1ad814b145229e4272843b0bb601e45418b4914fa22941158f51048102ae52f85db15060b1c53f803914f6178c53b83c900b6237c214892314e629e42c780ab09ca05a453e4039a0620b1c53f816d0a1a29f401c82d914f105b67d3903100b60abc1018a810b3e05b454182c7007229e453f825b1d2a1c7c368826114fa08240d64261892a0ac2104c16d15060b1c25a8a7f09d6152446f84df0c7a08245d2425b80b60abc18d8e1b14fa0984131825a84c30b1c53f805b055e05b454181ad835a237a12dc05b05820bf41638a7f02da2a0c157831b1c3629f4248830b043613d437087211fc605c4190866d0dc61bdc3b782390aba137c46f4239816e0ecc136420382da2a0c02d82c1058e29fc3b780c1123e1c3418d85f11f4e0bf415782031292386c185851114f9080e7ca817101623e5c131828f076606be146832082db176c54085870bb62a0402d82c714fe00b4795816d00b626241638a7f061a28a44e3896b14f900e602d82c1058e29fc24684d7131206bc54080c10b0e356c38183130e1a17c411c80391fca157405b820304c233f211cc239150626241638a7f00b60c4c4a4850d14fa271c7d241af835e08e61638a7f094e12d42de82d304b608e446f42d3858e29fc2c685131d2a0ee446f425b858e29fc28984d704b60b4c2ae425b858e29fc28984d704b6157c169c6f70d9e26240f688de84b70ecc0b8805b05821dbc13180b704da19b40a58320835f176c541416d9a1e25220b4c2c714fe26241898949061a28a47bf8725027a142c8158a748197124c57b84cc80b70b1c53f80cb02d22a042ed8a8302da142c287851314fa29ec24a83dd181a016a0b6c1691502032c2148a730bb62a0c2f18a7711be2c6c39085f102da29ec2cd8fa70926024c1a98b91199a13bc2c0416d858e29fc26f837506b6297a0b4c0cb023e26241868a2905a640c2065ca7902be2a0408f8169150605b453d849b058e29fc27189f90b1616cc38685f1019601444c4831312920c34514813d045623e40f881ae82db0b1c53f84e313f2162c2d9870d0dbe190c46f416982be2a0412d8a7882bf176c2f18a8313f2262453b843b08522014539831502d20ab443f813d145102ce15584d70b2a079c0b681cf03da352c05986cd080a057a170c72514f90b1e2ee90310bca2a0c53b82c708ae29d44c4830d145204f47be42c78bc22a0454182c714f6237c2708cd51e22142c59f831b1bd63e9a16ccfa705a73e7c7bf42c78bba26241638a7d1f4e0c0468642c79f4e40c42758a8313120b4c53c848f0bc20b1c5768a8085a713ac07f85e115020a8408f42c7839e237a0b4ca730d5229d2045c86112d9018e0b4826300c618b404540a7854216bc16382a1027a029a165c5e500610b1e03d8030858b199c6fd83f0857b07544f242b1979a03f41ad900714790a861af82b100b20a8442182af1cd6199c6fd83f1027a215a158c49306a60a4c42f8d2885430d7c1ad82b10bba0a82082c53d09260abc19581051cd50a864cb82b1011216a415082af18ba39ac0db80d51a5d0a8615089870573263c060802d0b5e3dbc0a88755029a045421e42b181820a844c787070d3a0ac424985a9057235442858f3c85730304383869d134e0fd41ea82a78a961602150c5df054e268415382a10bca265c060870519a61c1c357898d0572262a153c0c10e0e1a742ef82a7056217944cb870519a61abc15e82a7136e269c60880c0857b0ae487c89a8857311847d98b1f16023302158c9bf15b226d2153c35b0112075424982930b52311c1a98c76854325ec4ef429d8b5e00c2149c1d706d20222146c66d04d904ae017898a807f00fc0954289807e1dfa13bc03f063d09be01f8714811700fc045426d807e185a134c03f1a59097e1d385a683233d3c0c84125954204942ee8a9c824b2634831825f04d2151c1ad808903ae075449d8fd482430bb4090812502c509a6550906304be177c54b898d00aa09a413689c7145909b6516805509c6155462e82af044e3f5409c8a9b0d8e25ac53a8a9904e601d40748cdf0392048a134c30d1319097e55085db153d09761ad8ef684b7177c02a424ba07e2532124c2b90729042606e8108848f091c2d08599157a137c2d2857505e601346068b870a0a2cc465b42478b3222ba122ccb30976329a11cca7915060eb453d40b39ed2079c05942358456171a10cce41207507b626d8e5083d70d6c7668b2d0f1d074618d8dae835b137c37a41ab880e31e455e416f817214d202fc22705e90176115835b02dd00fe3ac8f5d03a208640d68791007e017c02e81ed0e0e1c143718cd3046a1e64718878d03d643ec18d891f1f2606aa11ac1ed0e0e1b8c3578219035a1e4401f805f03d60abc4e38c5d027a1e344b582270efa384c3c48e030f0a1dcc17a8e6a8433)) (q (ReplayFast.packedGroup 6 0xa4c26280570b9e070c04782a507f504fe01789de825700bc11589de809700bc025812b0a7a277c5d88f6e8257012c01785df023e1b9c0a58f6e8243030c0dc404b805e012c07fc11f0036030438386cf10623f62025c02f0096030e06189de809716bc0dc802f805e177402580f1023e16bc0598031092a387404987cf214e37ec6be8731200e150c0b38ef681e3047c27581510b5e08ec7cf822b0ebe01f45d182591d56245c052c2f3190e2f6c00082670366182a03ec06f00ea04e409a80a48097177c0178055083a012c01785df1086047c1ad82930112075426085cd08da0884717404b81fe00bc08f884306b600a403e81f9113216bc17980010bbe17740a8805b009602240e4812101c203c42c585b50e1e1b2438685f10e0e195c15582bf0e32118c2b880dd04ed04864b68105861a27ba07fc5df005e015420e407d805e047c059809f0a8a01f407f849507ba38bc116823304920da41c583eb01a6160207fc02f023e151403e85dd053901f604f8bbf044a3b5c4458fb50f1d00be2ee802f0b5e03fc4e38031005e31742ef822f027a271c157832b0b5e02cc24a8c0915fa02240828ea500fa0b1207fc0ff06b6037a083c02d13c503fe2b88fa70bbe03fc070802f005a02cc363841d01821c3c364870d0be200b423183c91ec241b41ba8ba903ba114c0c3850b050e0cc419983dd1d1206dc12881771dc903fe04480de805f177407f835b005e04540a881070bbe118c2b881210572100409541078656041a090c0c1061a1c3c364870d0be200b407084630ae21d8c13b410781fe041c1ad808903aa00bc2ef80b318ba0abc0a58945045e09440fd812081ff030438786c90e1a17c438386af005a177c05985dd01be0cac09e80ff02062b5c55181dd0792299a081c039005a1b1a07fc10701be027662e8227013900be01c80c10e0e00bc09e85bd12e20492017c02f01bf00b47d386c7083900be2d785df005e10f2061c9c71edd02ce2ef85a500b61694059805501fe264405985a500aa03fc55180b30b0616d4383869d1aca02cc2d2805501fe0c5418685a301862c1c524813d113d030e05985a500aa03fc18a80df0b0616d40618a67061a15542de8f5b024a040c09f8627027a21da09fc7050cc20aac28c814c8207168429d813d05a103fe06180b30b06168406f85b50e0e1a742d2811f0b460fd41eb8a8b09ba2a1c48e8a6081bf168c83f80df07ae177454740df816603fc2d285a31fde1a741fb80df0bba2a74446830d027a28da07fc5a30bba2aa47058a8e8187160c05985b50e0e1a742d2811f018616f46b28124818715d42bb8d3b0ba638b2059c599133216642d08abd0b4a168c2bc80b30186040c58a8a1b12260c4c4b3835b15a60c34517816f01fe2cec09e850d09223dac5944103820616648004103818616642d28103027e16644d6413f827e030c05985990b422af42d285a30b0615e40b7813d13ce2b0c286849102860aac36e86ff0dca1b6c76786130711050e5098a17120e283209fc35b0165040e43c80ff10a5030e05985dd0b32169451188ed0b422af423880c281ff155412340b38166166455a40b3816603fc2cc85a1157a168c3c989e7020604f444d83d71141040e2cc85a1157a1e4c08183d713ad040e2cc85a3149902ce05985990b4a2c92059c5990b4a28242cc85a1157a02cc07fc59911dd028e07688ed0fb2051c167408193061c9a004cf6f0007040c2ee8003001203fc0bf89150bc2000c1e290dd001203fc49b808105f6020c55e811f0b5624346c282e8801302042f285dd000611bc051813f001236e41e285e102da0bec0418abd0036310421e818b002904fe2ee8003020643742f28db9078a3f0449b40a382f2179416b846f02da069a040c0030bba1794215846f028a2dca004c4cf078a36e2001d0dd0012020415787e90af6125c249800303ae30ec1a8400380060022040c00921ba020407f81fc8103002400180090bba028c2f0808082070adc5b940a383ae437414c824d06a621f42be85791a0d00260818093096643741a98009014634145b98ccd01aa3ab47358c0c814742e44918cd88013040c00485e1099e437c2b28081823e0bcc46488ee8013219c081835306b6024c2ee90dd0bca0204004887320f637e405d833d028633342f080a2801317740818081020612cc2ee835b055e008c86e8009027e13b42b283c6827f43541fd408186a6024c25990dd1a0a2b943a98b73199a09342f080d50b0216b42b382e3192e0202081c575092e040c43384930af615f41858223066a04fc2f08ff2827f047c043807b15ca0222081c5dd0bc2040c439857d09262dcc09c8ff3012a0302081c57d092615ec01185dd21ba179429485e108a2243c051c529011e0ca40518201035503c604588bc813301ec13580231dde0e0c0bf8ec31e6d02563828cd30e0e1b8c0ff8fd71fce3f62040c0810bc23322040cf6f010204fc5b940819ede178417d835b01e222142f281d5047614e43418f2d00722dcc1e285390a1617940818fbd012a0b0418a89b9025a02045a2802d11e9025604c87390ef6025204cc88f07ea1a6c3518cd30e1e030404c88b082db04ec5b941698ffa2dca0a5c2bd09260abc150829308f100e602d803914f640c40558a81029605a424982a101120a4c4c481d5061a28a4157825e82d3) (ReplayFast.packedGroup 6 0x33ca075c35f14fd034e258805e8197259469a40b796e21f62014c0b90bc21c5c4c5830d1456032c5448029151a2a3c0758a6111c213940698a930a1e04f43c380448053074c07580b90bc62a1c0c48a2b045604f4014898b01962a2454781d301d629844708b65016e139414386f71751032e0e980cb0e2e3e7c4d740cb8e2e2a3454780eb14c202e40658a87135e04f40228feb0bb62a4a075c0eb06b62a22075c8e11316034c54980b9061a0c4c18a80b71456252c44086f700f2178c2f08a87151e13945a4813d151a3f1c1158ba3075a0a1c545855f0a163d12069c5db0171032e2f180b8817f10bc02a40b9952202344038435152202e454480cb131600e40178a931ace158c38340b9840a252c4c5830d062a28ac4338880816f1b3c05c81ed1515023638b808d016e00e44d780c10e0e1a7409e8d65008902de05f80b7151102fe046898b0e2e0c34515811505422a2c4c580c10e0a334c38386e30b5e0c4c4a58f9f05f62a3429b80d2811b02fc544808d131502fe7ff80cb016e3abc01c40b78b5e02da046c059039227ec1af808d007102de4c58a910e2e045421780eb00aa252c060802d0e0e02fc54680b7067e0c3406b8a2b045601bc4938256817f2a44217805501821c1c367802d017e3aea069c4f71525003e7b0837517520efc132800e819700b427180550bca2a3a05fc0b7131502e605c8a91017e13942f08a8e817f02fc54381cf061a28ac35786cf1d760c4c546894b060208ac24d875f151e14245498eb706ee15b418a8ed1002e220205fc0b90bc62a4205cc1cf061a28ac36784a709ce3aec1898a8d12960c04115875f0e4a2a3c54989090a160ce4795831b050e084205bc1cf11c102c62ad8c92814743ec11580cf188a1f9203fc5af005e179a027c04f0089019e0b48f6e80572dc45f94017827a0112007cf6120da02dc0b5826880170114005806706be005c0178abd0bba387424a802b16e627c414f889d0002003c64a402b86be005c0598495012600940698c46802f0d4c00b8067092a024c70e802b0a0a140c0db8391198e01fc31c89630bce050405884950a0a38747458e890142094405f8e1d092a141412881b716d60d7c05c864d014502e60cc80a281633b5c0ec407f9c3a12540158505036e331c13e8145147100ae0158285002e28e405c807e8057005c24a80931c3a00ac2f285330c72371c0db8c43198e1144069814108ee104c623402b9c3a125442e8353002e024c0158631072213fc61985511a0a295c0808842805738742bb857f07de113c46390a6802f12540498e1d06ae0e344fa80f5036e310c0158e2d0282051400b886d04fd02ae03680b88017248c02280410015028e46480a28083270444a400b899e150429f8f2712462f9c70e84ef0c4a228c05585ef01621224242843910fa4314000800b1472032c020820d14b62e6408d8b6681971f6452586408163248c4518f2700ce179a020c041195102ae22884851b71019e033859b12460a0c06540678bb6178424a80931c3a019c6e38d6d0c61019e22784951c3a16e452a4045808a10a40588067024a01145428a95131a27f422c812110123424219815e80cf011421d8809024a019c5bc8a8480cf2a140928045152a263403384330155019e2c782c1022e3c0403380dd061a1a7407b8e4b0d8a09c42408b9f06420634336826e824310ec02240b18bc60112025c06f070101160228aa10bba02c2022c04b01622a7c090811f008a08ec0408a96808b012c54b8147027e02c454f8121023e16f4306835b1f3e125431a81c505e601144f988d703de224c0004147827e012c54f8121023e02c454b89fd06b6238c02285f5153104fe0258a9f0242047c058808112bd012e54f8121009602c2090d0790a8e02c44a6812109d6000c54b8121153e030438386cf025700b476d41218242220c0908a9f01621794040894d01d62a5a090c121153e02c42108a9b150a179454a85f70636263487d89728243048454f802d152e1b1c01c41218c1a219c2a340b181622a6c0928a9d153e02c408f80c10e0a334c38685f10582006c2c290551fda391c81b898d061a098c0b88779064219b411c40b182562a7454b80b1028e2a7c090805100aa138c16f85df0b662a8438686df13fa238c321816702f2126c2858ebd145a2bbc09f40b1953e2a5c2718a9f02422a5c02a82df1e56142c01885df154202c40bcca990e4a151a090c121152e04ae30690631f3e151a090c12b024a16f40908a9f01821c1c0168179039e26320bcc8c30ac623ea095c98d094e00c454f80c10e0a334c38386cf005a25cc255812b045643ec6a78aa082ef12546e383450351020624a808080e73cd4039822b07021b0c4b28d3282cf27f43218a98828f092c54e41438946009411882b501ea3e0209fc11f0d860e0410b866e816f02dc0c68482824310bc2f3405f855e169462e805f0b01040611290cf04ad03fe1ec892880bb3e7c02e406f80de01d487d82dd179a04e43b840878a1e021a061c22b03d5021e372871f12b5012e2f28054805f00bc061804b094e03fa025c1210bbe030c373802f0166030c08f804b1ede0cac1578945061604041138087028a231c11b83690cdd04860178130818700bc2d780c3024104ae2d789c70bba00c2061c02f018600bc7b7812b07ba17740178059027e)))) (q (q (q (ReplayFast.packedGroup 6 0x16c09c890500be0564218824280b7177c070404f8bba00bc0278421023e016c15083590112034c231811f01821c342f8801b146a020418689870faa264a040ca330faa289a02dc02f007e17744c8805b061a28c202dcab308422a241f981210202299a02bc03f0261014601f841c809f11ec373400f8c96014484a800f092a02ac5e6825d01f9003e02b909500a2000c476801b0476013c02d802f119a1d3c18a85b706b61c3438788f70be21b24007814c80af0d7c028404f80a2425402d80810476013c02b80ab0036000c6b388ed0e1a1c142f88cd3010e0dd404682890e8a0d643a3408d91fe0d6447940878102425402880570156000c476804f010d015e02780510102425402d804508ae015c00180f711da021e287835f11fd015e0228457220a2ec2027c0510102425402d8d1b00ae1254055804e80af015c02880870112072402d8d1b0e1e1b2438685f10102161484a801b000623b4046874d132a23cc35b8276811b161402d8d1b0e0a334c040909500a2000c476845d010e006c38685f1047640e47f690371c8e04343a2845f079a098c134405780a2021c044805b1a361c342f88081212a0c5404688bf008a015c00d8003132a40e4476408da202346a043c35b00a1020684a8081008a04f44244081810e016c22b808111fa014484a847b1a362c34383850b0d5e02341bb8444811b0d947178159109d021e6088d1a810301440448dfb212a016c23d884902b204f40de817680b7049c426803f11ce23942f288ed00b6192c11d85df212a3e7c060870519a61c342f8802d0e7e23c414488ea80d702042f3405b823e014432588bd212a0c547cf884c80a3239c01fc14700a2016c035857b07c60f8401f808d010e02fa01fc0e5039201ac0a3805b007e15dc02883e10afe044c4ed80bf005a0f7c2bd825504b2039403a8c0b038e127c49685dd0bca159423780e7132a26e413d40e7817e01ac01683d5039e0aec4748f0f11d500fe10d80e5007e02fc060805b00d60f84022814700a2044c38386e30e0a0f7c1ea80e7091e20ca073cdf5132a0aec01485890ae50396035805b07be051c0288113017e030438386af0d9e00b41f0804507aa3aec21780291aea2a9a05fc0bf00b501ae02d806b017d02a612a80a904b101ae0358087810e030438386cf005a294a035c05101ca19bc07381471dc6012c45c805b00a219bc01680c10e0e1b3c254848b028e16a419287290b02048c159807500d5039e1ff805a81cb030438386cf005a05aa046c8f91edd021e01689350181015673687fe807f0234028805b028e108401f84e300aa047c06082af0e0e1c3438486cf0d5e039475d8087039219bc538813d008a1dac2858ff508a6345453040e580a229ac02ac03f00b610bc0a385550b5e01544e385e6807f0144536805b0842039c02885e5064a00a40728a7114d229943b4803e81cf01442ee8a6c81cb016c01680be80b7040c02d81030d8e01542f28174811b01442b840878b0a021a03bc35501e901b6073885480a3014401680c10e0e041c87b87e700da0d64017805101821c1c01681470b5e01dc04681c921ed023603c8385121501de0a38359005e041c02880c10e0e0c3403686e3005a16bc06b80e501ce0cfc03b84390bcd01de0e4878f043601e41d58db310aa0ddc5df823f1c0a0522036c051028e01b40468076827f04e4850408d86b201e406087070d5e04f402280392116380a03fc13900f206ec591407786b2041c02880c10e0e00b45f98077067e037401c407780a200b40a3806d06b2041c18680770b0a3a045f981c9039e1e3c0a488d5168e01141ae834f045233ea03bc10700a20304383814700da0c345f98359005e1a740168a4701ba0b546898e81008a260452e406d820e014403b835900da01fc18a80c10e0e1a7401c87c71c9e1094046407786b221c4083406d86b204fc2f2810710e2041c02880c10e0e00b40a385af067e07247b7822b055e0e0418084a105f601dc0a1806d16ae333c1a8843c8293073c46d413f820e014406087070d9e00b47ec87e71d7504ae1ae8c46820f014409581070292061c083812b00a2051c09f838d00f605e42ee8b4d07ce0d7418c8c431c5a27140ab8de71a3a15d404f833505d904fe0288107030e051c0958167084200bc4c7813f1fad059e028812b020e061c0a385dd008a263c06087070d5e059c09fc13f063643ec7b741878bca041c095814900a105e61148402829305247b741078256014406087070d9e00b40a381070bca22940b5c1c9095d041e0a3812b00f2014406087070b5e263c0b585bd027e179c18d8ed521f60d647d3810712e20f5402283e702ad05ae0a3812b00a203043838981008a25c40b58359136905ae1ac802e8257014406087070d9e04ac4ca41679aee26fa0a4c99701821c342f887070d9e00b40a3822b12ca342c03689c70942052466780190ffe003424584ab039209541438fe5133e3f5a09fc0c10e0a334c016891f1a3e3edc285813e82bf11440224147828e129c2d782ca828f051c01789a113be40c4421805513b203048808016828f10bc21089df1086074c00b8e0b13b105062f29070810304f4040413f92ea011204cc09915cd049609c822b047a03f4283803509362faa090c3c91442011408dc13d026104061ac8a7881ef006c66a40f586ce) (ReplayFast.packedGroup 6 0x8c1d5401b8122108400d809500920d7c002848f0062014401f8029055604f4022808b0cc9006e048835f0092001424780a908420abc09e804501120f6c00d803100b2022c2c78d931bba1ac415d86cb0959006e0228049008e006c02f86b30d6a163c1bc86e10e4617144f484f88153108405c4005800a2ad2053c005102902560028194808f00140234093800a2af2048c005213d02360028a80811700144694089800a101a043c00515d502160029092810300148004073800a3fca035c0051629019e0028aaa80c70014563405f800a268a02dc00515a101660028a6e80af00145704051800a2662024c005158500fe0028a0880630014565402f800a2b8a016c0051609006e00289ec802b0014477400f800a2c0a004c30714890016002835f005d001600280311f4d001600280c10e0e1a74016802f00362dcc6b2813b00890016004802f092a00141ad808913e216bc1798001001e00540f38031020a022a00ac009005a00bc24a800500360d6c04489f10b5e0bcc00080150c6a09340188337001e2d0c042402f807e00c420e402d8062210a00ac0311086006c01780050012003c2d7801505e60d640c8811306be2d6c7da8bbf0b9233d200ac02f06be00bc00d85dd00120d6408983610b5e10d417d85a5005a177c2108005001e005402481cb1d5a08a40ef8b5a80930a943118c070fbd00c600d80090092177401889c701e100c6024802f0bba16bc1af80308093006c004804900b201447cf813d06b605dc1188489162101462d7801b001201247cf806a809f30340fe86f32059012602d85af000a00fc0248191001e0bcc5578ec71401012600d80050012013c2f280510456012c4b28139009101462d782cb009f002401f80050036030438386af00b604f4115804b00de01144b28d0b174604e40248cbb0a6625e4283836106ee380c2228afb08ae29da024c00d00861dc200dc05713be006c033800880370d6c02b400580a2002424d80050092020402780fd0602006c03986bd1ea20ad43b2404f8012020424d83010456013c01f801b03e2046c47c404f81520022024c0091146001600282af0101001600d8049053a013c0248005003600242f285a9093616042ee83d50182017c053878a809f0014004849b0b5216041ea80c10e0e1abc00d803f06b200bc0318531169a17945d58377009e0112031c04900360a72024c06306b200240318005093616a42c0834f009203541f840638012126c2d480810b022f3407e80630695020601f801b0839018e80380fc80bf1c3c364870519a61c1c357803f008a060c2208377169a37b42858df316722b6c7b08b4a809f060c220404982f204aa002c0090092017c040800509363b7c0229073005e426c2d4858107aa0304383869d003600fc0318087011e033c0278079052e035c0708d1314a22bea043c00900be0204031849b1dbe41cc84d80870456053a027c02f0e0a334c38386af007e013a043c009005e16bc6b085e68103126c048809b044a232a031c0090092017c24d907300361794002803f083a04c4039806f033210e47b3405f8012126c00d90731dbe16a42c083d50b5e017c165803f208d017e004849b008a00bc060801b007e294455b40498092014600d805a8093002424d8edf20e62d3c024404f8e82257407040498012126c47c80df0037006c0d182a08083109c20b82fb0e01006e00480410036142c267401b809e00245c8835f003601445b9835b0ffa00bc50a85b50e0e1a740248997061a24fc521404980120d7c0178b91003628542da870d0be201445b9835b0ffa010400784e90aba157c1438291119216bc17b8115050e0024007812f025204b426782150ff201245ae8541076235740aa806312a10146004804f0082003c2d7829f05e62322027c00909362e446b080931afa2e446b08531049a159a00dc1bf036a22ca004c05f009e006c02880090dce000c1ad89770ae2038451a835f1f4e3fdc0b680448013017c00d805100121b9a02fc04f1c56006e02f804f0102006c7eb813d12ed020608f8051003617940278081054229c402280c10e0e1b8c5648abf20962b12040c051011202040eb81d50036021c0278fd6810f006c027805112ee0abc09c87568103006c02789a08037021c0408f6f023e0144040801b1ace013c157814b0129020602885e500be02240e485850102265c21c80eb0d6e204a040c051023e1794040808d085e109421c8051010e16bc17d811f00be02240eb84890156031c07740ab80a2022400d8d670e0a334c2c2804f02c635fc6038b7117e60abc09e830b211a1cb2046c01b1ace1c1466980f71fda2ae2043c0510bca003c0a08087205e142c08f808d20820a82046cf83157240ba043c95502820144007832f023e254c040c4250541017e1ad805180ae013c01f8ab70b0a014408f80c10e0a334c38685f1058200fc00d800f15621e0c559810d206e391c7f6828b02e208e43368321007e1042028c5e500a1016e01f8ffa80a3047c027805b00a2017c04080c1011a021c00b408d807e2ada043c709007e115c0f280f31386021c2108acf06f22c5a043caf506f22b32040c11f055e026202dc03f061d013e02d804f0bbe017e01f8aa280b7177c08f802f0102016c02f804f01a60382040c05b13bd017e1ac866e80b7013c08f802f0b5e)) (q (ReplayFast.packedGroup 6 0x176c4d889eb13ba136c2148ab31376045c28588351422020a024c0030852000c01f803b006a176c02489970052012e01c8ac9204a281a024c9970006166c2ed80418072037418687d103a228da01fc433000500ee0018433000610a426f80350bb600ec545899309be00e40848abe8077000c21484e50bb600c44c884e51512139401c8109156d00d655484df09ca2a9455180318006166c249892309a227047ed401d803a428c41c401d88c20072017ca8b1432116450f402d8bc2000a011c4290005007622b88228037178c0014015962632b2008c58f1caa393a001c00300e5003e06a8060801b017c5b9400796f6303c08c8bf0800b12f45b240038122020400180050b4a0abc62e8227000e01d410f40078006177400380050b4a0abc00b8c5d043600342ef800f0a163fd422980990842089c09c832b00220074139843500950046002800318ba089c679800d0436005c09a80070bba177c007850b1fea114c04c842101d23ca40b1843521210036001809d000b001c27580030bba003400280790b96005c18383050021001600185df0006001c02885dd10ce005400b800500b20de4031806700720f6437586890d961a7c1fc8e7e802b219c002800700a2108400b802f00ce1154014400d800e000c2ee800d0436088c1138023049e177c00a802d0036114c0188099002d00c6229800700a2219c0028421005e005a016c00d0436088c1138023049a093c00a80030bba177c433800709d601442d085a30126005c00780890061006e006821b0446089c011824f002a000c00d85d8802b000c2ee8867000a001c247805106b202cc01685d90a1613d437280630d960052016c02d02c604e4036813e805b02f45a0402380fe001c001805110ce006c011802d002e00c62ee80310bb21684043809280630014229802f891e00fc02c802905560de42cb8d46805b177421085df1c02114c04c803a8047219c0028007091e003410d84f50dca1b2c00180510bba018c00acfc90029006e006821b0a16003e00185df10ce0014003848f09ea1ba435a801700ce01646bb903b01450036433830b01c640b46b480030bbe0c2c2be85790afe005c09a8867001a17746998d3519d630fc0b1400d813e09e42ec82f31e5238cc0418092800f000c2ee886704760544024875f138e08ac03e891b03220292001c0030bca04d400b8139000e0024182800f00920494035801b064e01bc5d18ceb02c6207c3b8800d0b52015477783fd00c207a4020401ba06a352401a400f8006001c004831b002e04d44338005001e40d4766801b0046107c04a805906f200c42878e471a624192011c48f0045006e00185e500c5003e2758007060a000c00480170bca006c20f85ab005e00b400783d900f500be2f2807900233b346a983ab14820042016c0030036107c4338005091e005c011c02d0a1e01641bc90690119006e01480070636005c80a8030800f000c011841f002e006c0018023083e005c2f28867000a001c185902d05520abc04a8077005e01247da806a805f123c36e86b119b60162003c003083e005c2f28867000a086c1158049091e01a400386e90dc21ad43908cdb00b600bc58f805680d3089c03b4023802e008c70d804900d201ee4338005091e005c00185e5011a02a4279906903620162034c3d90071008e00b808b0006005c2f280230d6201a4024812506ee380c01c40698d62336c02c81b1088d008e4338051055e00140348049091e008a034c6cb0cb2000c4338051055204d42f2800500d6072415f80d7011a018c06e8f69014e024c0ce900d00d101ae10b8380804700c4494803e80370f6c014400789ea37d40424003802e179c0118059000600c4433800500ce001c024848f00d61ac435986e11bea086c185805100360abc04680ff007d001e22b800306021dd46f590fb01260ddc28580071ff238a2035c3791c52112481d806b084229da016c02f00f600b201ac03512f102a6031850f006102262858049092213d403180670dd20164044868d06f20a1c7f48e0c814700e42108028813301641bc8063011a376435980670d161baa045c3d90119022604380d90dc61bdc031856100cd021e28680628047178400189ab0bba2b9c79b8022810b015c287802e80f70f641d14061887e0fc2022c1370089017e1f7804480972bc46d740478566034200dc5dd0bca006a01dc46d0089000e2ee800300761794023403b800610842f283070bba3584049804b065200ec5d18381053632ec75580a305e2141c1c8808918f100ee001835900960abc193832900de1fc4129803b00c2051411a8207036a03ec02f406180060d64025806f0fe20abc0b783291c99012e00185dd06b221cc83d804b00c204f477b815280c322143f8404b8bba0c1c05d808a80071774039813d060e01846b08093000611a4002848d04aa0a642f2831b009621f481a818501090186183800304b2018403d8049010e0114046805906f20862045c30510f9021e09e8072810b0aa415780870061000e2ee807b060e179418d800302d200c46b08093000a12340e4858d095a01cc366813d19a602142e2400380e604f403d81c90092000c0028045011a01641ec89b2810f01140448087012a1e9203dc07b0bca01cc08580c30131017e4648014808f01cc00dc421003601e4048807b08de) (ReplayFast.packedGroup 5 0x1164551401194ee20dc02a8011166900065578ca7005a09146598001096e00bc65a40178046005400b8111004e00640128752802f006c01b801f005a005c00a803f0062239401d804b11922d6c51f82531ecd012e606800504ea1be469a403b95520a7c0ed88b51cb6313a00bc01f005a005c467896d140e0054011803f0ff600a401c80311e0203740254017802e00fc01c4017803e00dc00d803b005a005401187d9102600a40288031102e203422c84e517e632cc5898016807700ec016801b022a008c026802900a200d481288f08077006c01d80150fe500ee45e802d132e00ec026c0231a8600a200fc01b002a008c01f806500de00a401c806d003e1fcc45e899300d20134156804f12f9007e03682ab1a121f64407806b009a079c2de804f003e1642036ca030ff625b42c9830d1e0227bc34d804f19a61a9c000840b097e2c6c036406580360194037c98f154a23944ff830d009a013c517406580460194037805111e101be01f8015004600a401c806b00db0144505404b80962802035c06900d6014440b406b8556165c07c8b690cc6014416481e7157d01a6028899a80cb11640144037807e00da019c1db006602d46274037803600dc481802d002a06940768049006201946018bed09be2cca032c01500c900de00d802d002a008c076804900ce016c3e484e510e2309401b898880b70694601805b17d9019e07681a503422d7c5f6406590e202b40e6803880c700b4554402f8a922e1c0178f2c80c30ba417182af1309000e066800280bf3bc4001405d8b3e000a02dc19b16bd01662dd8002806f1fcc06d87f700c900be0e081f2801b000c01b8caf00b6003462b8213172d003600185e1001a00c44998003006e10ec3ec8caf000208345cb400d8006176c0068cae802b10ec001400d800600dc2f18429005e167c21d87d900b2301c0c9801512860034153402f800610a42f18e611e9e000402e8c9117d60a945208cb1206a11dc25c82c3005e32b202ec003006e082c02dc43b0fb1016600180370bc2016200ac037003a005201bc003172e04542f0805d187a04746db8c01086e10cc21480c5030239d482f805b012e327c62b8bd902a20a94648820f006d01760018429224e000c08a82950866056a02dcb97022a06940768c3d023a300202cc0b51769015e6bb801680930b34024404b8d421b4c02540118a260042007c00f002d01560cf898e80a3176c001404b8ade196a024c1a511ba293a01ac0030bb600d401d803f0852012455d84db1566014402580388083000c2cf8040809731f4350869b20e22a3c23186e119a6017402582af15923f9c56040518006))) (q (q (ReplayFast.packedGroup 4 0x135c3108fd08007005c0018fa300160acc15780210055002e00b805d0c21000e00b803f0002129c02e800d0022000c1a2801906ba002a00cc01700ba0db401e8163066a0182008c03f034a014c434400b98ee1842001c00d001600b400084a7000642445b88163007a004457382a30065004600b805d007e0004253836d069219e45f94003807e005c02e802d0002129c23b80a102be439c6c781e100060abc02f8daf1a4e354c25280091b99003600b805d007e42840648610801700b404d801700ba250c15283350e9623240308021016d000e00b805d217e0abc04790ad204100060088029000200b40018abb001a204c0168017007e002c02089ea801b005c2a5802d00ba12540f98d54801700e4560851d022d000e01f8011005200b4001800d001600e408b850f1571002e01f880f00e200e2001c81700020044014802d0032278400589950a1a000c01a88f0801700fc4da835b0016269422a83c91a2d006601f8039061a3c0434d86ad1476015c7e8401180c62ab4014803f14ee00344c7801715b21a8434d86e119a60c345528aa709ee28ba006c017000200a402e84951c3a002c2a58b1308c235540068cb31d5602c2000ca89000200fc0168aaf08a62adc0088ab320a21c7434e8991003201c440d40199e0200e2000c001156e) (ReplayFast.packedGroup 3 0x260cb8016800b005c00080150006001402e81f7098e011c4918023007e043c85081e1043a001c4e7815f05ae0f140504007802a00b4021803d0246249c019881d000d001600b805d055e36bc6e28f568007005400b8001004600fc0be8c0700060abc805800507960d1c0074005802e0004011801502fa301c001900b124600b40058a3f00123d1400281588017005c0008023002a05f46038003201607d4193803f124600b40048f4502b22d940658d331ecd000e00b833b1b2207dc5d790088003008c00a8c07002e00b401f800100060d1c490821d03c60c6c005817d001e0a02005c1a50092014c3f9818f091a)) (q (ReplayFast.packedGroup 2 0x248c01f80ed00ce001402d80351736047462040058fe60584001c001000a005c02e8003002a008c0ae40058002005c00a8003005a0174160800502ca05cc0bf817b008a337409982a505c60b9c39482db124600fc850800716e2077c3ec801d0026306c5cc8c93015e3162002c003002e000400481f50009) (ReplayFast.packedGroup 0 0xb2014400d8015000600040168017034a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27775 : (runProg 6 (evenMask 217) (s27775,get4 s27775 0) p27775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h77 h84 h90 h96 h98 h100 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u98 Z1846 98) 100) 108)
  have u104 := (R u108 (R u100 (R u98 Z1855 98) 100) 108)
  have u116 := (R u108 (R u100 (R u98 Z1858 98) 100) 108)
  have u68 := (R u108 (R u100 (R u98 Z1859 98) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s27775 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4820,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R (R Z5437 u32 32) u96 96),Z969,Z969⟩,⟨Z2189,(R (R Z7132 u28 28) u104 104),Z2189,Z2189⟩,Z3357⟩,⟨⟨(R u7 Z304 7),(R (R Z4982 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R (R Z5615 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7643 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3665⟩,⟨⟨Z519,(R Z5156 u84 84),Z519,Z519⟩,⟨Z1458,Z5782,Z1458,Z1458⟩,Z2764,Z3837⟩,⟨⟨(R u71 Z748 71),(R Z5334 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1897,(R (R Z6808 u28 28) u68 68),Z1897,Z1897⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4443 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1049,Z5503,Z1049,Z1049⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z7252 u28 28) u104 104),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3427⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5027,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1231 u84 84),(R (R Z5631 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2550 121),(R Z7738 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩,⟨⟨Z575,(R Z5188 u84 84),Z575,Z575⟩,⟨(R Z1574 u32 32),Z5816,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2840,Z3884⟩,⟨⟨Z802,(R Z5366 u90 90),Z802,Z802⟩,⟨Z1928,(R (R (R Z6867 u68 68) u99 99) u116 116),Z1928,Z1928⟩,(R u121 Z3055 121),Z4551⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4895,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1079,Z5544,Z1079,Z1079⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7451 u28 28) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3517⟩,⟨⟨Z387,(R (R Z5078 u84 84) u90 90),Z387,Z387⟩,⟨Z1341,(R (R Z5647 u32 32) u96 96),Z1341,Z1341⟩,Z2634,Z3757⟩,⟨⟨(R u77 Z638 77),(R (R Z5222 u32 32) u96 96),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1659,Z5854,Z1659,Z1659⟩,Z2864,(R (R (R Z4138 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z853 65),(R Z5390 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),Z6900,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3232 u61 61) u64 64),Z4719⟩⟩,⟨⟨⟨Z247,Z4936,Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5599 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2413,(R Z7578 u28 28),Z2413,Z2413⟩,Z3572⟩,⟨⟨Z461,(R (R (R Z5118 u32 32) u84 84) u96 96),Z461,Z461⟩,⟨Z1386,Z5750,Z1386,Z1386⟩,Z2675,Z3801⟩,⟨⟨Z689,Z5288,Z689,Z689⟩,⟨(R u100 (R u98 Z1753 98) 100),(R (R Z6738 u28 28) u68 68),(R u100 (R u98 Z1753 98) 100),(R u100 (R u98 Z1753 98) 100)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5411 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z7022 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u128 (R u126 Z3301 126) 128),(R Z4761 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4830 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z976,(R (R Z5441 u32 32) u96 96),Z976,Z976⟩,⟨Z2207,(R Z7170 u116 116),Z2207,Z2207⟩,Z3375⟩,⟨⟨(R u7 Z316 7),(R (R Z4986 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1183,(R (R Z5619 u32 32) u96 96),Z1183,Z1183⟩,⟨(R u128 (R u108 Z2499 108) 128),Z7675,(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3674⟩,⟨⟨Z535,(R Z5164 u84 84),Z535,Z535⟩,⟨(R u77 Z1490 77),Z5791,(R u77 Z1490 77),(R u77 Z1490 77)⟩,(R (R Z2770 u118 118) u125 125),Z3860⟩,⟨⟨Z765,(R (R (R Z5342 u32 32) u90 90) u96 96),Z765,Z765⟩,⟨Z1902,(R (R Z6816 u68 68) u116 116),Z1902,Z1902⟩,(R u57 Z3021 57),(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4872,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R (R Z5511 u32 32) u96 96),Z1056,Z1056⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7275 u99 99),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3469⟩,⟨⟨(R u7 Z337 7),Z5046,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5635 u32 32) u96 96),Z1235,Z1235⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z7752 u28 28) u99 99) u116 116),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R u108 Z582 108),(R Z5193 u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1591,Z5821,Z1591,Z1591⟩,Z2848,(R Z3986 u90 90)⟩,⟨⟨(R Z809 u96 96),(R Z5374 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u98 Z1957 98),Z6886,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u121 Z3059 121),Z4595⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1087 30),Z5553,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2321 u13 13) u61 61),(R Z7491 u28 28),(R (R Z2321 u13 13) u61 61),(R (R Z2321 u13 13) u61 61)⟩,Z3524⟩,⟨⟨(R u65 Z421 65),(R (R Z5085 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R (R Z5651 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2657,Z3762⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R Z5237 u32 32) u96 96),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5860,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,Z2872,(R Z4150 u84 84)⟩,⟨⟨Z864,(R Z5395 u90 90),Z864,Z864⟩,⟨Z2044,(R Z6961 u28 28),Z2044,Z2044⟩,(R u128 Z3242 128),Z4745⟩⟩,⟨⟨⟨Z270,(R Z4943 u90 90),Z270,Z270⟩,⟨(R u7 Z1143 7),(R (R Z5603 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2426,(R Z7588 u28 28),Z2426,Z2426⟩,Z3598⟩,⟨⟨Z484,(R (R (R Z5122 u32 32) u84 84) u96 96),Z484,Z484⟩,⟨Z1391,Z5756,Z1391,Z1391⟩,Z2684,Z3808⟩,⟨⟨(R u7 Z713 7),Z5300,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1757 98),(R Z6761 u68 68),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u57 Z2939 57),(R (R Z4425 u32 32) u96 96)⟩,⟨⟨Z938,(R Z5415 u90 90),Z938,Z938⟩,⟨(R u121 Z2123 121),(R Z7043 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3318,(R Z4768 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4834 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z983,Z5478,Z983,Z983⟩,⟨(R u108 Z2219 108),(R Z7210 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3384⟩,⟨⟨(R u71 Z321 71),(R (R Z4990 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1201,(R (R Z5623 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u57 Z2518 57),(R (R Z7692 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩,⟨⟨Z543,(R Z5172 u84 84),Z543,Z543⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5797,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2828,Z3864⟩,⟨⟨Z780,(R (R (R Z5346 u32 32) u90 90) u96 96),Z780,Z780⟩,⟨Z1911,(R (R Z6837 u68 68) u116 116),Z1911,Z1911⟩,(R u57 Z3031 57),(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,(R (R Z5515 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u108 Z2281 108),(R Z7413 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3495⟩,⟨⟨(R u7 Z341 7),Z5056,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5639 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u98 Z2596 98),(R (R Z7762 u28 28) u104 104),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3737⟩,⟨⟨(R Z593 u68 68),(R Z5200 u90 90),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1597,Z5836,Z1597,Z1597⟩,Z2852,(R (R Z3999 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),(R Z5379 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),Z6890,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),Z4635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4918 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z5561,Z1108,Z1108⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7520 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3547⟩,⟨⟨(R u65 Z428 65),(R Z5092 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,Z5723,Z1374,Z1374⟩,(R (R Z2663 u99 99) u116 116),Z3778⟩,⟨⟨Z652,(R (R Z5241 u32 32) u96 96),Z652,Z652⟩,⟨(R u100 (R u98 Z1740 98) 100),Z5871,(R u100 (R u98 Z1740 98) 100),(R u100 (R u98 Z1740 98) 100)⟩,Z2876,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z882,(R Z5401 u90 90),Z882,Z882⟩,⟨(R Z2053 u36 36),Z6976,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u128 Z3247 128),(R Z4751 u84 84)⟩⟩,⟨⟨⟨Z288,(R Z4951 u90 90),Z288,Z288⟩,⟨(R u7 Z1149 7),(R (R Z5607 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2449,(R Z7594 u28 28),Z2449,Z2449⟩,Z3620⟩,⟨⟨(R Z492 u90 90),(R (R (R Z5126 u32 32) u84 84) u96 96),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5769,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,Z2738,Z3824⟩,⟨⟨(R u7 Z725 7),(R Z5318 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1788 u36 36),(R (R Z6783 u28 28) u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2947 57),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z943,Z5421,Z943,Z943⟩,⟨Z2131,(R Z7085 u28 28),Z2131,Z2131⟩,Z3335,(R Z4784 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4850,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z994 u28 28),Z5489,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2228,(R Z7228 u28 28),Z2228,Z2228⟩,Z3390⟩,⟨⟨(R u71 Z329 71),Z5018,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,(R (R Z5627 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u121 Z2542 121),(R (R Z7716 u99 99) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩,⟨⟨Z548,(R Z5180 u84 84),Z548,Z548⟩,⟨(R (R u30 Z1521 30) u32 32),Z5806,(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,Z2833,Z3880⟩,⟨⟨Z788,(R (R (R Z5350 u32 32) u90 90) u96 96),Z788,Z788⟩,⟨(R Z1921 u69 69),(R (R Z6845 u28 28) u68 68),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u121 Z3045 121),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4888,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u69 69),(R (R Z5519 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z7444 u28 28),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3503⟩,⟨⟨(R u71 Z362 71),(R Z5070 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u90 90),(R (R Z5643 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2620,(R (R Z7830 u99 99) u116 116),Z2620,Z2620⟩,Z3752⟩,⟨⟨(R u77 Z631 77),(R Z5204 u90 90),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R Z1602 u96 96),Z5842,(R Z1602 u96 96),(R Z1602 u96 96)⟩,Z2857,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z5383 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),Z6895,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u128 (R u108 Z3103 108) 128),Z4663⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4927,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5574,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2407,(R Z7528 u28 28),Z2407,Z2407⟩,Z3566⟩,⟨⟨Z452,(R Z5108 u84 84),Z452,Z452⟩,⟨Z1379,Z5741,Z1379,Z1379⟩,Z2668,Z3784⟩,⟨⟨(R u30 Z669 30),(R (R Z5245 u32 32) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 (R u98 Z1749 98) 100),(R Z6725 u68 68),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,Z2888,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5406 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3263 u125 125),(R (R (R Z4755 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z293,Z4964,Z293,Z293⟩,⟨(R u71 Z1165 71),(R (R Z5611 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2453,(R Z7615 u99 99),Z2453,Z2453⟩,Z3649⟩,⟨⟨Z503,(R Z5148 u84 84),Z503,Z503⟩,⟨(R (R Z1445 u84 84) u96 96),Z5777,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,(R (R Z2744 u54 54) u61 61),Z3829⟩,⟨⟨(R u71 Z740 71),(R Z5324 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1879,(R Z6795 u68 68),Z1879,Z1879⟩,(R u121 Z2957 121),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨(R Z964 u84 84),(R (R Z5433 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),(R Z7105 u116 116),(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3351,(R Z4798 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4827 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R (R Z5438 u32 32) u96 96),Z971,Z971⟩,⟨Z2200,(R (R Z7135 u28 28) u116 116),Z2200,Z2200⟩,Z3359⟩,⟨⟨(R u7 Z305 7),(R (R Z4983 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),(R (R Z5616 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7645 u28 28) u99 99),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3670⟩,⟨⟨Z522,(R Z5157 u84 84),Z522,Z522⟩,⟨Z1484,Z5786,Z1484,Z1484⟩,(R (R Z2766 u118 118) u125 125),Z3854⟩,⟨⟨(R u71 Z749 71),(R Z5335 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1898,(R Z6809 u68 68),Z1898,Z1898⟩,Z3018,(R (R Z4445 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4869,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,Z5506,Z1051,Z1051⟩,⟨(R u108 Z2271 108),(R Z7254 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3428⟩,⟨⟨Z334,Z5033,Z334,Z334⟩,⟨(R Z1232 u96 96),(R (R Z5632 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2551 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩,⟨⟨(R u108 Z576 108),(R Z5189 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1577 u32 32),Z5817,(R Z1577 u32 32),(R Z1577 u32 32)⟩,Z2842,Z3885⟩,⟨⟨(R Z805 u96 96),(R Z5371 u90 90),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),(R Z6882 u68 68),(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,(R u121 Z3056 121),Z4566⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4897,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u30 Z1081 30),Z5548,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R (R Z2318 u13 13) u46 46) u61 61),(R Z7471 u99 99),(R (R (R Z2318 u13 13) u46 46) u61 61),(R (R (R Z2318 u13 13) u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R u1 Z389 1),(R (R Z5080 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5648 u32 32) u96 96),Z1358,Z1358⟩,Z2635,Z3758⟩,⟨⟨(R u77 Z641 77),Z5229,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u1 Z1672 1),Z5855,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2865,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z854 65),(R Z5391 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),Z6911,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3233 u61 61) u64 64),Z4727⟩⟩,⟨⟨⟨Z267,(R Z4937 u90 90),Z267,Z267⟩,⟨(R u7 Z1137 7),(R (R Z5600 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2418,Z7579,Z2418,Z2418⟩,Z3574⟩,⟨⟨Z462,(R (R (R Z5119 u32 32) u84 84) u96 96),Z462,Z462⟩,⟨Z1388,Z5752,Z1388,Z1388⟩,Z2677,Z3803⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5292,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u100 (R u98 Z1754 98) 100),(R Z6745 u68 68),(R u100 (R u98 Z1754 98) 100),(R u100 (R u98 Z1754 98) 100)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4369 u32 32) u96 96)⟩,⟨⟨Z917,(R Z5412 u90 90),Z917,Z917⟩,⟨(R u121 Z2117 121),Z7024,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u128 (R u126 Z3302 126) 128),(R Z4762 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4831 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z977,(R (R Z5442 u32 32) u96 96),Z977,Z977⟩,⟨(R Z2210 u44 44),(R Z7192 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3378⟩,⟨⟨(R u7 Z317 7),(R (R Z4987 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1189,(R (R Z5620 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2507,(R Z7685 u116 116),Z2507,Z2507⟩,Z3675⟩,⟨⟨Z538,(R Z5165 u84 84),Z538,Z538⟩,⟨(R (R Z1495 u94 94) u125 125),Z5793,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2825,Z3861⟩,⟨⟨Z771,(R (R (R Z5343 u32 32) u90 90) u96 96),Z771,Z771⟩,⟨Z1903,(R (R Z6829 u28 28) u68 68),Z1903,Z1903⟩,(R u57 Z3022 57),(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1058,(R (R Z5512 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z7290 u116 116),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3471⟩,⟨⟨(R u7 Z338 7),Z5048,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R (R Z5636 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7753 u28 28) u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3722⟩,⟨⟨(R u108 Z585 108),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1592,Z5825,Z1592,Z1592⟩,Z2849,Z3990⟩,⟨⟨(R Z810 u96 96),(R Z5375 u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6887,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R u121 Z3060 121),Z4607⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5556,Z1088,Z1088⟩,⟨Z2332,(R Z7499 u116 116),Z2332,Z2332⟩,Z3525⟩,⟨⟨(R u65 Z422 65),(R (R Z5086 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R (R Z5652 u32 32) u96 96),Z1369,Z1369⟩,(R (R Z2660 u99 99) u116 116),Z3763⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R (R Z5238 u32 32) u96 96),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u65 Z1703 65),Z5861,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2873,(R Z4170 u84 84)⟩,⟨⟨Z875,(R Z5396 u90 90),Z875,Z875⟩,⟨Z2045,Z6965,Z2045,Z2045⟩,(R u128 Z3244 128),Z4746⟩⟩,⟨⟨⟨Z271,(R Z4946 u90 90),Z271,Z271⟩,⟨(R u7 Z1145 7),(R (R Z5604 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2438,(R (R Z7590 u28 28) u99 99),Z2438,Z2438⟩,Z3610⟩,⟨⟨(R Z487 u90 90),(R (R (R Z5123 u32 32) u84 84) u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1392,Z5759,Z1392,Z1392⟩,Z2719,Z3818⟩,⟨⟨(R u7 Z714 7),Z5309,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1758 98),(R Z6779 u68 68),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u57 Z2940 57),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z940,(R Z5416 u90 90),Z940,Z940⟩,⟨(R u121 Z2125 121),Z7050,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3326,(R (R Z4771 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4835 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,Z5479,Z986,Z986⟩,⟨(R u108 Z2221 108),(R Z7217 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3385⟩,⟨⟨(R u71 Z322 71),Z5012,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u32 32),(R (R Z5624 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2535 121),(R Z7694 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩,⟨⟨Z545,(R Z5176 u84 84),Z545,Z545⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5799,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2830,Z3866⟩,⟨⟨(R Z782 u32 32),(R (R (R Z5347 u32 32) u90 90) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1914,(R (R Z6839 u28 28) u68 68),Z1914,Z1914⟩,(R u57 Z3032 57),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4879,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u69 69),(R (R Z5516 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7420,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3498⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R (R Z5640 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z7766 u28 28) u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3738⟩,⟨⟨(R u77 Z626 77),(R Z5201 u90 90),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1598,Z5837,Z1598,Z1598⟩,Z2854,Z4013⟩,⟨⟨(R u1 Z823 1),(R Z5380 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),(R Z6891 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4639⟩⟩,⟨⟨⟨Z162,(R Z4919 u84 84),Z162,Z162⟩,⟨Z1114,Z5563,Z1114,Z1114⟩,⟨Z2401,(R Z7522 u28 28),Z2401,Z2401⟩,Z3550⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1375,Z5736,Z1375,Z1375⟩,(R (R Z2664 u99 99) u116 116),Z3780⟩,⟨⟨Z663,(R (R Z5242 u32 32) u96 96),Z663,Z663⟩,⟨(R u100 (R u98 Z1741 98) 100),(R Z6713 u68 68),(R u100 (R u98 Z1741 98) 100),(R u100 (R u98 Z1741 98) 100)⟩,Z2877,(R Z4254 u90 90)⟩,⟨⟨Z887,(R Z5402 u90 90),Z887,Z887⟩,⟨(R Z2055 u36 36),(R Z6990 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3254,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨Z289,(R (R Z4953 u32 32) u96 96),Z289,Z289⟩,⟨(R u71 Z1158 71),(R (R Z5608 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2450,(R (R Z7595 u28 28) u116 116),Z2450,Z2450⟩,Z3642⟩,⟨⟨Z493,(R Z5144 u84 84),Z493,Z493⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5774,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,(R (R Z2740 u54 54) u61 61),Z3825⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z5319 u90 90),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R Z1790 u36 36),(R Z6790 u68 68),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z954,Z5423,Z954,Z954⟩,⟨Z2136,Z7096,Z2136,Z2136⟩,Z3337,(R (R (R Z4786 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5492,Z1023,Z1023⟩,⟨Z2234,(R Z7238 u28 28),Z2234,Z2234⟩,Z3413⟩,⟨⟨(R u71 Z330 71),Z5019,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,(R (R Z5628 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u121 Z2544 121),(R (R Z7734 u28 28) u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩,⟨⟨Z551,(R Z5181 u84 84),Z551,Z551⟩,⟨Z1553,Z5809,Z1553,Z1553⟩,Z2834,Z3881⟩,⟨⟨Z795,(R (R (R Z5351 u32 32) u90 90) u96 96),Z795,Z795⟩,⟨(R Z1922 u69 69),(R (R (R Z6846 u28 28) u68 68) u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u121 Z3046 121),Z4523⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4889,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R Z5520 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z7446 u28 28) u99 99),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3505⟩,⟨⟨(R u71 Z363 71),(R Z5072 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1293 30),(R (R Z5644 u32 32) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2623,(R Z7831 u99 99),Z2623,Z2623⟩,Z3753⟩,⟨⟨(R u77 Z632 77),(R Z5205 u90 90),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R Z1603 u96 96),Z5848,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2858,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u65 Z847 65),(R Z5387 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R Z6896 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u128 (R u108 Z3116 108) 128),Z4671⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4928,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5578,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2408,(R (R Z7529 u28 28) u116 116),Z2408,Z2408⟩,Z3568⟩,⟨⟨Z453,(R Z5111 u84 84),Z453,Z453⟩,⟨Z1381,Z5742,Z1381,Z1381⟩,Z2670,Z3786⟩,⟨⟨(R u77 Z679 77),(R (R Z5246 u32 32) u96 96),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R u100 (R u98 Z1750 98) 100),(R (R Z6729 u68 68) u116 116),(R u100 (R u98 Z1750 98) 100),(R u100 (R u98 Z1750 98) 100)⟩,Z2897,(R Z4311 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5407 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 (R u126 Z3291 126) 128),(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4966 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1167 71),(R (R Z5612 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2454,(R (R Z7616 u99 99) u116 116),Z2454,Z2454⟩,Z3651⟩,⟨⟨Z512,(R Z5149 u84 84),Z512,Z512⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5778,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,Z2757,Z3830⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z5326 u90 90),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1885,(R (R Z6796 u28 28) u68 68),Z1885,Z1885⟩,(R u121 Z2961 121),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨(R Z966 u84 84),(R (R Z5434 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R Z7118 u28 28),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3352,(R (R Z4800 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4828 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R (R Z5439 u32 32) u96 96),Z973,Z973⟩,⟨Z2204,(R Z7136 u28 28),Z2204,Z2204⟩,Z3372⟩,⟨⟨(R u7 Z308 7),(R (R Z4984 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R Z5617 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u128 (R u108 Z2486 108) 128),(R Z7649 u28 28),(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3671⟩,⟨⟨Z529,(R Z5158 u84 84),Z529,Z529⟩,⟨(R u77 Z1485 77),Z5788,(R u77 Z1485 77),(R u77 Z1485 77)⟩,(R (R Z2767 u118 118) u125 125),Z3858⟩,⟨⟨(R u71 Z751 71),(R Z5337 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,(R (R Z6811 u68 68) u99 99),Z1899,Z1899⟩,(R u57 Z3019 57),(R (R Z4447 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4870,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,Z5508,Z1053,Z1053⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z7255 u28 28) u116 116),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3430⟩,⟨⟨(R u7 Z335 7),Z5042,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5633 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2556,(R Z7740 u28 28),Z2556,Z2556⟩,Z3715⟩,⟨⟨Z578,(R Z5190 u84 84),Z578,Z578⟩,⟨(R Z1578 u32 32),Z5818,(R Z1578 u32 32),(R Z1578 u32 32)⟩,Z2843,(R (R Z3923 u32 32) u96 96)⟩,⟨⟨(R Z807 u96 96),(R Z5372 u90 90),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6883 u68 68) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3057 121),Z4570⟩⟩,⟨⟨⟨Z88,Z4900,Z88,Z88⟩,⟨Z1082,Z5549,Z1082,Z1082⟩,⟨(R (R (R Z2319 u13 13) u46 46) u61 61),(R Z7486 u116 116),(R (R (R Z2319 u13 13) u46 46) u61 61),(R (R (R Z2319 u13 13) u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u65 Z415 65),(R (R Z5081 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R (R Z5649 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2637,Z3759⟩,⟨⟨(R u77 Z644 77),Z5230,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5857,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,Z2866,(R Z4145 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5393 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2023 71),Z6940,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3234 u61 61) u64 64),Z4736⟩⟩,⟨⟨⟨Z268,(R (R (R Z4939 u32 32) u90 90) u96 96),Z268,Z268⟩,⟨(R u7 Z1139 7),(R (R Z5601 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2423,(R Z7581 u99 99),Z2423,Z2423⟩,Z3575⟩,⟨⟨Z467,(R (R (R Z5120 u32 32) u84 84) u96 96),Z467,Z467⟩,⟨Z1389,Z5753,Z1389,Z1389⟩,Z2679,Z3805⟩,⟨⟨Z705,Z5293,Z705,Z705⟩,⟨(R u98 Z1755 98),(R (R Z6746 u68 68) u116 116),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u128 Z2913 128),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z919,(R Z5413 u90 90),Z919,Z919⟩,⟨(R u121 Z2119 121),Z7026,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 (R u126 Z3304 126) 128),(R Z4763 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4832 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z980,Z5462,Z980,Z980⟩,⟨(R Z2212 u44 44),Z7199,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3380⟩,⟨⟨(R u71 Z319 71),(R (R Z4988 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1195,(R (R Z5621 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u57 Z2509 57),(R Z7688 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3677⟩,⟨⟨Z540,(R Z5170 u84 84),Z540,Z540⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5794,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2826,Z3862⟩,⟨⟨Z776,(R (R (R Z5344 u32 32) u90 90) u96 96),Z776,Z776⟩,⟨Z1905,(R Z6830 u68 68),Z1905,Z1905⟩,(R u57 Z3029 57),(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,Z4874,Z35,Z35⟩,⟨Z1062,(R (R Z5513 u32 32) u96 96),Z1062,Z1062⟩,⟨(R u108 Z2278 108),(R Z7401 u28 28),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3472⟩,⟨⟨(R u7 Z339 7),Z5050,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R Z5637 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z7760 u28 28) u104 104),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3733⟩,⟨⟨(R u108 Z588 108),(R Z5198 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1594,Z5827,Z1594,Z1594⟩,Z2850,(R (R Z3997 u32 32) u96 96)⟩,⟨⟨Z811,(R Z5376 u90 90),Z811,Z811⟩,⟨Z1977,Z6888,Z1977,Z1977⟩,Z3069,Z4619⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5557,Z1103,Z1103⟩,⟨(R u77 Z2336 77),(R Z7502 u28 28),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3545⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5087 u84 84) u90 90),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1372,Z5711,Z1372,Z1372⟩,(R Z2661 u116 116),Z3775⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z5239 u32 32) u96 96),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u65 Z1704 65),Z5866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2874,(R Z4173 u84 84)⟩,⟨⟨Z877,(R Z5397 u90 90),Z877,Z877⟩,⟨Z2050,(R Z6969 u116 116),Z2050,Z2050⟩,(R u128 Z3245 128),Z4748⟩⟩,⟨⟨⟨Z286,(R Z4947 u90 90),Z286,Z286⟩,⟨(R u7 Z1146 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2439,(R Z7591 u28 28),Z2439,Z2439⟩,Z3611⟩,⟨⟨(R Z489 u90 90),(R (R (R Z5124 u32 32) u84 84) u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1393,Z5761,Z1393,Z1393⟩,Z2732,Z3821⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1763 98),(R Z6780 u68 68),(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R u57 Z2945 57),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z941,(R Z5417 u90 90),Z941,Z941⟩,⟨(R u121 Z2126 121),(R Z7072 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3328,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4836 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z989,Z5480,Z989,Z989⟩,⟨(R u108 Z2222 108),Z7224,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3386⟩,⟨⟨(R u71 Z327 71),Z5013,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1205,(R (R Z5625 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u121 Z2538 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3692⟩,⟨⟨Z546,(R Z5177 u84 84),Z546,Z546⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5800,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2831,Z3868⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5348 u32 32) u90 90) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1919 u69 69),(R (R (R Z6841 u28 28) u68 68) u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z3033 57),(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u69 69),(R (R Z5517 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z7421 u116 116),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3500⟩,⟨⟨(R u7 Z343 7),(R Z5066 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R (R Z5641 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2613,(R Z7767 u28 28),Z2613,Z2613⟩,Z3739⟩,⟨⟨(R u77 Z628 77),(R Z5202 u90 90),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R Z1600 u96 96),Z5840,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2855,Z4015⟩,⟨⟨(R u65 Z840 65),(R Z5381 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1987 7),Z6892,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4647⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4920 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5567,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2402,(R (R Z7524 u28 28) u99 99),Z2402,Z2402⟩,Z3551⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5105 u84 84),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1376,Z5738,Z1376,Z1376⟩,(R Z2665 u99 99),Z3782⟩,⟨⟨(R u30 Z664 30),(R (R Z5243 u32 32) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u98 Z1743 98),(R Z6718 u68 68),(R u98 Z1743 98),(R u98 Z1743 98)⟩,Z2878,(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨Z897,(R Z5404 u90 90),Z897,Z897⟩,⟨Z2083,(R Z6992 u28 28),Z2083,Z2083⟩,Z3255,(R Z4753 u84 84)⟩⟩,⟨⟨⟨Z290,Z4956,Z290,Z290⟩,⟨(R u71 Z1161 71),(R (R Z5609 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2451,(R Z7596 u28 28),Z2451,Z2451⟩,Z3645⟩,⟨⟨Z499,(R Z5146 u84 84),Z499,Z499⟩,⟨(R (R Z1443 u90 90) u96 96),Z5775,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,(R (R Z2741 u54 54) u61 61),Z3826⟩,⟨⟨(R u71 Z736 71),(R Z5321 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R (R Z6791 u68 68) u116 116),Z1791,Z1791⟩,(R u121 Z2955 121),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z958,Z5425,Z958,Z958⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R Z7097 u28 28),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,Z3339,(R Z4793 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4865,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z5495,Z1044,Z1044⟩,⟨(R Z2241 u99 99),(R Z7248 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3422⟩,⟨⟨(R u71 Z331 71),Z5021,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2547 121),(R Z7735 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z557,(R Z5184 u84 84),Z557,Z557⟩,⟨Z1566,Z5810,Z1566,Z1566⟩,Z2836,Z3882⟩,⟨⟨Z797,(R Z5363 u90 90),Z797,Z797⟩,⟨(R Z1923 u69 69),(R (R Z6854 u68 68) u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z3047 121),Z4527⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4891,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1077,Z5532,Z1077,Z1077⟩,⟨(R u108 Z2291 108),(R (R Z7448 u28 28) u104 104),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3506⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1305 30),(R (R Z5645 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2629,(R Z7840 u116 116),Z2629,Z2629⟩,Z3754⟩,⟨⟨(R u77 Z635 77),(R Z5207 u90 90),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R Z1604 u96 96),Z5851,(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2862,(R Z4131 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5388 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z6898,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3211,Z4679⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4931,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5583,Z1129,Z1129⟩,⟨Z2409,(R (R Z7547 u99 99) u104 104),Z2409,Z2409⟩,Z3569⟩,⟨⟨Z456,(R (R (R Z5116 u32 32) u84 84) u96 96),Z456,Z456⟩,⟨Z1384,Z5744,Z1384,Z1384⟩,Z2671,Z3787⟩,⟨⟨(R u77 Z680 77),Z5277,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u100 (R u98 Z1751 98) 100),(R Z6735 u68 68),(R u100 (R u98 Z1751 98) 100),(R u100 (R u98 Z1751 98) 100)⟩,(R (R Z2899 u54 54) u64 64),Z4314⟩,⟨⟨(R Z913 u84 84),(R Z5409 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2097 57),Z7003,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u128 (R u126 Z3292 126) 128),(R Z4759 u84 84)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4970,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1169 71),(R (R Z5613 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2463,(R Z7630 u116 116),Z2463,Z2463⟩,Z3661⟩,⟨⟨Z514,(R Z5150 u84 84),Z514,Z514⟩,⟨Z1447,Z5780,Z1447,Z1447⟩,Z2758,Z3833⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1893,(R (R Z6804 u68 68) u116 116),Z1893,Z1893⟩,(R u121 Z2962 121),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R Z967 u84 84),(R (R Z5435 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z2166 108),(R Z7126 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3353,Z4803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4829 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z974,(R (R Z5440 u32 32) u96 96),Z974,Z974⟩,⟨Z2206,(R Z7155 u99 99),Z2206,Z2206⟩,Z3373⟩,⟨⟨(R u7 Z314 7),(R (R Z4985 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5618 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u108 Z2487 108),(R (R Z7650 u28 28) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3672⟩,⟨⟨Z531,(R Z5163 u84 84),Z531,Z531⟩,⟨(R u77 Z1487 77),Z5790,(R u77 Z1487 77),(R u77 Z1487 77)⟩,(R (R Z2769 u118 118) u125 125),Z3859⟩,⟨⟨Z758,(R (R (R Z5341 u32 32) u90 90) u96 96),Z758,Z758⟩,⟨Z1900,(R Z6815 u68 68),Z1900,Z1900⟩,(R u57 Z3020 57),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4871,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R (R Z5510 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u108 Z2275 108),(R Z7256 u28 28),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3437⟩,⟨⟨(R u7 Z336 7),Z5044,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5634 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2560,(R (R Z7751 u28 28) u99 99),Z2560,Z2560⟩,Z3716⟩,⟨⟨(R u108 Z579 108),(R Z5192 u84 84),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1590,Z5820,Z1590,Z1590⟩,Z2846,(R Z3978 u84 84)⟩,⟨⟨(R Z808 u96 96),(R Z5373 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z6884,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,(R u121 Z3058 121),Z4587⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4902,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1084 30),Z5550,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),Z7490,(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5082 u84 84) u90 90),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1364 u28 28),(R (R Z5650 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2652,Z3760⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R (R Z5236 u32 32) u96 96),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5859,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2868,(R Z4149 u84 84)⟩,⟨⟨Z859,(R Z5394 u90 90),Z859,Z859⟩,⟨(R (R Z2024 u99 99) u104 104),Z6960,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,(R Z4942 u90 90),Z269,Z269⟩,⟨(R u7 Z1141 7),(R (R Z5602 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2425,(R Z7586 u116 116),Z2425,Z2425⟩,Z3579⟩,⟨⟨Z477,(R (R (R Z5121 u32 32) u84 84) u96 96),Z477,Z477⟩,⟨Z1390,Z5754,Z1390,Z1390⟩,Z2681,Z3806⟩,⟨⟨(R u7 Z710 7),Z5296,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1756 98),(R (R Z6754 u28 28) u68 68),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z926,(R Z5414 u90 90),Z926,Z926⟩,⟨(R u121 Z2121 121),(R Z7034 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 (R Z3315 u96 96) 128),(R Z4767 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4833 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z982,Z5468,Z982,Z982⟩,⟨(R u108 Z2216 108),(R Z7205 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3382⟩,⟨⟨(R u71 Z320 71),(R (R Z4989 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1198,(R (R Z5622 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u57 Z2512 57),(R (R Z7690 u28 28) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨Z541,(R Z5171 u84 84),Z541,Z541⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5796,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2827,Z3863⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5345 u32 32) u90 90) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1909,(R (R Z6832 u68 68) u99 99),Z1909,Z1909⟩,(R u57 Z3030 57),(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1064,(R (R Z5514 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7412,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3475⟩,⟨⟨(R u7 Z340 7),Z5054,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R (R Z5638 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3735⟩,⟨⟨(R u108 Z591 108),(R Z5199 u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1595,Z5831,Z1595,Z1595⟩,Z2851,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5378 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1981 7),Z6889,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3071,Z4623⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4911 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5559,Z1105,Z1105⟩,⟨(R u77 Z2339 77),(R Z7512 u28 28),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3546⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,Z5719,Z1373,Z1373⟩,(R (R Z2662 u99 99) u116 116),Z3776⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R (R Z5240 u32 32) u96 96),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u100 (R u98 Z1739 98) 100),Z5868,(R u100 (R u98 Z1739 98) 100),(R u100 (R u98 Z1739 98) 100)⟩,Z2875,(R Z4185 u84 84)⟩,⟨⟨Z879,(R Z5399 u90 90),Z879,Z879⟩,⟨(R Z2052 u36 36),(R Z6972 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u128 Z3246 128),Z4750⟩⟩,⟨⟨⟨Z287,(R Z4949 u90 90),Z287,Z287⟩,⟨(R u7 Z1148 7),(R (R Z5606 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2448,(R (R Z7592 u28 28) u104 104),Z2448,Z2448⟩,Z3613⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5125 u32 32) u84 84) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1430,Z5766,Z1430,Z1430⟩,Z2735,Z3823⟩,⟨⟨(R u7 Z723 7),(R Z5317 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u36 36),(R Z6782 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2946 57),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨Z942,(R (R Z5418 u32 32) u96 96),Z942,Z942⟩,⟨(R u121 Z2128 121),Z7079,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3333,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4837 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z992 u28 28),Z5486,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u108 Z2225 108),(R Z7225 u116 116),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3388⟩,⟨⟨(R u71 Z328 71),Z5015,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1207 u32 32),(R (R Z5626 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2541 121),(R Z7703 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3694⟩,⟨⟨Z547,(R Z5178 u84 84),Z547,Z547⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5803,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2832,Z3875⟩,⟨⟨Z785,(R (R (R Z5349 u32 32) u90 90) u96 96),Z785,Z785⟩,⟨(R Z1920 u69 69),(R (R (R Z6843 u28 28) u68 68) u104 104),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u57 Z3034 57),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u69 69),(R (R Z5518 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7442 u116 116),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3501⟩,⟨⟨(R u7 Z344 7),(R Z5067 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R (R Z5642 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2619,(R (R Z7768 u28 28) u116 116),Z2619,Z2619⟩,Z3750⟩,⟨⟨(R u77 Z629 77),(R Z5203 u90 90),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R Z1601 u96 96),Z5841,(R Z1601 u96 96),(R Z1601 u96 96)⟩,Z2856,Z4030⟩,⟨⟨(R u65 Z843 65),(R Z5382 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),(R Z6894 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4659⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4924 u32 32) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5572,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2404,(R (R Z7526 u28 28) u104 104),Z2404,Z2404⟩,Z3564⟩,⟨⟨Z440,(R Z5107 u84 84),Z440,Z440⟩,⟨Z1378,Z5740,Z1378,Z1378⟩,Z2667,Z3783⟩,⟨⟨(R u30 Z666 30),(R (R Z5244 u32 32) u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u98 Z1744 98),(R Z6720 u68 68),(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2884,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨Z909,(R Z5405 u90 90),Z909,Z909⟩,⟨(R u57 Z2086 57),(R (R Z6994 u28 28) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3257,(R Z4754 u84 84)⟩⟩,⟨⟨⟨Z292,Z4960,Z292,Z292⟩,⟨(R u71 Z1163 71),(R (R Z5610 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2452,(R Z7603 u116 116),Z2452,Z2452⟩,Z3647⟩,⟨⟨Z500,(R Z5147 u84 84),Z500,Z500⟩,⟨(R (R Z1444 u84 84) u90 90),Z5776,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R (R Z2743 u54 54) u61 61),Z3827⟩,⟨⟨(R u71 Z739 71),(R Z5323 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,(R Z6793 u68 68),Z1871,Z1871⟩,(R u121 Z2956 121),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z961,(R (R Z5432 u32 32) u96 96),Z961,Z961⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7104,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3341,(R Z4796 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4867,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,Z5502,Z1046,Z1046⟩,⟨(R u108 Z2269 108),(R (R Z7250 u28 28) u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3425⟩,⟨⟨(R u71 Z332 71),Z5023,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5630 u32 32) u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u121 Z2548 121),(R (R Z7736 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5185 u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1571,Z5815,Z1571,Z1571⟩,Z2838,Z3883⟩,⟨⟨Z799,(R Z5365 u90 90),Z799,Z799⟩,⟨Z1924,(R (R Z6866 u68 68) u99 99),Z1924,Z1924⟩,(R u121 Z3048 121),Z4539⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4893,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1078 30),Z5534,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2295,(R Z7450 u28 28),Z2295,Z2295⟩,Z3515⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z5077 u84 84) u90 90),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5646 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2632,(R Z7852 u116 116),Z2632,Z2632⟩,Z3756⟩,⟨⟨(R u77 Z637 77),(R (R Z5209 u32 32) u96 96),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1605,Z5852,Z1605,Z1605⟩,Z2863,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z851 65),(R Z5389 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1997 7),(R Z6899 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3231,Z4711⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4932,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2411,(R Z7568 u28 28),Z2411,Z2411⟩,Z3570⟩,⟨⟨Z459,(R (R (R Z5117 u32 32) u84 84) u96 96),Z459,Z459⟩,⟨Z1385,Z5745,Z1385,Z1385⟩,Z2673,Z3789⟩,⟨⟨(R u77 Z683 77),Z5286,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u100 (R u98 Z1752 98) 100),(R Z6737 u68 68),(R u100 (R u98 Z1752 98) 100),(R u100 (R u98 Z1752 98) 100)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5410 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),(R Z7016 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u128 (R u126 Z3293 126) 128),(R Z4760 u84 84)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4981 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1171 71),(R (R Z5614 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7631,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3663⟩,⟨⟨Z515,(R Z5153 u84 84),Z515,Z515⟩,⟨(R u30 Z1449 30),Z5781,(R u30 Z1449 30),(R u30 Z1449 30)⟩,Z2761,Z3835⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5331 u90 90),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1894,(R Z6807 u68 68),Z1894,Z1894⟩,(R u121 Z2963 121),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R Z968 u84 84),(R (R Z5436 u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 (R u98 Z2177 98) 108),(R Z7128 u28 28),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,Z3355,(R (R Z4813 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27775 ok27775)
