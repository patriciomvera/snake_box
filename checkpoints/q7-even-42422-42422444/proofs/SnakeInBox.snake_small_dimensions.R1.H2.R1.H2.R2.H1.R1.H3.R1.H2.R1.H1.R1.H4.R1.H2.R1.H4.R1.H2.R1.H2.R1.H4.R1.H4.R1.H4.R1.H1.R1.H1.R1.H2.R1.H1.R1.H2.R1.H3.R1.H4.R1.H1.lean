import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s39409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 10625612834976808763408) (lf 7896161312436369653788) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 127007486189767) (lf 8412697199984778100822) (lf 127007486189767) (lf 127007486189767)) (node (lf 129757741859012) (lf 999900283352629284) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 79791760605869320014209030) (lf 2684551179) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 981902372551442472) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 828753600028393480) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941677) (lf 891820483728162884) (lf 1941677) (lf 1941677))) (node (node (lf 3288473609) (lf 954848888546885656) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 7379562420672666271798) (lf 11879702701) (lf 11879702701)) (node (lf 52232775720983) (lf 6051225687487578062860) (lf 52232775720983) (lf 52232775720983)) (lf 136905708208312)) (node (node (lf 10330573015638421454868) (lf 1053958868151468056) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1441187619047702576) (lf 8486529200181396406336) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 999920078253801626) (lf 828759098526138390) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211559))) (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 8634112140179386712092) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 5682227753418909384712) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941383) (lf 101166210482214) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1155085) (lf 900805696441352220) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 7822239236948668891180) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 882806691161735176) (lf 13893198023) (lf 13893198023)) (node (lf 1076488969238724782) (lf 8781650087062056714310) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570224147) (lf 128649974317080) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 1026932877441138742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631447) (lf 891789697402585100) (lf 122609976631447) (lf 122609976631447)) (lf 3350935)) (node (node (lf 1286173) (lf 954848888546983964) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 8043744296414825070664) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 972859989864153110) (lf 14832738461) (lf 14832738461)) (lf 3522861))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 981884780365135912) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125765) (lf 8191020976244990836744) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500738633) (lf 101166479114282) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046286980775231620) (lf 954857688062918700) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 7896107278036934131756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698586323) (lf 891787498379329544) (lf 14698586323) (lf 14698586323)) (lf 1859795)) (node (node (lf 117108525670533) (lf 963870381587218456) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 8634058111277509328950) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882121) (lf 720657311219318804) (lf 66526426882121) (lf 66526426882121)) (lf 3244303)) (node (node (lf 121506840682637) (lf 7084369465202851627036) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571876035) (lf 1035944476218802260) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967054497) (lf 7969741125347505913888) (lf 14967054497) (lf 14967054497)) (lf 3522881))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 1026930672914726952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 828750301493461000) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207851638955) (lf 891820490707484740) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 1117002667811340360) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 8634031084182186917932) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400518164) (lf 6124985642184786214924) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16712130791)) (node (node (lf 118209782210711) (lf 963880277192015896) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356211759) (lf 1117004870659801152) (lf 35738356211759) (lf 35738356211759)) (node (lf 136903762026697) (lf 891794097059708948) (lf 136903762026697) (lf 136903762026697)) (lf 3162395)) (node (node (lf 10805829787) (lf 8633941003393546321948) (lf 10805829787) (lf 10805829787)) (node (lf 8412634141899923931268) (lf 1117019165116268646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 909815092638990368) (lf 15504007363) (lf 15504007363)) (lf 3293515)))) (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 9150539909450900865052) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023109831) (lf 8634103164865969160278) (lf 127008023109831) (lf 127008023109831)) (node (lf 129757741613220) (lf 891802891542118436) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 900799099506311300) (lf 13691314200) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736874783047434250) (lf 1026940568519524392) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062970472097415308) (lf 7969741112153366380552) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 972885277557784644) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 1035913683047514136) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 8043645207327418089526) (lf 11879686289) (lf 11879686289)) (node (lf 103367511432038939215151174) (lf 6125039685380314759180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 761917)) (node (node (lf 1269787) (lf 1035945568885194776) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 963882483865796680) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869909) (lf 891813891356016662) (lf 6241869909) (lf 6241869909)) (lf 3326247))) (node (node (node (lf 1597575) (lf 3228009) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 900814488306286632) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 7305541231908302716936) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846534) (lf 1071957877524906022) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9887652997286160605194) (lf 1116978478823964700) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 97318390292645) (lf 8633895976193365557292) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 972878683709308936) (lf 16040714439) (lf 16040714439)) (node (lf 15973843120) (lf 122052770775120) (lf 15973843120) (lf 15973843120))) (node (node (lf 10403111059) (lf 112161729118232) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 8043735279319965663286) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068439) (lf 6493929535256949604372) (lf 135804653068439) (lf 135804653068439)) (lf 3211529)) (node (node (lf 18143888187405) (lf 1053928081825529884) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 8412697192288196706376) (lf 15235326147) (lf 15235326147)) (node (lf 6376054863) (lf 7305631313796454940698) (lf 6376054863) (lf 6376054863)) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 112163071459368) (lf 56628540153895) (lf 56628540153895)) (node (lf 118760746303684) (lf 6493929528659879837704) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282128667113555558440) (lf 972878686393663536) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 385035) (lf 954863185621057590) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 9150485875051465343020) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 8781541966586139164680) (lf 14430134467) (lf 14430134467)) (lf 958549)) (node (node (lf 1237015) (lf 1116992771199516696) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 7822320312737077985344) (lf 16711688377) (lf 16711688377)) (node (lf 48933972287513) (lf 8191102047635353419796) (lf 48933972287513) (lf 48933972287513)) (lf 3178773)) (node (node (lf 990879889489035404) (lf 7896026204447548293148) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747322053) (lf 1026938376475672662) (lf 117111747322053) (lf 117111747322053)) (node (lf 14899970208) (lf 882806692772347936) (lf 14899970208) (lf 14899970208)) (lf 3227973))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 116561923440680) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314768067) (lf 8191075019440519381000) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 108863999836230) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 136353133158520) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 8486466138791496826924) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 7010429357724455305228) (lf 117112149942421) (lf 117112149942421)) (lf 16577781943)) (node (node (lf 963870386419851398) (lf 1117002666804314136) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309023) (lf 8486457142587358347328) (lf 4228309023) (lf 4228309023)) (node (lf 52233044189259) (lf 6125012669280108625942) (lf 52233044189259) (lf 52233044189259)) (lf 3293467)) (node (node (lf 10671579287) (lf 7896107269240841109532) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 8486466160781729382484) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 6494001601647080685604) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 864779649745649808) (lf 8634040082585348653084) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8486466157489772093574) (lf 9150639020528540401750) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 828759099599880230) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 106507) (lf 125353386082328) (lf 106507) (lf 106507)) (node (lf 15772000427) (lf 1035953265466703912) (lf 15772000427) (lf 15772000427)) (node (lf 6376005711) (lf 828755799051681800) (lf 6376005711) (lf 6376005711)) (node (lf 7449927727) (lf 909835981749305414) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715081) (lf 100059182333976) (lf 10805715081) (lf 10805715081)) (node (lf 1507492) (lf 7822320307239519846454) (lf 1507492) (lf 1507492)) (node (lf 119311441748119) (lf 828753600296828940) (lf 119311441748119) (lf 119311441748119)) (lf 7449862207)) (node (node (lf 10671595675) (lf 1053962166686400536) (lf 10671595675) (lf 10671595675)) (node (lf 869299194036617376) (lf 1053954476413370440) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14832853205) (lf 1071957876451164182) (lf 14832853205) (lf 14832853205)) (lf 3457321))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 10773096719422698307588) (lf 1026915279751708712) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57730333745221) (lf 5903624711100845686792) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720617126) (lf 891803991053746214) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112710479126669) (lf 13691314216) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739125901) (lf 7896071249239915102252) (lf 130303739125901) (lf 130303739125901)) (node (lf 184723389923344) (lf 7305766411889671651336) (lf 184723389923344) (lf 184723389923344)) (lf 974947)) (node (node (lf 1220629) (lf 1026915279751708696) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 9150539923744552026166) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 6051225691885624573972) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326217)) (node (node (lf 85837127663781805736280084) (lf 918828892452913180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161633475) (lf 8634103157169387765832) (lf 14161633475) (lf 14161633475)) (node (lf 14967070927) (lf 891797395594592282) (lf 14967070927) (lf 14967070927)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3473785) (lf 13221568645) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 1026926274868150312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118760746287240) (lf 7969669054559328321544) (lf 118760746287240) (lf 118760746287240)) (node (lf 13355938164705535475786) (lf 7969876242132420296752) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 647199) (lf 1053947875249963072) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 1026932876770050092) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 74773770665992) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147479)) (node (node (lf 47832447049751) (lf 963875879145439256) (lf 47832447049751) (lf 47832447049751)) (node (lf 1556634) (lf 8633977051981774651456) (lf 1556634) (lf 1556634)) (node (lf 14564384981) (lf 792714905257377812) (lf 14564384981) (lf 14564384981)) (lf 3211543)) (node (node (lf 4228128799) (lf 9150404801462079504412) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 1026940575498928218) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 101165808025632) (lf 6913040483) (lf 6913040483)) (lf 3227975))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 126457528238120) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058123378647646346) (lf 828752500516749320) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742765) (lf 111063023288394) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695919) (lf 981902375571374166) (lf 1695919) (lf 1695919)) (node (lf 26941189365801) (lf 8486484153190006341676) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330671253) (lf 666609716033650700) (lf 121510330671253) (lf 121510330671253)) (lf 66528440295513)) (node (node (lf 48929945346069) (lf 125358016593944) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575583) (lf 8412679173491640680512) (lf 12953575583) (lf 12953575583)) (node (lf 12765561280206010400794) (lf 7969714098252183502870) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3178785)) (node (node (lf 14966579351) (lf 9150485866255372320796) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 8486484175180238897236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930162274341) (lf 8191102056431446442020) (lf 59930162274341) (lf 59930162274341)) (lf 3375445)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8634058096983858167836) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 9150639028225121796196) (lf 48933166964805) (lf 48933166964805)) (node (lf 108203214755541699262988326) (lf 855785095410728998) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155211) (lf 128651921014808) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 1117021358502264872) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 7305703361494888349704) (lf 7449731147) (lf 7449731147)) (node (lf 16040943791) (lf 999907975236288582) (lf 16040943791) (lf 16040943791))) (node (node (lf 1204243) (lf 116553870016536) (lf 1204243) (lf 1204243)) (node (lf 12349374612) (lf 8633977046484216512566) (lf 12349374612) (lf 12349374612)) (node (lf 135804250415303) (lf 7969759128750899150860) (lf 135804250415303) (lf 135804250415303)) (lf 3187075)) (node (node (lf 10671579283) (lf 1117021358502264856) (lf 10671579283) (lf 10671579283)) (node (lf 106115221553312) (lf 8412670170690432434248) (lf 106115221553312) (lf 106115221553312)) (node (lf 1810637) (lf 891795194960723990) (lf 1810637) (lf 1810637)) (lf 3244331))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 864791188308672552) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 7231790284410349322248) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731273498665) (lf 999890383721447462) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 6346382602072256233604) (lf 126452897726504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 8633941012189639344172) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 7969876220142187741192) (lf 5839167571) (lf 5839167571)) (lf 679987)) (node (node (lf 10537312403) (lf 864791188308672536) (lf 10537312403) (lf 10537312403)) (node (lf 855785096552431766) (lf 8634040096878999814198) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 6125039689778361270292) (lf 1777753) (lf 1777753)) (lf 3260685)) (node (node (lf 86322065875085) (lf 8412490002516081475612) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953868501719538221060) (lf 9150639012831959007304) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 122610245099727) (lf 738678306798600224) (lf 122610245099727) (lf 122610245099727)) (lf 3350935))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 112163608395816) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094792527882) (lf 7305604282303086018568) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 130307900137643) (lf 972874283515314224) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187975) (lf 963880280480464968) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 7896161321232462676012) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632900) (lf 5534689831825006821388) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974903)) (node (node (lf 84023517546408279848181766) (lf 1053947873035026456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362575917) (lf 981896881838440512) (lf 4362575917) (lf 4362575917)) (node (lf 16711885015) (lf 7305793440084505690132) (lf 16711885015) (lf 16711885015)) (lf 3326231)) (node (node (lf 6375596059) (lf 7896071240443822080028) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 1035953272311824484) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772459235) (lf 8191237162221244547104) (lf 15772459235) (lf 15772459235)) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 100064618266635) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 981901273039798312) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 738665112659066888) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 130854232637544) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731789) (lf 819740897712504856) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 8634103141776224976940) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990909030104334484) (lf 8781316788803793485836) (lf 990909030104334484) (lf 990909030104334484)) (lf 1693419988130267224)) (node (node (lf 18143619751945) (lf 963886874261880856) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292319) (lf 8412697187890150195264) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 828753600967917590) (lf 122610245066907) (lf 122610245066907)) (lf 3326241)) (node (node (lf 35736342732825) (lf 1026932875696308252) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 8634103163766457532500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076771388835266596) (lf 828759099465662500) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490133))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 8043735265026314502172) (lf 106113677910173) (lf 106113677910173)) (node (lf 127008023060679) (lf 8486484176279750525014) (lf 127008023060679) (lf 127008023060679)) (node (lf 129757741858980) (lf 101166076461092) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 110510650499205) (lf 94567060045848) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994466657705893576714) (lf 1026938369496236072) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1062962225558880396) (lf 7231871349203642138632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 7969885260326791331908) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957257) (lf 963856087935844376) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 918839889314185270) (lf 12953460911) (lf 12953460911)) (node (lf 48934106488855) (lf 6125012663782550487052) (lf 48934106488855) (lf 48934106488855)) (lf 16711876792)) (node (node (lf 10330573011789929414664) (lf 1117009263874179096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047702560) (lf 8634103152771341254720) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 990912328639266970) (lf 7969786155846221561878) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227943))) (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 9150620974244193681436) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 5903588682303826657288) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941351) (lf 972878685722574886) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 954848888546885639) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651620) (lf 8043600165833586163756) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966972619) (lf 891813890416492552) (lf 14966972619) (lf 14966972619)) (node (lf 16040960177) (lf 999910174259544138) (lf 16040960177) (lf 16040960177))) (node (node (lf 10134659219) (lf 819749693805658136) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 1053954475205410870) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118211661586583) (lf 891789699013197836) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 18143888236565) (lf 981870486713860124) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8412679177889687191624) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 1071939182069088278) (lf 1826911) (lf 1826911)) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1026920777309929512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 666607518621007880) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738601) (lf 891806190077001770) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 253969) (lf 963864887317676076) (lf 253969) (lf 253969)) (node (lf 1062946280693858444) (lf 8412616112101741101100) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916739) (lf 7969885227341442498568) (lf 14295916739) (lf 14295916739)) (lf 16510632146)) (node (node (lf 14295474325) (lf 981884780365135896) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 8634103147273783115830) (lf 12953526455) (lf 12953526455)) (node (lf 48934106505241) (lf 6494001592850987663380) (lf 48934106505241) (lf 48934106505241)) (lf 3260687)) (node (node (lf 990879889489084564) (lf 7379517370382741323804) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289283) (lf 1053958874728317012) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832836769) (lf 747685506053357600) (lf 14832836769) (lf 14832836769)) (lf 3547567))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (node (lf 1035927981531652230) (lf 1035937872303685672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206509478091) (lf 7010483398720960593928) (lf 129206509478091) (lf 129206509478091)) (node (lf 1071986469458690250) (lf 107764488208452) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 116561923858516) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 6272559594774731063308) (lf 119311307530437) (lf 119311307530437)) (lf 16712130775)) (node (node (lf 819742003734659206) (lf 981894675969933336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592311) (lf 7896161332227578953792) (lf 4362592311) (lf 4362592311)) (node (lf 16711885001) (lf 81370840432660) (lf 16711885001) (lf 16711885001)) (lf 3195163)) (node (node (lf 10805829783) (lf 9150449837458353291292) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 1117021364139524202) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 87967910199328) (lf 15504007331) (lf 15504007331)) (lf 3342667)))) (node (node (node (node (lf 548871) (lf 3440987) (lf 548871) (lf 548871)) (node (lf 10805813393) (lf 8043744272225569259548) (lf 10805813393) (lf 10805813393)) (node (lf 7896134315035445444742) (lf 9150611998930776129622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 972867686445547556) (lf 1892455) (lf 1892455))) (node (node (lf 109960357789828) (lf 116557292929048) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745468587) (lf 1035947767908483112) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 8191102041038283653128) (lf 1695823) (lf 1695823)) (node (lf 7449960551) (lf 999906875724660804) (lf 7449960551) (lf 7449960551))) (node (node (lf 9731940489) (lf 1053928081825431576) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 8412580088802280210486) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151126) (lf 7305631306099873546252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1711431637323710524)) (node (node (lf 10404098780955983101962) (lf 1053959967663112216) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389089) (lf 981896882375311432) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241869853) (lf 972878684648833046) (lf 6241869853) (lf 6241869853)) (lf 3375401))) (node (node (node (lf 1204363) (lf 3309929) (lf 1204363) (lf 1204363)) (node (lf 1017906985415508131) (lf 112161729118248) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 48933703852101) (lf 630578721601978376) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720846502) (lf 7305793449980110340134) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 86321394720901) (lf 100059182333963) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292621) (lf 7379562415175108132908) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 999900281473581064) (lf 16040845519) (lf 16040845519)) (node (lf 1949872) (lf 1071978764487688286) (lf 1949872) (lf 1949872))) (node (node (lf 14161207443) (lf 954857684640038936) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 8412670160794827784246) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116066455) (lf 828744804740546580) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 33537319477261) (lf 1116978477548240924) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624729795) (lf 8634058121173113978952) (lf 13624729795) (lf 13624729795)) (node (lf 6376054815) (lf 828753601236353050) (lf 6376054815) (lf 6376054815)) (lf 3326257))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 30239724199971) (lf 954868679756480552) (lf 30239724199971) (lf 30239724199971)) (node (lf 972888033719779464) (lf 828744803935240200) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196222757367775272) (lf 101166881767472) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 647179) (lf 981884783385329718) (lf 647179) (lf 647179)) (node (lf 4228259887) (lf 954875282731991084) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 909801898499457032) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 30238650343447) (lf 900825483422728216) (lf 30238650343447) (lf 30238650343447)) (node (lf 136352328261814) (lf 7896107289032050409536) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865689) (lf 747678908983590932) (lf 66526426865689) (lf 66526426865689)) (lf 3195157)) (node (node (lf 1302559) (lf 8043600157037493141532) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1035945575730430038) (lf 125907840344261) (lf 125907840344261)) (node (lf 14899937440) (lf 891813892027105312) (lf 14899937440) (lf 14899937440)) (lf 3342661))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 117661435084840) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043708269824413548682) (lf 720650714149552136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071985919098699946) (lf 972886383511928902) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 963886877550231636) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 8634040091381441675308) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 7231790286609372577804) (lf 121510599237829) (lf 121510599237829)) (lf 16577650871)) (node (node (lf 7896026205551422750854) (lf 116561923440664) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732417495893667069982) (lf 8634031095177303195712) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909840411) (lf 6125039690877872898070) (lf 52232909840411) (lf 52232909840411)) (lf 3326235)) (node (node (lf 12819095707) (lf 8412616103305648078876) (lf 12819095707) (lf 12819095707)) (node (lf 47833655337027) (lf 8634040113371674230868) (lf 47833655337027) (lf 47833655337027)) (node (lf 1876069) (lf 828753601907441700) (lf 1876069) (lf 1876069)) (lf 3260753)))) (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 9150548916650155622428) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 8486529214475047567450) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 7305703377987562766374) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 125351036649483) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 1053967664244621352) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 7305676339897124077576) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 8191264204709729747014) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 11879456905) (lf 105557411561496) (lf 11879456905) (lf 11879456905)) (node (lf 1507476) (lf 7896107283534492270646) (lf 1507476) (lf 1507476)) (node (lf 122610110881991) (lf 7231871351402665394188) (lf 122610110881991) (lf 122610110881991)) (lf 210014640652382)) (node (node (lf 120407194837147) (lf 1035953265466703896) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 1117004871196672072) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832853197) (lf 7305793441184017317910) (lf 14832853197) (lf 14832853197)) (lf 3522857))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1035922479140667432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 6124985639985762959368) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 7969885243834116915238) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 117656804573224) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252492816) (lf 7969849198544423469064) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 974899)) (node (node (lf 46731190542357) (lf 1035922479140667416) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642742935) (lf 8043744286519220420662) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 6125012668180596998164) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178765)) (node (node (lf 85837127663781805736230924) (lf 7822194192156302082076) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235375299) (lf 9150611991234194735176) (lf 15235375299) (lf 15235375299)) (node (lf 14967070879) (lf 6125057710773940551712) (lf 14967070879) (lf 14967070879)) (lf 3244351))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 1035933474257109032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 675614717875765256) (lf 1663051) (lf 1663051)) (node (lf 13355938164705535475754) (lf 891809488611885104) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647215) (lf 112163608911944) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 1035940076024807468) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 972852293282758664) (lf 1744981) (lf 1744981)) (lf 8121147447)) (node (node (lf 84022336846697872777953286) (lf 981890277923356696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12752076954) (lf 9150485886046581620800) (lf 12752076954) (lf 12752076954)) (node (lf 119311441764553) (lf 972878684514615316) (lf 119311441764553) (lf 119311441764553)) (lf 3227927)) (node (node (lf 6375612447) (lf 7379562406379015110684) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 1035947774753685594) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 1071957877122252832) (lf 7181475939) (lf 7181475939)) (lf 3260743))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 128656551526440) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634058124478159274122) (lf 7305649318299359805448) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693613) (lf 12348883024) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842271574581133446) (lf 1117010364392734806) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 8634058105779951190060) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573217476) (lf 7969660049559096819724) (lf 990910679573217476) (lf 990910679573217476)) (lf 13872496543863466164312)) (node (node (lf 18143619768329) (lf 126457528238104) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691372719) (lf 8486466149786613104704) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610379350219) (lf 720658410730946582) (lf 122610379350219) (lf 122610379350219)) (lf 3211553)) (node (node (lf 14966841503) (lf 954875281658249244) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 8634058127770183745620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280644) (lf 747687705076613156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391829)))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 9150566931048665137180) (lf 3422871587) (lf 3422871587)) (node (lf 57729259987013) (lf 666609718516678668) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 882806693175001126) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 128649974185995) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 7084369473998944649260) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 7969786148149640167432) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 108858631127110) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 117653515862040) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 954875283403079734) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 7969786150348663422988) (lf 119311441649815) (lf 119311441649815)) (lf 3227907)) (node (node (lf 14698143899) (lf 774704900767809564) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 8486457146985404858440) (lf 1597507) (lf 1597507)) (node (lf 1810589) (lf 891795196571336726) (lf 1810589) (lf 1810589)) (lf 3309867))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 900819985864507432) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 7305577260705321746440) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 1071947978162110502) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7526974222789667537028) (lf 900814492534374444) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 9150449846254446313516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 8191237149027105013768) (lf 6107603027) (lf 6107603027)) (lf 13651122103079349665842)) (node (node (lf 117108525670547) (lf 900819985864507416) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287311014) (lf 9150548930943806783542) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106603593) (lf 828750302298767380) (lf 48934106603593) (lf 48934106603593)) (lf 3326221)) (node (node (lf 121506572230805) (lf 8486276978811053899804) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940559313576148996) (lf 963886882180743252) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1004422578034032798) (lf 6494001599448057430048) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375425))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 954873077803057192) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694858) (lf 6051252706886319079432) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407411962059) (lf 882809992917844030) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 981894678989979720) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 8043735273822407524396) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 5682263784414951669772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798679)) (node (node (lf 84023517546408279781031942) (lf 1116998268757737496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575901) (lf 1026932878112227392) (lf 4362575901) (lf 4362575901)) (node (lf 136903762043081) (lf 7969876226739257507860) (lf 136903762043081) (lf 136903762043081)) (lf 3424537)) (node (node (lf 4228112407) (lf 8043645193033766928412) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 1053967670821339236) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 882793494874718240) (lf 15369789635) (lf 15369789635)) (lf 3162443))) (node (node (node (lf 79790579942186610048679940) (lf 117656804573195) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940892388331929636) (lf 1026937269984591912) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121509793800333) (lf 8781388844198808289288) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 891817185193279550) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473613) (lf 864776894657298456) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990910679573102740) (lf 6051207673089068548108) (lf 990910679573102740) (lf 990910679573102740)) (lf 136905775325369)) (node (node (lf 48930482233365) (lf 981901273039798296) (lf 48930482233365) (lf 48930482233365)) (node (lf 864796144030826654) (lf 8486484164185122619456) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245001371) (lf 7305658333195195957270) (lf 122610245001371) (lf 122610245001371)) (lf 3195173)) (node (node (lf 87045020344130017658339344) (lf 1035940074951065628) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 118210990497987) (lf 9150611997831264501844) (lf 118210990497987) (lf 118210990497987)) (node (lf 107598678076773038304034852) (lf 7305703376888051138596) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539285))))) (node (node (node (node (node (lf 155653) (lf 3178841) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 8412670146501176623132) (lf 10805829789) (lf 10805829789)) (node (lf 127007486173379) (lf 8634058128869695373398) (lf 127007486173379) (lf 127007486173379)) (node (lf 125909249589412) (lf 7305793448880598712356) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 79174032212100) (lf 100064618266648) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 1035945568885194792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464460) (lf 7305658325498614562824) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906676909) (lf 8191246189211708604484) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 981870486713761816) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 7822284278442500816950) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 7305604284502109274124) (lf 52232641372183) (lf 52232641372183)) (lf 893021)) (node (node (lf 10330573015638421454856) (lf 981902372551442456) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1441187619047604256) (lf 9150639008433912496192) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 999919527894007962) (lf 855785094336987158) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260711))) (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 9150638988642703196188) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 6124949611188743929864) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 999900283486847014) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887580933094851559428) (lf 954848888546885643) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90673421238057828838834188) (lf 8412535047308448284716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040714443) (lf 909828288926007304) (lf 16040714443) (lf 16040714443)) (node (lf 1949932) (lf 111057654382666) (lf 1949932) (lf 1949932))) (node (node (lf 10403094675) (lf 864785690750451736) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503480342) (lf 1117004869988712502) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804653068487) (lf 5903633724897170210836) (lf 135804653068487) (lf 135804653068487)) (lf 3383707)) (node (node (lf 18143888236557) (lf 1026906483658653724) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8634040106774604464200) (lf 13624713411) (lf 13624713411)) (node (lf 6376087639) (lf 6051252716781923729434) (lf 6376087639) (lf 6376087639)) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 1053942375476805672) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 5903633718300100444168) (lf 119310502125705) (lf 119310502125705)) (node (lf 57731139051561) (lf 855785096081817648) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385041) (lf 900819990092513334) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 8486403088396713525292) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8191246156226359771144) (lf 14295916691) (lf 14295916691)) (lf 991349)) (node (node (lf 14295408773) (lf 1026920777309929496) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 9150639002936354357302) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882073) (lf 828753600833699860) (lf 66526426882073) (lf 66526426882073)) (lf 3293455)) (node (node (lf 990879889489084556) (lf 918834390011133980) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 1117009269511618644) (lf 125907840311491) (lf 125907840311491)) (node (lf 14899970264) (lf 792721502327144480) (lf 14899970264) (lf 14899970264)) (lf 3178821))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 1053952271081603112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 7305631303900850290696) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071986469458690218) (lf 972885284000301124) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 125358016880740) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 8043744281021662281772) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 6493920523659648335884) (lf 119311307530389) (lf 119311307530389)) (lf 16712130743)) (node (node (lf 963857191810515078) (lf 1026930672914726936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592303) (lf 8043735284817523802176) (lf 4362592303) (lf 4362592303)) (node (lf 1117012018962530504) (lf 972858890352525332) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3244315)) (node (node (lf 12819112095) (lf 918844285615931420) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 8043744303011894837332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 972865487422292000) (lf 15772442819) (lf 15772442819)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 12953329821) (lf 8412679153700431380508) (lf 12953329821) (lf 12953329821)) (node (lf 8486430125394151096454) (lf 8634112172065223917654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616135) (lf 1071946878650482724) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 109960827576454) (lf 117656804573208) (lf 109960827576454) (lf 109960827576454)) (node (lf 11611234467) (lf 1053962166686400552) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 747672311913824264) (lf 5436465227) (lf 5436465227)) (node (lf 7449960527) (lf 107759119499332) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715085) (lf 1116978477548142616) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 8633941017687197483062) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110882003) (lf 720652913172807692) (lf 122610110882003) (lf 122610110882003)) (lf 1941725)) (node (node (lf 85232590831888008332066826) (lf 1117010363385823256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 1026932878649098312) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241820701) (lf 999900282413105174) (lf 6241820701) (lf 6241820701)) (lf 3408169))) (node (node (node (lf 1335435) (lf 3342697) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 954857684640038952) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 5534689829625983565832) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071983720075411622) (lf 882796791798988838) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 95117487743109) (lf 109960223064104) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 918839888643096620) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010252492816) (lf 101164197412872) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1933488)) (node (node (lf 14161240211) (lf 963864884028997656) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 8486457137089800208438) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 7969669061156398088212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260681)) (node (node (lf 51129505521677) (lf 6715389547731715719196) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161600707) (lf 9150566955237920948296) (lf 14161600707) (lf 14161600707)) (node (lf 12913148743045081579550) (lf 101165405372442) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 963875879145439272) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514207752328) (lf 7010438362724686807048) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 7305766433879904206896) (lf 1925227) (lf 1925227))) (node (node (lf 385031) (lf 1053942377691824182) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 963882481986748460) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 972852292208951304) (lf 14698569923) (lf 14698569923)) (lf 991351)) (node (node (lf 47830836387863) (lf 112163071459352) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819194011) (lf 8412616123096857378880) (lf 12819194011) (lf 12819194011)) (node (lf 66526426767385) (lf 765693307493105684) (lf 66526426767385) (lf 66526426767385)) (lf 3227925)) (node (node (lf 2214846491) (lf 8412535038512355262492) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 1053959974239944790) (lf 112713432342661) (lf 112713432342661)) (node (lf 14765719712) (lf 972878685319921696) (lf 14765719712) (lf 14765719712)) (lf 3162439))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 119860458373160) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 6125057697579801018376) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 108864000032838) (lf 1941613) (lf 1941613))) (node (node (lf 1433759) (lf 1026937272333533268) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 9150548925446248644652) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237781) (lf 7305577262904345001996) (lf 121510599237781) (lf 121510599237781)) (lf 1117028512710705334)) (node (node (lf 18143619768341) (lf 117661435084824) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575607) (lf 9150539929242110165056) (lf 12953575607) (lf 12953575607)) (node (lf 12765570287955625001034) (lf 828750302432985110) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3391773)) (node (node (lf 14966579355) (lf 8486403079600620503068) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 9150548947436481200212) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930430971973) (lf 7305658340891777351716) (lf 59930430971973) (lf 59930430971973)) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3375461) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 8412697168098940895260) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8634103167064992415834) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798918) (lf 7969786164642314584102) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 126452897726488) (lf 352267) (lf 352267)) (node (lf 15771984035) (lf 1117018059967332392) (lf 15771984035) (lf 15771984035)) (node (lf 5302214727) (lf 8781415865796572561416) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 909835983359918150) (lf 16040943847) (lf 16040943847))) (node (node (lf 11879587985) (lf 109955994943512) (lf 11879587985) (lf 11879587985)) (node (lf 12349374612) (lf 8412616117599299239990) (lf 12349374612) (lf 12349374612)) (node (lf 135804653084887) (lf 747674510937079820) (lf 135804653084887) (lf 135804653084887)) (lf 210014640652350)) (node (node (lf 10537361555) (lf 1053967664244621336) (lf 10537361555) (lf 10537361555)) (node (lf 106115624272032) (lf 7896161336625625464904) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832853149) (lf 882787995705966614) (lf 14832853149) (lf 14832853149)) (lf 3162411))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 1053936877918584872) (lf 11611185315) (lf 11611185315)) (node (lf 57729259970569) (lf 6493920521460625080328) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 891803992664358950) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112710479093893) (lf 125351036780551) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 8412580083304722071596) (lf 130304007577765) (lf 130304007577765)) (node (lf 184723389874192) (lf 7305793433487435923464) (lf 184723389874192) (lf 184723389874192)) (lf 811091)) (node (node (lf 10182728842672787832836) (lf 1053936877918584856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802505322647) (lf 8412679167994082541622) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 7305604288900155785236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195149)) (node (node (lf 88521223397525) (lf 7895981168451274506268) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 8634112164368642523208) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 7969732118148251156512) (lf 14967038159) (lf 14967038159)) (lf 3277119))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 1053947873035026472) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 5903651732698609958920) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355929156955920744490) (lf 7969885249331675054128) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 81605370723245044590002182) (lf 954873081225707592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1053954474534322220) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076869) (lf 999873891047030792) (lf 51133264076869) (lf 51133264076869)) (lf 974951)) (node (node (lf 84023517438318590189256710) (lf 1026926274868150296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1392794) (lf 954875284074168384) (lf 1392794) (lf 1392794)) (node (lf 136903762043093) (lf 101165002719252) (lf 136903762043093) (lf 136903762043093)) (lf 3277079)) (node (node (lf 2080595991) (lf 918839887569354780) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 1053962173263200346) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 7305793446681575456800) (lf 7181492323) (lf 7181492323)) (lf 3293511))) (node (node (node (lf 40133852209157) (lf 3539327) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727649128485) (lf 136353133035560) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 7969732104954111623176) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941739) (lf 118759604682840) (lf 1941739) (lf 1941739))) (node (node (lf 1187857) (lf 85764591550488) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 9150566939844758159404) (lf 26941055115281) (lf 26941055115281)) (node (lf 990910679573217428) (lf 8191020978444014092300) (lf 990910679573217428) (lf 990910679573217428)) (lf 1693419988264583272)) (node (node (lf 48930482233367) (lf 128656551526424) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691372703) (lf 8634040102376557953088) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610379350171) (lf 6125057705276382412822) (lf 122610379350171) (lf 122610379350171)) (lf 3244321)) (node (node (lf 8191210140627843104918) (lf 963882480913006620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821732469624815622) (lf 9150566961834990714964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280612) (lf 8781397866791225835556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424597)))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 8486529180390187106332) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 5460866824533992112136) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 891813892429758502) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1400971) (lf 128652189450264) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 7379517379178834346028) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 792708308187611144) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 972886378143219782) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 125351036780568) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 963882482657837110) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 101164465848332) (lf 135804250415255) (lf 135804250415255)) (lf 3252619)) (node (node (lf 14698111123) (lf 900805692213231644) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 8634031099575349706824) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 8781541974282720559126) (lf 14832804045) (lf 14832804045)) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 112162400288808) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745161) (lf 666607517010395144) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500754985) (lf 7305703380186586021930) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7527046280383705464964) (lf 112161729863724) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 918844286689673260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 882780300735184904) (lf 6107619411) (lf 6107619411)) (lf 2023651)) (node (node (lf 14295408787) (lf 112162400288792) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974287310998) (lf 8412697182392592056374) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 66526426882133) (lf 7305631310497920057364) (lf 66526426882133) (lf 66526426882133)) (lf 3162383)) (node (node (lf 88521223348365) (lf 8633850931400998748188) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940565910847266820) (lf 981901280690258004) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 14967087321) (lf 828753601639006240) (lf 14967087321) (lf 14967087321)) (lf 3408193))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 963880277192015912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 6125039683181291503624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 891817192172601406) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 1026930675263766600) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 8412670155297269645356) (lf 11879702695) (lf 11879702695)) (node (lf 102762974708232082422267924) (lf 5903624713299868942348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986798647)) (node (node (lf 100615985488019) (lf 112163608395800) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 1035940077366984768) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 891794095449096212) (lf 14564368585) (lf 14564368585)) (lf 3490073)) (node (node (lf 6375596055) (lf 8412580074508629049372) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172896167502018) (lf 1117018065604640868) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 891800692518862880) (lf 15369789603) (lf 15369789603)) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 85770966892568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940888539839889416) (lf 1035944469373550632) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 130305886822541) (lf 6272640657369000624136) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941733) (lf 972881980096708670) (lf 1941733) (lf 1941733))) (node (node (lf 5435957261) (lf 900805692213133336) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681310224) (lf 8634112148975479734316) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1761367) (lf 6493929530858903093260) (lf 1761367) (lf 1761367)) (lf 16712122584)) (node (node (lf 48929945329673) (lf 1026937269984591896) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 8634058116775067467840) (lf 1581121) (lf 1581121)) (node (lf 999920078253867210) (lf 7969741119849947774998) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227941)) (node (node (lf 10625473221738958618640) (lf 1053954473460580380) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127007083520195) (lf 9150621005030519259220) (lf 127007083520195) (lf 127007083520195)) (node (lf 125909316706469) (lf 7969786163542802956324) (lf 125909316706469) (lf 125909316706469)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 12953329823) (lf 8634031075386093895708) (lf 12953329823) (lf 12953329823)) (node (lf 127008023044291) (lf 8486529212276024311894) (lf 127008023044291) (lf 127008023044291)) (node (lf 1062975421309026468) (lf 882795692287361060) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 900799099506311300) (lf 109960223064088) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736874783114616842) (lf 1117010363385823272) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8707854107422429315212) (lf 747672310303211528) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 891820485338775620) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 1026906483658555416) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 7896071254737473241142) (lf 12953460909) (lf 12953460909)) (node (lf 65426780905495) (lf 6051252709085342334988) (lf 65426780905495) (lf 65426780905495)) (lf 892989)) (node (node (lf 10330573015638421438472) (lf 1026938369496236056) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1441187618913386528) (lf 954875284611039304) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810525) (lf 882806692101259286) (lf 1810525) (lf 1810525)) (lf 3309863))) (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 819749693805658152) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 828739306377019400) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805189808295) (lf 101166210678822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887652990688889487364) (lf 1026906486276390940) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421238059478307602444) (lf 8486322023603420708908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972615) (lf 101164197216264) (lf 14966972615) (lf 14966972615)) (node (lf 15973843120) (lf 118754235842640) (lf 15973843120) (lf 15973843120))) (node (node (lf 14161191059) (lf 900814488306286616) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 7896161326730020814902) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976533143) (lf 6124994653782087483412) (lf 122609976533143) (lf 122609976533143)) (lf 3178761)) (node (node (lf 15944730714125) (lf 1035913683047612444) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 9150548940839411433544) (lf 14161584323) (lf 14161584323)) (node (lf 6376087631) (lf 6125039693076896153626) (lf 6376087631) (lf 6376087631)) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 900825483422728232) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502109321) (lf 6124994647185017716744) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 891813893100847152) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647185) (lf 112162400952374) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 8633977040986658373676) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 891787499989942280) (lf 14698602707) (lf 14698602707)) (lf 958565)) (node (node (lf 954848892909928580) (lf 1053942375476805656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 918844288031850560) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 7969741118750436147220) (lf 66526426865737) (lf 66526426865737)) (lf 3326223)) (node (node (lf 990878240020267148) (lf 7822239228152575868956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 981902380201885782) (lf 125908377182403) (lf 125908377182403)) (node (lf 122060556402848) (lf 855785095008075808) (lf 122060556402848) (lf 122060556402848)) (lf 3195205))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 1117002666804314152) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 7969714090555602108424) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458493610) (lf 107764488405060) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 126457528238091) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 8412679162496524402732) (lf 16040452267) (lf 16040452267)) (node (lf 121510330785989) (lf 828743704692031500) (lf 121510330785989) (lf 121510330785989)) (lf 16577781975)) (node (node (lf 963870385950048390) (lf 1035937872303685656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309039) (lf 8412670166292385923136) (lf 4228309039) (lf 4228309039)) (node (lf 1794139) (lf 999880488116797460) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 14966595743) (lf 7822320292945868685340) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167501956) (lf 8412679184486756958292) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 999887085186564128) (lf 15772442787) (lf 15772442787)) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 3277151) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 8486466129995403804700) (lf 12953329809) (lf 12953329809)) (node (lf 8486466154191170060422) (lf 9150621006130030886998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029942616103) (lf 828755801064947750) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 109960827576452) (lf 119855827861528) (lf 109960827576452) (lf 109960827576452)) (node (lf 129204227498147) (lf 1117012562409111592) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 8781397851398063046664) (lf 5436465223) (lf 5436465223)) (node (lf 7449960495) (lf 972885278631592004) (lf 7449960495) (lf 7449960495))) (node (node (lf 11879456909) (lf 94560953106456) (lf 11879456909) (lf 11879456909)) (node (lf 12416491669) (lf 918844287360761910) (lf 12416491669) (lf 12416491669)) (node (lf 119311441748167) (lf 7969732107153134878732) (lf 119311441748167) (lf 119311441748167)) (lf 1933532)) (node (node (lf 10404368998033136959498) (lf 1026940568519524376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288670369) (lf 1035940077903855688) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810651) (lf 101165136936982) (lf 1810651) (lf 1810651)) (lf 3424553))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 55528357437477) (lf 981879282806915112) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120437257) (lf 5682263782215928414216) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108012517094375590) (lf 7969876236634862157862) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112709673787525) (lf 109955994943499) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739125925) (lf 7822284272944942678060) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513254010252492816) (lf 1071957875511640072) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 958515)) (node (node (lf 945840594210685075) (lf 981879282806915096) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 135802102669479) (lf 8634031089679745056822) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 675621314945531924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293449)) (node (node (lf 85835946946058649289785356) (lf 7379472334386467536924) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15235342531) (lf 8486529204579442917448) (lf 15235342531) (lf 15235342531)) (node (lf 14967070935) (lf 891797393983979546) (lf 14967070935) (lf 14967070935)) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 981890277923356712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118760746303624) (lf 7305586267904576503816) (lf 118760746303624) (lf 118760746303624)) (node (lf 61030076604459) (lf 7305793455477668479024) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 112163072041024) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 981896880496263212) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 999873890375827464) (lf 14698569875) (lf 14698569875)) (lf 8121147495)) (node (node (lf 47832447000599) (lf 954868679756480536) (lf 47832447000599) (lf 47832447000599)) (node (lf 1556650) (lf 8486403099391829803072) (lf 1556650) (lf 1556650)) (node (lf 12691760790363645214744) (lf 7969786154746709934100) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3162391)) (node (node (lf 2214846487) (lf 8633895967397272535068) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 1117010369023246422) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 999900283084193824) (lf 1859683) (lf 1859683)) (lf 3211591))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 57727649128487) (lf 125358016593960) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478226456714) (lf 6493992579054663139336) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315742821) (lf 1071965575314260038) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695903) (lf 1035944471588290644) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 8412697176895033917484) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 7453151215494289850380) (lf 119311307415701) (lf 119311307415701)) (lf 2039929)) (node (node (lf 13745439023113) (lf 119860458373144) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575599) (lf 8043744292016778559552) (lf 12953575599) (lf 12953575599)) (node (lf 12765570287955625000986) (lf 7010483406417541988374) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522845)) (node (node (lf 12819095703) (lf 8633977032190565351452) (lf 12819095703) (lf 12819095703)) (node (lf 56630687948871) (lf 8412697198885266473044) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 7969741127546529169444) (lf 57731139018789) (lf 57731139018789)) (lf 3342673)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 8486484144393913319452) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 9150621013826612281444) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118798886) (lf 792724800862027814) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 128649974185991) (lf 614411) (lf 614411)) (node (lf 8633859947400709554314) (lf 1117019159478976552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 828759097586614280) (lf 6375989323) (lf 6375989323)) (node (lf 16040943823) (lf 972886377069412422) (lf 16040943823) (lf 16040943823))) (node (node (lf 792721505079361672) (lf 13690535960) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1343636) (lf 8486403093894271664182) (lf 1343636) (lf 1343636)) (node (lf 122610110881943) (lf 7453250294686092181516) (lf 122610110881943) (lf 122610110881943)) (lf 210014640521278)) (node (node (lf 14698127515) (lf 1053968763756265496) (lf 14698127515) (lf 14698127515)) (node (lf 106115624206496) (lf 8043735289215570313288) (lf 106115624206496) (lf 106115624206496)) (node (lf 1810645) (lf 7969876227838769135638) (lf 1810645) (lf 1810645)) (lf 3195179))) (node (node (node (lf 7158066364012550996100) (lf 3539307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1116987273641295912) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 828743704423596040) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 972868785957175334) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112711552966797) (lf 125351036780555) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 8486367059599694495788) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 882780299124572168) (lf 1728595) (lf 1728595)) (lf 811059)) (node (node (lf 83418980732527781374738436) (lf 1116987273641295896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 8486466144289054965814) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 6051252713483388846100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244301)) (node (node (lf 88521223397517) (lf 8043555121041219354652) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 9150620998433449492552) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038111) (lf 8191093047033168429088) (lf 14967038111) (lf 14967038111)) (lf 3309887))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1116998268757737512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 828747002958528520) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407546245291) (lf 891809490222497840) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187979) (lf 963880277192015879) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 1117004869317623852) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1071931485487693832) (lf 48933972254741) (lf 48933972254741)) (lf 974935)) (node (node (lf 84023517546404981246148614) (lf 1035933474257109016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12752076954) (lf 963882483328925760) (lf 12752076954) (lf 12752076954)) (node (lf 14564384969) (lf 855765300040679444) (lf 14564384969) (lf 14564384969)) (lf 3293463)) (node (node (lf 4228112411) (lf 7822284264148849655836) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1117012568046501978) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504023779) (lf 882793493264105504) (lf 15504023779) (lf 15504023779)) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 9059893259) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 963886874261880872) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849485) (lf 8191093033839028895752) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726117) (lf 122058139566174) (lf 15906726117) (lf 15906726117))) (node (node (lf 1140957193) (lf 774704900767711256) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 8486529189186280128556) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 972894631594852500) (lf 666609717644263436) (lf 972894631594852500) (lf 972894631594852500)) (lf 1693419988264583256)) (node (node (lf 48929945346057) (lf 136353133035544) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292335) (lf 9150548936441364922432) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 7969732112650693017622) (lf 122610245066955) (lf 122610245066955)) (lf 3277089)) (node (node (lf 1318945) (lf 981896879422521372) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 8486529211176512684116) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678058756990325784612) (lf 7969759141945038684196) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 8634103132980131954716) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852103) (lf 5534653800828964536328) (lf 48933703852103) (lf 48933703852103)) (node (lf 127008828350631) (lf 909828290939273254) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 136348502523928) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 918834391084875820) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 855785093397463048) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 999907975907491910) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812127763) (lf 126450682626072) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 981896881167351862) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976631495) (lf 855760901994168332) (lf 122609976631495) (lf 122609976631495)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 112160655343644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 9150539933640156676168) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 909809595080851478) (lf 14832803997) (lf 14832803997)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 954863182198259752) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485861384) (lf 7969660047360073564168) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 57731273269289) (lf 7969786166841337839658) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7527046286980976582794) (lf 112161729896492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 7822320301741961707564) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430150867) (lf 7453376393276635529224) (lf 14430150867) (lf 14430150867)) (lf 2023635)) (node (node (lf 10537312389) (lf 954863182198259736) (lf 10537312389) (lf 10537312389)) (node (lf 1107986675685179542) (lf 8486484158687564480566) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 48934106603545) (lf 7969714097152671875092) (lf 48934106603545) (lf 48934106603545)) (lf 3211535)) (node (node (lf 121506840682645) (lf 9150359765465805717532) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111478853827) (lf 1026937276964044884) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967087265) (lf 747685504442744864) (lf 14967087265) (lf 14967087265)) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 981894675969933352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455107) (lf 6493974564656153624584) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411765419) (lf 104465953521726) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 1035937874518523976) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 8486457131592242069548) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726246480931749908) (lf 6051198665889813790732) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7986667575)) (node (node (lf 118209782145171) (lf 954873077803057176) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 1053954475876499520) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 7969885233938512265236) (lf 16711885013) (lf 16711885013)) (lf 3522841)) (node (node (lf 6375858207) (lf 8486367050803601473564) (lf 6375858207) (lf 6375858207)) (node (lf 7822338331541218279556) (lf 1053968770332967014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 891800694129475616) (lf 15772475619) (lf 15772475619)) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 9060024344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920940892388331913224) (lf 1117009263874179112) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1062970472097464516) (lf 6494001586253917896712) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941709) (lf 999903577860980798) (lf 1941709) (lf 1941709))) (node (node (lf 2214731785) (lf 112160655245336) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783085) (lf 9150638997438796218412) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775721031) (lf 675616916899020812) (lf 52232775721031) (lf 52232775721031)) (lf 16712122552)) (node (node (lf 48930482233353) (lf 1035944469373550616) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356162593) (lf 9150566950839874437184) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253867162) (lf 747680008495218710) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162407)) (node (node (lf 10625612834976808796176) (lf 1117004868243882012) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 118211393167559) (lf 9150639019429028773972) (lf 118211393167559) (lf 118211393167559)) (node (lf 130307497435301) (lf 792723701350400036) (lf 130307497435301) (lf 130307497435301)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p39409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c3eec8590fb940d604e82db01e511be04f846e8e7b018c06a873d10ae1c9c03f8007201d40ce18480f2a0630e3c1084fad81aa3eb40aa4473813e11ca817c06f05ba03ca816c42f095940960eb8093204940ae4368712a05304542e65027863a3e42812c11f063a3ed2811c03b014d40863958798a03b123403183a12039407e031901d88460fca80dc0d50e821cac03f47478e8e035280cc06302e6055280bc64f08b9405618d825ca0271cac3f4471d80c61c7238fc71f07ed07ee0b981faa0231cf406a500f9f0e0942422c85f108a1aea806c06304d200fc03d500b8e561e9a804c17301fe09b41648f90a00f0dfc17e4f9180c63ee44088787049e004c0038f909f73018c39787571f713eae7d582548f6b20ec3da500582460c4a3cdc8110f35400e17086a0a0031f942594fff80da07c428b81648f93211c3e44ffd82463e223ebc7b90fad3e6e40887688e7f1cfc06a418b81aa3e6c0c54ffb89223b7606a84b31dba1cf27fcc2e10d493fde7f483869f47087c7d14ff58e561cda7bbc06f1eed0a0e04a82829fe73f7413d879110a13f763628fdc9fe30d64179838683f7018c07f81cf03f6054c7d787749fdf01ac0268f6e9faf01ac7eb4fed86860cf27f5c7ef0f721cea7e3c099021e0acc7e34fe9909a1efa7f3c22d062d3f9616e825c9fc71bd47f0c70b1096217c42e479190821e427efc0db01ce3eca37bc6c50976152c2c486f68e471c8c3fc4f7785ba3dda7eec6cd0de93f6e436880990be20227eccfaf0f312136427884c8e8b1d1406a48739006204c43947f390be1fca7ebc1131f653f5610683969fa718d47664fd187323dee0868f7a8e43042c3904f8980da07bc7c4479590ae1e523c1c8470f053f3e3ba872b908e1caa7e4c06704da3f227e6c10b01093ed603280d51f5a056a3cbc7971f6a0be27e5c04d010d3f2601e807a8e6b216439a4f7f9efe0be2767c71710d31c2c76788688e4b205439288690e2d3f1e02a80b89f8b21643cb4fab9f561e0a7dec20d07313e9e0338fbc8eff07340d280d5014a1cf442b87328e43026402580b88e3f1f5c06a87210e8d1c663bf87870e321c7c39387d51f4d1f463a080d48e3b035439e87410e321c7439387d11f4f3e9c03f4fc381aa0fcc3a08fc1908e1f427dfc4a30b753ef610c82509f770e8428283f89f7301ec00281529f6f06d41894fb590b21e927d9c04d01093ec67d680d49f533ea406a4faf908e1d4a7d6c7531f57211c3a04fa98e863c1c0a947a98e3e1ea27d3c00907e53dee04c81bd1ef51d3e42b874e9f4b019401f80ff02e63df603d80d51efa1c9a7d1c2e900de0c9c12e476790761d9a7c6cf8d0efd3e860ea81529f3f215c3bf476390b21d8a3e6c8570f993e7606a8f9b8ec6216439f4f998ee207f27cbc0d51efa1dc27cac0db06193e4e09181628eab1d5441d87849f23054c03d8f8f8e9e3e3642b8726826b04d43b9874b90b21d2a77ec09f1df93e2e38f87869063217c4184f898652058a7c3c78701aa1c7c3a24f85888e022a7c1c219049d3e0617b8f7f81aa1e8c7bec8570e793dee02980b89ef301bc1748f77843e0972045c06b01153dd61a286fe9ee701bc174821f04bd3dc636687151d7a1bca7b7c11101093db625385ba9d831b347604f6b87923da62ce84f29ecf089c3614f658ac21bf237bc4db0ff21bdc391c72310a53d8e4248f618e4a21a47afc6cd0e2d3d7635482ef07011b6e36d83ed0a113d6e37283450e013d6637283470e013d5e38483829eab3c0401b4f538f761c944348f4c9ea3088402a82429e9f12fc2aa8f489e9b1b6438b4f4b897e167c7a4c14309e91eb643587ac9e8f1b1437b4f458cfe3d0e2c9870e9e83053c1914f3f8b423cf633f870e9e770d1418947f5909e1fd23aec7230eb93ce637086ff1e6f0e24355480790d6201a79ac11506193cce10685cc9e63166c0e24f2f8fe21ff643587fc9e5b0c2c18180f29e5700c401985e89e531684058820b03893c9e11482e7052d3c960a7850a9e470b8c14b4f218abe1bf278fc6790b26119c23f43218db20d8c1904f1d803e00cc1ef4f1b84420d5278cc35106aa027411082e5052d3c5e293851f025d3c56035811301093b6e1d58eda9e27027c25083ab08e53c465348bc50c862efa787cf0f199a10846614f0f9e1a33442128cc09e1b10dc20f8cc69e1701c420686e70815021e0358111010d3c263e98f0790761d52782c09d06a903ae07280eb006d3c0e3858819109e2182780c2230d8514be373852f00e212842064eff80e212842054efd894611ca77dc6a50d5a0b8477cc4ab01e53bde09384d09deb16642424ef38d7a1b042984ef182223bbe03580849ddb04440358447010d3bae09181469dd316642444ee78ac61c0a772c6870e1d3b8e035811301113b862568edf8f9a3b7642b87e49db7027c250846a8a6b14d435f852e9db316fc3874ed78992132c76983109dab1c2c1c0885d10be1ef2769c241047200da768c5a10e1d3b3e435885a9d9b1b1437a85f51d97212c40bc85f102d3b263438ec78b321c3a762c13f06253b0e3128eae9d831bd475fc7151d7b212475dc86b10d13ae636286d10a8a1bda75bc12d033d3ad636086bf0c5e18a4175825c9d671b1436986f69d63130c26280369d5f089417182648adb12f42b64ead849209ea379c6c50de5) (ReplayFast.packedGroup 6 0x44562c78599033e007c05d5113809602ea888c12920b916e62dc84c70af9443e3438486a21b15e475b510b8c1a1a4a884c5110af9441e0f48162a20b076c18e8152a207131c2c785af0af944061d1852721411e5e07e8047014d085e14d82170f2d417e351870e9f4b0b3c10c831d1f493a8e280815a9d27179c82f4e919d26124424d8e909d273a8c2478e92a1ff00cc093841321fb186c31086c2a1f7159c2dd50f98bd21b0a87bc099038d43d62cf870ea1e70ebc1d686c2a1e31f5c1f8418b812a0b440c550ef8b3211fa876cf8d04a143ae81283dea1d33f6414450e785be04541c6830ca063045481850e5842a4034871cf8d049d43862228088a1bf129c20950dd8922204a86dc03b085e01f486ccff50149435e21c90d580fa434e39890d18fde12ca818c1e32061433e0f88162a19b19e433450a58cea4292865c01f1ddd43262ec8600a18f0b84186504d80da4132862c0ed0421430e2498812a183167438750bf86e203ca85ec1f31df142ee2a984bf1ed542e61ce83f0a16f1a5c07950b589fa0592859c6930f721e22858c05d07bd42be0b28033081542b681283e2a157094400b83f2a1530cd436150a78592183c3494ef985da3be2852c5d90cd11d2e3a58136a14719d43344fcf9f9e07f2850c4a70815427e086821085730ae4387509d87460f7a84dc03507c1425e40987470e4e1f5c84b50999e02090a84bc07f212b00241f8509382aa1d3c3a450918a0a056a7ccc8131f3104d609a81fca11f145c0b4508d8746104a845c4fd2113182c20950878e5601fa842c4a907461032841c10108724042840c04f1ddd41564099054a0ff184483ec39d07e541ee0f78f92a0f31f04385507785da41d625480f2a0e719e43874797858e1e5c14250719e0617e2837c6831da141b63a78fa0a0d70e8c1f1502d8e161f041c1502587520e9c361502380aa0ae423e80bca03f076440950198cfe02f280bc07b1f1e3e82808c493095d403e176837aa01301347774fab9f560592803c72f1f771ea417e4fb382e63e827d5c6eb06753e967c187811f8a0a223a0c06f0e81169e0ef85a69e1b019c8074f0580ce3eaa3bfc0f90efd1c66034871890d7073c7d2452f8a5e14c2433c1032059219624884b290c70b2c803485f812e405a42ec2d52049216624b8fba90af026c782484f839e4062423c1cf20112106247901e907f0244811483d88723c3203fc06300fd01ee031807a80fb018c03e408180c602022fbc6c70bed17e636385f8849f019c12740a78122029a142c09505090636049818c831f024c0c743f580d20fd21f9c06907e5028e04880a288b3025c22c43f180d20fc21fcc06907f10fde03483f684a7019c129425780ce095a128c06704a10956033825482b701940ad415580ca05520abc06502ad0566032815882a701940a94457812e115a22dc09708b5029604880a48153024405444dd8d921372270c6c909c1137e36484de89b71b2426d4289812a0a2222ec09708b91bd636286f48df31b1437c44d98d921362143c095050d17ee36385fa8be71b1c2f945f58d8e17d241dc06d1f65209642788249003213c40047b1909e1ec23c7c84f0f1d1d6e427875a9033213c40c483990be21723cfc85f0f3d1db642f876c8033211c00c4829908e20a23bec8470ef91d36423874c9027215c80847db90ae20e23e1c8570fb51f063e187c08f431f0c3d047938f861e4a3b7c7c30edd1d7e3e1875e901b204c40648039026200a3fcc8130ff11f6640987d8906b210441a48279082209a40dc84110351aee43586ba905f21ac417482190d620823dcc7b9107d20b63dc882c8fdf1ee43f747cb8f721f2a408c811107920ae408882a901f20ec407477790761dda3e3c8590f8d1dee42c877a8e17219c385486190ca1c2a42ec85d0e15216e42d870a9087218c385471b90c21c2a35dc8430d75006638d8018a0d3075c168836a9f07019c7c14fa1823e01947d04fe580de3f92833c6e11ec93d3e2cf8f4e9e4f02747934f23813a3c8a235c09f08d5030604c80c0817b026405e4ec380de3b0a12ec06f04b911b604f846c88e3027c238426580de0992130c06f04c1097e037825e84c701bc1314297813a0a5a206c0710819058e036816282d301b40b4416b80da05aa046c06b011902ee04c80ba8173026405c40bf813202fa0b3c06d02cd05960368164811301ac0444eb781363ada0cfc09b033d103e038840e882301c4208440b80e2102a832c6e10df93bfe1d58efe9dc7013c7714eed80a23bb2757c06f1d5d418e341870ea0c3078c7c9c06d1f25417e2f280369f9304047e4505d80da078c0b1455b8ab6416e37186fc8ea701b40f18752a0b3099c17c50578d0e11fa82ac7e50961169e2d285a71f69414e2e1870e882701c4209505183ce16ea7cdcfaf0f651ede40887b68f0f3e6c3c347e38f721f8a3b0c8570ec1413e01983e4a09b078c079504b843e090a824c4030a65411e2108fc2a08b0b9c350474380d6013c04440d58e8603527e6c04b00d63f32821c04f1de140560278f149edf044c042c027004202123a9c163003e3dba047c051011d1d0603180d500c61d044238753202a054a820c5c10a6540fe04a8fb4a07b1f34393503b8ec61f3a319cf130c6540e627e85baa02f0e8480b4ec18d8a3b027d5cfab01a93e0e1678f82a06f)) (q (ReplayFast.packedGroup 6 0xfc296dc21525b30b5c12852d7895a421e84387e885eb012c17a4f8580a23e1296ac45707721f243ef52d3895210326e2cdc504da370a968c0df01ba1a82967c3a508d54b367b3825c8fc3116434988110fc14b2e2b5818ea593075408f815aa58f01940ee8744a58b0e2c1a752c387661b0a960c2cf04ad498602d83e107ca13bc22750b38256148c0b5479d83b6056a2dcc59308c216e217ac10b01110a1604b864f04320a148598250850b0bd4142879d0f721a4a17ac2f524c21a4a95fd1510df14af63fa87bea577155c2e252b98d864ade252865b076611b295ad14f25394ace0b28340a56301b40b2802b01e54abe037825f005a03ca956c84b102e17ca955c4bf25531bac36152a7809a022a952c4c307c14a8e2b08f6aa5430edc94fc5d30be54a762cd85c8a53707948f152998e1a4a5e0e281c300a602f294ac467090d4a4e2eb8600a337180c300805d23354a46375852ca51f04f418b528d87820f4c01b504f803e413a945c67306b208bc17982a6a5130d8c903528780ae0302942cc811c36107470e52838d16185a940ce0f1c3e193c714527f8dc21bfa876d0ed00fd39166c08e11063a391293ec7f124f71ff428552798b1a04cc92850738b3241ca93bc22f0bf549d609884daa4e7027c04d85950b0149c61678812a477156491d526f828e0c4a936c6890e2949ae41c884b0df1490604c809d0d0a4902934c55d09e5491e04c809d060e491a933c0990136167c0a181c6a4af026404d9256a0931b9c82452658a7a4972931c5970aa245fa930c8110e89497e69b81a519bd497689d871aa4b7027c04c8484a4b3174c2fa52578b3608340e252558e3621348b052538976136a924c09f013616449244f418dbe3d02928c4b90a7e136a927cd39186209c46a0524d8b1a1b7c0a7853f0266142c79784daa49700ac00e8146a49313042c152478d020afa922c843103617ca921c8350ca5449e24a9126a48308f41605155a2aa194a434c8690e2948fe01d807d1fea20fa91ec72309b548ee3718700a2cb459438d5197a32e136291cc2e3044a097a91bc43504ee17bc53044e79f1e054a0dfc115246a087c7f286e905ba090c186867d0bae18041c6870f0d860c4c19e84e7037e3baa91ac2dd244d48ce02b80bca4631ac435a8508a45f19c4345883910da4852916c2290d8548ae361822906a948a604a82c70e89489e10f825ea44b04541c7830ca447184c1fb5221823e3eb290fc46d08e6164c8d8521d812e125c409521b84f2389a90cc2d503be1f4290bc10f055602f290ac6d50e29484e08a921183ca03ca907c11503ce03ca906c4a90821482e01991d71d62051a904cecb0de9481e1ac8382a40b132429283af0d8536760368d9ca407131c8ad4f498b36154425f8f48a403174c2fc51ff80ba42b2472c8d3076e23928fed03d06953f863628eb306b23f828fdc7f51065394672883f0a3f333cc0bb8cd89fb73f6c2b751f78cd619e4235503d8dc6156437e4d9d80e214d26bdc10d19e11ace6cd8d9d0c1e35ea192c48f084640f41fb431f863e1acc19242178c9e085a8fac42307ed47ce2b58456a3e3189413251ef8ece47b639c80a4a3d715541ef51e985be0c328f3c2df06f54796081848d1f59478e04e82e501e547867898edb0cf219928efc2e904b9477608d811f19b53eb60328faca043408414151db84320a0a8ecc05d006d475e2f091d58dd21b0a8e9c49d0c1a0fca8e8c0f101be097c0108088a39f07a4094816aa39b129c20851a1894246827d8c1cf1f6205628e5c65323930d7c8e3c281069d47162a8855707bd470e15b91c1821e02f28dfc36d069d46f62d080b7039146ee2e885f4a373208440a51b78b2e1c3a8dac59709e546ce36686f6a363131c2bf51af860e0e628d6c59b0e1d46ae3608600a35313047b551a785ca0dea8d2c5b108d9468e33a870ea3430eac206519f8d021c3a8cec67d0d590f9e8c783e087bb0f7401183e6a3370e941ef51998dfa1af430151978ff22182473d1971e7a239a8cbc59911cd46562c884c109e9464e0cb8354a3231fcc40b85f30d6a13628c7c67d0e1d463626084f8a31708f418b518987160d428c3c2eb0d414616375853689ef12fc27b5183879e13ea8c0c6c10c06180402e83a707bd45fe25f84f4a2fb212c8b0517b87aa181a8bcc29106a945de2c7870ea2eb1764331517386be45c60cb8350a2df08341ca516d8b26119c2be516b8bba00da8b4c8531e8d459e40591658fea136a8b1c35f06a145863668f46a2bf1f1c3f3515d8b2a456e0cb857ea2b30ed42f951578bba176c01b5155905e216a8a9c4c10af940ce18090328ae316242b851519fd20e0a8a7c20b040a03ca8a6c1150421452e0fb85c8a293050c18b51478cda1c3a8a2c2910cc9450e2c3870ea2830c1c356513f85220d3a89ec221052d44ee4268f46a273174c32a4571897615c289bc0670faa3f047c587d1001e094289ac0970932204a899c5930b0544c61d18441081544be02b80baa25b11bc23983a51dd144ae253912301e544a639a87cea24f0e84214912587e640f681e807ea2470784105910ca2431d3c399511f85960dfc1b5511d8082040413c843500fd446e2ef8662a2330b2c1bf87450f6e0daa88bc59b03913956020841d07e6394681e807c9c9f394472a84331c9d394620e84271ca1) (q (ReplayFast.packedGroup 6 0x3a4030802701aa1f443b387832462324c14b86590cae32fc66492cb0e2231641a68cb0a4a703a4038806b004e025404b8c93197e196414b501981b201c4035801b01fa4064614523184320b3c7c1931104ad43962e184150abe3e9a837d06f0b2e1c3c33f8888a0df105444485991f4f418c74c46bb8d8213e210ec6bb043a3a66038806b1d3232d4660842d198d3a660358e991aba32f274cc41b082e01ac6684e8b885a3302743c1f71c5b168c2e44d5f80e201bc373862e9abb10849974847863a211a6adc1731f9e01ea61ec6e70a6d1aee61e8435085e1aec0388e9a9ab30a840534c3d8d7608740388c399d0210ec7434c2d8cfa4a4a35dc42908461074746821d9872087420a8029003630f46ac83df09de1aec03584150052006c1ef84ef00da30b46218505238a157c47988b38c8e22ca6acc4150b324c5a61ec07100d6356461e8d5c9ab330e420a802900364c9a61cce2d082a00a4012801b0b32166c2cb83df1872051c6ad4c3b8da23d1a61cc0250036051c038806b187230ec2198d589873109c20c8c389ab701c40358c3f1abe10746ad4e2d843a168c2e24e05820209b416488131f5a1c9c002807a9bab3754741843d1d0d375621993369b2b107421484271d1d2396213842308523a9a10ec415043a23947028dd5084610742138e2d1b2a3a22716ce051baa23947164e8584323c32716c4270852107420a870f24423a3a6eac21d11ca3814038806d260a375421c8e691b320c3c0bb931b1c11375603884151d2e10bc6ea8e829c570b3c7d34e0784d24392702c8e5043a1054038806b1c0a330c660842b1baa32d2702c06b082a381466684171baa32e2702c06b082a107c20c8dd5196d375e7b18fdc9bab4c5c6cac029003613c46c9c59907bd333e13392e2997705d40e7820091cb364c10e841500d600a400d8d9511ca333c20b93271975239610e8d931b2a375420a85bd11ca105c387806b197a13bc6eb48e59b2a364c035821d1baa3342471c8e511c5375620a806b0052006c210841b264e32da6cacd93043a1054038806b0052006c6608d95085a4c9c65a4da98b12494a6cacd9300d601c46634d938a720874038806f00da364c1da842f086a10746ca85510abe36a474c8e311b3217046ee80ff02e6073c44f888d0da21bcc4248ebb0e2e0b548138269061e38226cac41d085e0ed4038806f00da009400d8da91d3238c46cc85c1028e377418781a101fe05cc0e7931f1c11364e10e841500e200a400d8d93264e39847314d93843a3a142e08dd50b7a41bc29c8d930aa2157c277888d0e1e227c0388d951d0210a47464d958cda1b44211843b0de6212c42488170ffa48c42f9867d1121364e07f841500e201bc03680250036051c18781a10e1e375c6ca84231b2638ac7458e049b2b03fc037806d1b2a38b47038e8b839e4c7a6ebc02900360f8c34183de9bab1054038802900364c9c6ea84231bad3a1620a802900363a1421193271d153a16038802900363a14993c4ef07c60f7c3419326a0c700a400d83e320c60f7a98fcfcf201941be20a8029004a006c98f84ef07c60f7c8378146a63f01c4036933908463a146c985c1263d4ce67458d950b8205cc6eb5337886a3a7299ac6eb06814cce18e8e7aa60b01c40378e33260a38c293ed27d087210ec74e527d9d2e10f474d421d843a01c493e8d5ca6631fcc270527d80e201ac61ecc3b0876358210ec21d0d77108c2148d62843b01ac61e421b843a086c35d4c3da4fa30f2997c41b196d4cb62e9866f0be94cae2eb8602a6531b0435e8532993b32746465327804a006c76881468eff024c3bf53258ba217ca980c2d5204d18c637393008c5b18c435e862ca647073c6d34dc99b0e05cc6e44da99cd2342e20e8e629a0b34146d481a71a1534160d481a31a094c863a78152a63f05cc6ea531d8d9a1c4a98dc26910fd3ec618e82d51f614c6634380b709114c5e38792218052006c33f867d07c131561d08456985f07549104c238b221c3a610cc21186230740d28c2e9843308461181a718a930860d481a318414c5633f867508d94c4e7308ca2a4fb01c40358c43084230ea26ec6df097249f426e5125802e001c892531180e201ac31f83ed198d4c3e33e8600a4ef19cc93b52fb80da01ac97d4e61884610bc730530d8dca0d1c37f530b8846108466a4eab8dc63aaa984d00d0e4e093440953078972136272ac6e5068a4baa709c39d1ca937b66f682731c254c16038806f00d6107c21c8c84a607099c1348c9a9b6b0d7c1a04d779aee31d40b98db49b8335f40b98dc0a60301c403684bf0a654bfe654817518954bee69d92fb186e01b403592fd82da312a97dc06d1a7601ac6304d3b9a7605cc0bc8d2a9a7734ec0b78d6ca5f3095c3aa815a9d570d2437f4dcf82e6373a750ceab1d3e183c7504eab8c22184c75552f786c63d3497ac3810f8221d264ec26719394bce038806f085209c47184c5f98ba09bc62f4dbb84e209e46dd52f185520c32927c5950e1d372e037806b249d35466a88c3504e2350a6c4c07100da01ac6c48ca302e6372a977c26d04d237e2976c23d06214bae037806d067d4ba62eb862ea5cf008412e52e58e5a1f4c21183f1001201f2330c65f0cc218a288fc1d1223d4b8e1648f0c8e331c6412852e18d8208aa96fc1e90a36059296ec39d0832) (ReplayFast.packedGroup 6 0x3f729acc1e101e54d5e18386a8a6ab20e44258fdca6a71b34766535185ce1aaa9a7c1351141235609a88d4a69b0b9c3534ff384923fca9a5c10325ad1f8624c87e0a25701c4895418b83ae062a73dc1031cf537ee2528dfa8efb18d43be40a3820a028a972c10325c93716088808c9b7736ec6e2521982120bf2885c06724310c960818324a1ff12748854e99895243fa6eac0991d31348e33d8d229ab301146ac4d5d885235726cacd951ba94b2e0ec92caa54319bc95052958b264a52751c1dd1d45488e24e9222a69303f4052521385be484a926c4b924994d1e33f86aca1b703f486d534585a20a0a9a1c10710c9218e082886290bf125442f485980d22162934c59724d14cde2ca93369c1312347044ddd83c237729a0c1ed18511d260218748a633168498c533f83c60592900c66f24014b7e09492dea3e30bac8f8533d86c63d32807c1f3201d480e2ca9202a20f04a4883483f81ee20fa8bac67722e944360f6910c9e4f1974793533b8cb211e4158932fa65e4cec05e515b88de11b41d8915aa6770084011829701e211b299cc6130e314cde0cb8580a6671c3498b532f81ba037c14b803508d94c9e255931f85ce03ca98dc4a70a2644c275cc34d072d1c8e3918eb8a62f15742e25311841a4a72982c21f04b94bce9489060a5b3154c27952c1898246d2956c639045e19cc8dd478d85ba098a13ec639045e19cc13e91bb102e1e3293ec21f04c14496409801107e1094e8928252a4a7176433b8602a3ef47dc332523182e64c02910c1010e31476e7c7807ca37b0e2c8fe5169871e366288ac39d07e91c668928718a227086496050938b12424a872ce711cf2193c72050938b1a27da837c59709e9418e4bd858b1201408608a85caa0331bac374840e9f93108c10e4f0f8dd2175c31448e591ca3c3a7d3c35505523c6241ec8e519a220f466948e591ca49f27b6c6eb0a4e0cfa791c3b714b13be628f8f6c9d3301ac0858ef89cf710e42594e578eaa0562729c10b222539360268eea9c8708841214e3d898215fa71ac6c3204a38c62f180369c130e7c22b4dfb8cbe487a6f6c2251e4537760da8eb68caf37b413686569b63012421685ef077536be0948f889b371a041864d99822a08441868d938b36467a6adc1ef06f5348e14882bc9a430b7412f4ccf8596042476e4cc980ae02e265fc42b01fa123c1ce8cbf1dc24b72662c7e9095932fe215804701fa14fc1dc915f095932c6046808b01be3196011840a8efb1b3c2e892ad0de91d2e30992d8814706a405142338e6e1df41194135826a319420e842308521d2c7464c938b3a13e2632c74b1d3131662c484bb09b1313e3898ebd1e8d30e610a8cce985315ec0cf48b387120dea43ec41d1d1921ee26886c290f31afc1a0424b8086024408d81cf0e9203e439b87331f5e0064409824b02a51d2e20a9221197e1c3a0fdc1dd026f14140aa4135826e07ec09a40a38542028a0fdc1fb082a01c4910821d987210bc21a8e9a83f701c4829927c826b04dc03881351bbe01c421d8ddc826b04dc038806d10f204d40fd81cf1b3210ec6cd41fb826e087407f803d00e201bc03681fb1c623664729826d1ab507ee09b821d02f203fc038806f087607f43ba872b03f63f2471a41fb80e2395a09ac1fb026e10ec43c821d02f203fc01e874b0236073c09a474b80e201b46cd41fb90f621e409b821d00e201bc0368e691c62366408d874b06fa0e2499981fa8e9704c403680711b32046c0bc80ff007a105407480d90052006c18691bd1d3610d49798e8100f60f7c39484d30e9521ee43c8137043a05e443e4879826e08740bc80ff01b201c4037806d003606840d481a310f238c46cc8d211b5e073c05c829910f63f1c1558e091c86403410a82cf204121ee03680711b3201bc7188e5310f63f2413690270e4e39ec3ca834d23b6390a43cc21d034204dc21d8879035201c44598d2291e7164c24248b381b2006c05d80b90d0e039c0128f43033d21ee03882c905aa0b3c726834d1c7921e60d180711b61200e3688509100645a23a6c7350145195e1348dfa826f01c4035821d1946195c09b8c65198201ac038806d189e073c08d816d02aa3ebc3ba80e701b2006c08381fd034206a40d18c2918b202ec05c91151dc91d260d480f9014904de0358071026e330c872874911e622cc663474980e201ac09b8cc300da313c08d87490b3610542a88fa68e9301bc038806b190a01b462780e701b217041088cc5071e0e2c0ee8c99196233041648109063a12447da8879266a21ea09bc06b00e21054014801b026e134c26b8cb507be1664831413780d601c40368c4f02e204c46c981371852036400d8749017602e4343870f00e201ac23d8cc1085632d23a4c06b00e201b462781710a7204c4445888d0b3e45fa09bc06b00e201b4627811b026e31640ea9093199104de021806b00e201b4627811b00de321407480e7004a067c0d081370e921d343a78737220a055465880c3039e0d340518c6519260a6414e92251931364e29c807100da465447585af0a69195e03580711982195c41e8cc29993010c0d38136997f00a400d85971b25195e0358071198208740368c4f023641bc0a7816d029a31942e185c1198a1c3c340849100de01c40358c852032195c16482d719321a8c6644657a4a601bc038806b190a)))) (q (q (ReplayFast.packedGroup 6 0xf0c27c54df897e45fc27c855329bb01741f080350485536e36b814f267a21ce439850aa9b312ec9fdc84b1092202475d93fb0add52ee337822f29754f762e9866f27b9535e3668f62a74f4e9c2fa54d59e8e212c42488311d7644e47af84530b46160293dd27b10914bde1ac92f6a96f19bca5b54d38aa645faa68c05d21313ede7db8f18a7bb190c9ee54cf86f60bb4174862ca95f100c2245485845e0bcca428380a877065ca575433a86650eaa66c4c90bc2501aa65c4c923ad527e339866f15fd50ee8df836d068637b4a4f86eb287553267f584aca98f1f0c39954c5845a52b2a61d22b06aa1b046f6862aa3f73c641aa8317050204c48fd54c1a47a1be2a5fc643147d52f611794b5a96a1be2a5dc643296d52e6339866f15c10a8e14082a2a96f1bcca5acecb24b152ce40b87f324b2525426d54b186960c4a83cc35920f2481aa0dc6df283552be78c94ad86960c42a0dc14f283615ba9bbd377240152ae0a18349062552a61a29496a94f0d8c1c054a586be5272a51c4bd0b4a15baa50c4030c59527e244833aa93b1b5c25e85a51fb61c5aa19c0312865526e253862ca93308bca4c44dd829e13725edc66d1da22f6a21fc64500f210fc93b48458ba22112a4cc2f30545525e0a18312a92b04c47f354938dca3dd2a48c22d062147ee8fd948c9b0705bc6c1548f83ca0d429b0d361291b174c329522ba456503a781cf03253d522e1a28310a9130edc8cb5487849209f2921c8430ba6490aa42c7bd0f3e0a8aa0dd41b0a15520e5bc835915dd520625292c308e541d60389074903b00d426847d98eb61efa21fc81d0fb210faa3fc59f028613ec18b805d28fb40941f053b1a7622f6aa3dcab3045e293aa3cd015089951de8798412a71b1b1c9c6546d869251b2a16c035285951d695e84e09d7f3afc7a347f98ff2214c8b047a185e61c2c76a87a1238f0d7c8e382a2a8e7132476954718256059a9e6d3cd0e1551be26486c2a8db3c64188546b909621244188ebb239551a618883452531519e2d29465900e15baa31c327069d4a668d380db03ca4a628d3c355234e0d4297bc2f325ed518610f862ea05720e4815545f894611b2a2ec5d728a55136373944ca8b70bac12e54598806113aa2bc221286151562eb8604a8a7100c9ce52658da24992a28c67d2655513e33e8608a89b100c317544b8386071c08680bca893008401a83dea88f175c8ea5445a88a18ec31e8a5aa88b2e6c3238a7ca8870bcc1c05441864e1222443c135110d50b601884d1285950fe48a896712d218f47b8543d813600b4a07543ba7660db40c88165067150e6362925c8413503c0e181c70042082405e543783ca070aa1ac09b013a0d4aa19c195281d43de04d90f6a3cb025c8f2543185b60a5aa17c34f1e4e1b0aa16c5dd0d85472e2ea868b23964852a15cbe30ce22b5aa14c209072d4bd697a8714a5670db495954279d7650962d2931ca84718bc31594218952102aa0fc1f306a14dd63419374a83b0d3c1a88ded0322065495953c7a37e0db49e3541b9002202a05cc0530171506634486a6a82f287c33989bca82b0b7435354138dd2178c361541180a6043c05c44899bda0d3a05ac59d016a0f5c244540f86aa0d441728296a18319fc860540d8c82291aa05c05b07c150263629254a80f1b9c36154058cde19c44dc53d98cde4f62a01c377069d3d4e7a98382a8031ba471a53ff8b2213049fec05d00b213e29fdcf5f0312458a9fcc3631da94fde1798ed4a7eb19f435253578d024d5a8c2d1850ac94fce35293f19b361aaa9f7c68927db0bbc35452098cde482494f53eb8ce620e29cac59b2729092e033824aa7d316245e853e786b24e029f2c3b717214f8e40c87bea7c301741f153df8d161b5438951978976465a9eec22f1d994f6e08680b8a7b319c455a53979ff24e5a9ebc5990b894f562828cf4a7a720ac3ea53a5a74a20721a3d1bf06da1b941a393c6a6c71c349b153d1904221227e9c5d10d9e3f4a8b5c68907d218521ecc6090c060f648b553b78d124eda7fccff90d59400e80186aca79f1ba419f53cd8f823fc29e5c7bf0eb6061a9e4c115218a0c328cbc6c9232d4f1e6f6833aa78b1fec3af8186a7870d7c1a753c1829e1fec3af8180a77f1b9c201852ca77b07e47f853bb8ac61bf29dcc05501814ede17786aaa5870ec49614f0fa65618b43558f0f1eed4ec633793b08ca317543458650a76b49b435253b386da0d425edcbdb0ce62b529d8c67115a14ebe25b84daa75b015405d53ab86c60e0a9d4c66f17b94e9e76586f8a74b1fe427053a3899e06742bf53a18a9623fa9cfc0a105854e763738628a7370eac250846ca7331124028844ea72f12943505395833e0d529c9c36316514e461bc834ea71f0d3c0f5819ea71b174c337938b9e0617d29c4c54112c94bce9798534a70f191c31d8a90a70b1b5c2d28ecea70703bc1bd48e1826a23829c0c36326bd4dfe3458c12a6fb132401b4ff79fee3d1a89cc66f22714dee36c83630e294de6373852ca6ef1fe440e535ba6b621ba9bac3cb25254dce19e937183d204a40cf51fba3f6136a9b7c18906a14db62eb86e10c514dae2d2924ca6d300dc472c4cb0d8520f6472883ca6cf132c0af9184a6cb04cc37b4f639ec63d1a9b1c5630b894d8641a88710e294d7e8a88eb2a6bb0f2c226535b909a) (q (ReplayFast.packedGroup 6 0x24b28d2cad90a8a24aa8cbcbeb0a8a26025cecb9d0a8e14f45d24b9d973a15045f54f6b876e3c0a5f6d1a91ed52636373862a93072fb44c18543173d25a64b4853b13192b8e89e834e926f2b8c576853f126d433e29990cf0a59459e22793991ddd456e5868959029e2dd27b5c59b07923dac27d84c30b3617342e281bd1dfa12027b1c1351175195614086549e9b065c2c14f399fde112a792c6d5181d2bae8d285828cab114c32a47bb81ba036c1bd44dd8746103a104c2091e92050c18b8f190322065c26e820d21823c9226ec20902860c5c78c819703223d242cd8f3f0e1e3c948218f4d0412050c18b8f491e3206440cb8f3f0f763c940fb84dd2762166c2ae8f390aba050c18983171e32065c0c4822d1e921afc36084c3283a0d7c1938f630df24e9c42488550ba61f048ad8383240e1c24579949d15d5456e5ba8db516f93d8e31a86410c86508c53147bb84123cfc2cd870f02860c5c78c819703223d2479290430f763d3683786bf28fe4ccc77c844e8f7708240a184dd1e7e0c5c2cd855d0f763ce6a6e84f88f773d240a183171e3206440cb8f3f1e4a0c4ca5486bf283a0d7c19387bb16c13c962cd81c900aa166c0e480bd1e5217223ddc1f717ae2b5c90387bb179e36d636b8db489bb3cfc0a1831309ba41bc35f947f1eca0d2a5fec297069d20060a194b089bb157c1a542099002137410494331e7e2ff47928bd5164612ec2c48f38980b168c9884bfd841220043668f3f041a166c0cb835106aa07141af932f266e168c7b143478b4a0d1a26ec66f10020824a198f4d1e7e301426e8acf0b1212ec5fe44dd9e7e13742c484bb1e72456c51e4f398da64c447a385a327f5137626e8f3f0da63ce2602cf3f159650cc6028a3f22b71b34a5d4c059e7e1b4c6024f4da9aa0822437c589163d2006104886f10023c925edc58917a9200679f8bdb15aa2d7c36383591e9a1b344008bd49e9b2d7c1ac819706aa0a043668f47109629cc3cf94989e4b3cfc5e1486f841221bc7924bf58d9a21b49da486f8cde3cfc43794d51e9a2b3c2c484bb0d9a2fd47a34f4d8cde1b1c1ac8f4d0b1249527a6c6cd1e7352ec536486f9e7e2ab4366886e9e4b082479f8acb1e7e1b34602d4bb14d12ff654f8eb317eb212ca59864314552e5e9ee8a6c90df4f74524480d8aae52ba400c58924b917e636992088a171ba431544dd8d9a52ec5204347897a3c92104c2091e7e40f45f184dd04123cfc81e85f910022b5c5c983b70a160d1a400c2091e7e40f426c8bd68bf3082479f903d09b253cc26e85f90fe308342cd86b38aae17322fcc4d9276217e426c93b117ae2b5c5b09489172517e6363855717ae2b5c5b083591072216c8cb886d105e0ed48e594af17c1142e1178a7489bb082479f903d178913662d79202868f4ddc62c42a58b46172a104cf3f27620d1c26c84dd041208342cd943317ae2f3c4bb8b250b4a142a104c4dd1e7e4ec41a384d9041a50f42cd819706a2503c1aa8209276607141af836f0042009c140813101424cbc99b85830b4612dc15284db0bf21fc46088b4513321ff436b8f24854b1c2456b8b2514ea3d34117886d0f3e0a9226ecf3f068e2f1226cc4d909ba2f5c3638ad7179e2d841ac94f889bb2f8c0cb84dd234e13640cb835106aa0b94140940f004e00841af8f19287a0c44195922b096e17e43848ad716c2521453a45f98b36065ca2581310502136c8fd87f70d1220d489c8453266e16c48a781c5242e1aaa26ec59b01de16cc8ad933689b31b1c5f68ae316da0d6426c94f3101a2fd226ccbff17da1b5c0cb835106aa0d7c14093610d121a2c5fe859b06a23c64188870f25320caca61434789b20d1c2cd870f28da473c0cb8189041a4ec41a4839906260c441ca86a31eee04c4116835f26223ce437f8ee70b46473436584dd0bf2162425d91670add17e65e18bbb097a17e443787168bf32064400920124b2142420d8a690c722e6a26ec5f929de1acc6028b4109ba2642359c725240117e65f28b2912f62fc45cb814f07da1aca26cc5f928ca065c0c881890b361c3c9d893f117aa2f0c2c493e518b21fc440394a309b22baa3fac6e5277517e6a328197032206242cd870f2762524c2fc93f10fea2eec2c48b57159a52245c447f58b4a12f4a3485890fe94fc62cd856326c617342dd820b01e212ac9f85469897a169458d896b29b62d522fccbc70ba6166c3878bbd097225bc5678b1f16b2536c1b185a326c653bc2fc85c8a8cb166c3878f1928d20d42a0dc191283d49d6a32885a8a17162425c86df029e506c28581890ffe070c3f99274a9f3162440645f983ee081490391a70f7a06d440b8317045a17e2a7bc7dd0fcd519e37093ba89b312ec36394f7076e465c26c83590fe2519c5ba54f796a22e941ac880ca9130d64a444fdb8dae169425e8fdb0e2553d62b185cc9e53037c2dd4461a87a065ca078f29004e03cc23085b1266d53ce5eb8589178953c61db8b9290170edca7847f58ade202c3fa8c59076e2c3ca0d895ca9e3191493b54ef876e2e2aa76c59f09e920362d2880ca9d73cb41cc54e98dce1b0c718c5e11c61218633f83c908fd203625e8861270a20341af936f0add539ea0980369b6b1ff475d84bd0b4a142c38b81491b6953962d293faa9ab1b340cb859506a20d541af828129a9538e36993dca9c3) (ReplayFast.packedGroup 6 0x2b4455e9451185a0ed41e083cf25de2b2c4d8858d062604c4494854b0ff213827bac7af24fe0c7a3d7c31f14561ebc37086e715ae561456647af863e28ac7ba87af15ae190c3238ad1157a175ca288c2d0cfa0f3c565834b1252152c35686a5071e3ddc344862f08820a9462747af863e28ac7ba87af15a21914a338abc8f5f41941a485d728a230b433e82410f5e1ab469f8f770c5e0e8c8f5840a8f5f19f461694510bae419422086ad1eee18ba18fca2b1eea2a7c569863d0c7e18e41248ad7157a2b449dd855b159a3b9c494814f06922ab435e930f076a0f3c1b1918f15960c7c2c3853f260e1eba7bacf7529262b5a7baca2b0c7a2b4c3748a2b2b062b347ba8ad72b0b190c3238ad1157a30b433e83b5079e2b2c8a19540ab071ba4ac18f7515ad560e45e88bf145618f43218ad315a256062eb94ef28a155fe2f084070c5d530625c853d29811c4e367868b0e254f169e284e0a7570d6c9d5557d8286465249bc92d126d55ee2ef862aaaf3209c438557786860c4aaa2c343062120d62e9881b106a55142fa5575860e0e5aab9c05d18a1490e3639242aa8314f4aa09160aae301b41a88129006d55be309860f1cd948861649220aadb0424257556b8372067a80dc063203555a67b38260a8ef104ca3b8035065e098296ec48f0a064b72ab3c3ab1e2647842ef8412aacb12541d083f0aac704a49a0556183aa0552848c1dd212134a60bc81731a51557e2ec86649c7b164471e555d820201faaadc72d00f955663e483ba9b9f04841a04d8d9b1a373c65555578cbe11b2090c35f29ad046e090811b09b555563448c4eaaa701c40378e1d0a0a3892aa8c16f02da31aaaa7c06f00da1af419f554da3721862aa5c10101fe0e126bac06f00da01ac6238d7f1ad609dc0bc8d75061e349a91ec4b9247a1bcaaa4c5051ca1551e3378817106246ecaa2d29f045a0a0415e55438d86139418b554190964c1e3f99306aa7f0d3c140929eaa7b1ba41a0553b8dd24baaa9cc35f227d451633d914488df11bc33f912ca91b18949f240a38086028a90cc2cd243135c60b68d709d23168c7484d198cea3462887c0b7221d3d362ca8f4ca53f19bca4648618b3a21828bdc66f253d3756341917a9ab307cc6ea40fb81f6356294ac679252937de2c78df6846f1a1411b530982464cfa905c0352415446603393089f63019c7d84fa980ca3ea2241c1d122311206241870d090135c60e78d70aa6f10bc020807ca5cb1e14396807b000e0942728c17325ca108c783884f002a00147284c2f812630ba9f5c6c727d50c16363883885ff0c1417f80f2aa6b016c78e8146aa670134044553180b60f7aa97c22d0bf545468a886f4a0070b849074d53a0061a92654cd53195205bc6c544878132027c24354858136027c2c14d959b2a32e4a428cd2aa5b057c19f552b892e15ac62a552986561b0aa93c69d0d55549635f812eaa47042c05e55218bb60f1c3005377a6ee1822a8fcb4f0d162d42a8ec17902da3122792c6cd1e49546e31186c2aa33083488b45c78b46171aa8bc6e90c5d08de2ee82370c0554562ee9348aa2700dc0ca8350a8df1baca3755119c16334c1348e36aa1f0d440f291a6a5fb0cc43614e3f8d3254243544df78b5e46c269dcd3b18c24bf461b4d1b878e130c27c4d198d2a1992687cd3f0d55239637388e498a3027c628429f9a1e38fc68d829f1bf9343e687829b05423462687cd0f053a37daa86c0d701c60c324c6c62d131a3bfaa85c4c7255134fe0788d3eaa130b6c1708664aa0f0144045550586be3b02a81c1e902c9540619583509f2b03b47ca54ffa5a2431aa7ec05d0c014d2633e86029a7f037c1864d2d808e4d22628c3a5006d30fe6288d3f187e05cc69654fb82aa00344094d7182360552633c307058531466338c5102f235c2633c16d02de319a748c4971d2153e61d8846aa9e70cfc19d81ef02c953be9549473a66651caa21c3592885536e6548e4904da388a794c0db1e513c9636b8f24a9ab0ba412f54c385da1a82a59c4a7081952be2828c2ea9534b44355526b8d8a49aa864c67d2191528e217827ea93b3eac19c54898cfa08f430454858836330aa3fc4cb025d51b609a8abf115951a633e91aca5df4bbc76954658cfa08f499552ef82720c4a55fcabf18e24bbc6f5530b867e3aa609586c29d3f3a7c9858ea8a87b108421d8ca2992f04e401b451d8a3a14443614abf957e325aa19c6a10d5550766298505198d4fc609a88aca7cb0bac12f4ebf8d9a3afa142c2d70509313e3668c4e9c0b019c70253b589de0c5a9bbc3df0bb6180a55fc27304ce32024adcabf12b54d6e6568e4b04da389a999c6eb11c9325e70892ef192d4cbe02d90eaa533049c361525da4ba38441388c96a21f1684887525d84de09e46405259a6b64c7292acfdb179d42fe1b790bea42f19ec8d64fb79f6e0c428fdd21723f6152429d8950a42f2d8c5a48543129d256e4ad8b6c957f2afc29e8abf0a9625424c1c9830a7a152c4c251fb929614fc5a551a58d9a48228cbc6cd0d8e482426a93549dfb129c2274ba7a32e14f42a5898a957f2d8c2a2894e930725ec2a28be492d3260c4b485490a7e2e9a22fc45f1de9256e5bb853f12b511861bb846088bf44b422f8efc924f2afc2a3854b124d2afe55f854d125525e62a3854d12f124b68d2853d0a96))) (q (ReplayFast.packedGroup 6 0x33c40888c1d08765954b288ceeacab025c246873caca7100c30d90b302ca04ac8ea56518c3618840f386c30aee3be2b27c443011142ce85990fca04f33648fc9026a433417467350ff85f633da667d23919c51f6e1398cde85f7123c03484212c9e1f6c90c827904de09d460e8ce719c2337c8218fa319ba33a40e882fb23a6004466742fbac9e1f6c90c827519be09e460e8ce7208633741378ce11f4633a40e88109059a0bec14c848f00d21f547e088110fa243fc04a864d1bda338a3edc7db04f209bc13a8c1d19ce338466f90431f4633741bf8ce88fb718342108109091e1f6c770cee107e520a677083f68fb70424210848f198a0e74675801700120b34084964f05f20a643068421091e1cac3c1882900fe09443248c1d19c217ac028904b19be0a6c6718ded0c9a43fc3ed9000ac9f1084084848f21a21eaab26c1ef02d2145c679842519ed31be63794c2ac97123c678505d8396592c66e905d025205a466d81d7237a33a2b25c1cd220e336ab24ccf704d6405466f56478816591629396438e2233d2820d0410a6d5906b208cb908463a22b20c417083a3332b1fc311062601640a3563d84f209cc705563b8a32143c36156398a3e14947b34dcd9b9a58de63081771ad934960bb817d02fe34927ecd3451fb24b22295c52b0d8558d60b096338dd614c26e4cdc91941421e0819087117d58c60b9815886c3041c0328175086e12cc3f487e50fd63ebc40987771f420d8465d562f895252343128035082558b60e7850302b1561e2479586aaf7008c206535b80ba0f9291fc0f7247d435e45f864f1b771f9c3ee84589b670b5c138873c9aa3040c86b4c0f981e190c5424d4b8d2a55ea6a1c01507e131c66388e031c4e09a46564c719a8609c41358c709a8737ac13b8c809a6b0d540f5834e98ff49749ad4c5f9b76317c6354c7b84d609c463d4c5b98fe36cc1388c5a98ff09dc1358c5c98f31b0c637c65d06a930ce6a88c33188609b46a54c339a8609bc6194c6d98f231fc69a8c6d18f231fc69a8c6e93cf279c500854913d1279e2a1853f13cd31fe63c827504ee09ac63f4c6d84de31b271fc6751c7d58a633a870f0d4a58a437e86e30d2e163c64e85baac5319d4b14528b835a4a2a4d7c35906b626bab15c1ed06a158a62de870eac4f108c20b8cbcac4b044c04656238b1a2f02b10c4bf280d587e25c853d09b5121e3418486ac3b12ec09984daac3719f48db56198aba1732b0bc557082558561e791ab24d1121e2ce83d5090d4b661e792d8a4bf157483750f78cfe1a926a1c27104f2350a6e3c34924fd369633a86a09a6f371c0b98d84843b10a410e4d31a4be34c2683cd071b4a069c69b4de98b3643da69ac27104f209dc6f4456f897a15ba684c1a71a1134166828d34ac27337c2f78ceaac23163c2c1560f813e0274851560d834a07f2b05c4ef07c5411e03480fd208d58267e083f290b3216481dd03b2595581eae4844c87b31a0c1ec5605a3421212b01c6830c011aee2ce83d50d763752155c2ab05be0d540f580f2ac035804146834eac0300dc0ce83509d733ae415f50a5813a027c85255ff8522348cafec2c1021e02eaafdc31106260164aea55f98b8a57de38686a4abeb04443a14ecb9d9617daaf9c5572be316bc2e255ef8716403aaf6c7cd100957ae14891beabd30b2412855e79dc25592af2c1032a6d578e11095729e0719bc78155e18da64542aefc4a90d495776254844eabb737fc35255d98a96261aaebc69d0d4d575614882950485574e7138d8f063a397aae8c22f2659573e2898efeab9b0ec42bb8472ab974a6401b509b8042426aa0fc05301814cde1168ecca00716741ea84f29c2f4ccc01b4dff8956400a6f9c467266d32760f6941e98f337cc64e8c789be737cc13682691bfd37ce6f982731c2d57261f2855d07c1571ead5827305ed21ce36b88730e2d548e2c7859b033d012e0259522ab8b498c2cb85511a33016c279477b8bbe3462118c7810ef608c2ae1c6830c11570609281270afd56fe2cf84f8a5b312fc96c55bd8d2a446a681c1a90346340a72ece5d0c223862addc2d504a94ce624e9338ab7303dc03f4df99bf2380c72582671c4d37e66fc827504d638426fccdf904de37aa69ec6c90b1a20e269acd3519d934ce6998ce09a73008c0444d359a7a069469a4d339a66069469c4233808a0a8411980faab5700fcad555b784f20202adac03f00f94bfe97f817f02e6362aad9c02f07c156c608f81549ac3358c2118d60ab5f159c0cf55ad87520f8217bd00b05ed56ae139807aab53140c2a755a7807601f2ad2c4530af9567e00f959eab4700cc00f86790cee0f82a8ed035069d34a60f88168986b34a4a8e8c34ab431ea4431559f80660f827d2cce919b233847d28ce2ab3b05b46734f81812a0b1c14d8f808f971f2c39d559b8d0a1802accc22505c60972acbd305009e0374777559583c6070aa81c1292a05564e0b4816701b6007c044559189420eac209558fa09656361a18059062520b630792db0f1220b4324558ba26e0fccac4c011002e3c32ac3c41f0959557e33b955ea267119c89955858246059aac1c2eb04c54c5e0f78168a60f16c42e251eb8a963dd62c69438917f123425743858f820e1245ec5a30ff3165c98b47af8b1a04cc270431f917a22fc515831f0f5e3dd456b86430c8e) (q (ReplayFast.packedGroup 6 0x336c2808fd88ea733cc0358cf710ae37fc67a82e10ea6336428096891e6a0a64678968b19da12a404392132d72338c67481e104320c747ec8cda9f570ce40f18ef1003e3eaa776d15f2d0a3bb2973cce705d20c9c9738ef09d47105421a840d074633aa043c4a9022201ac04e929b05ce33a4079904d05aa079c0f08cd919ea336c18e91dd010e1d5c7c596a5042a093c1358cf6810f4b2475184fd19e611140438023284141de42b86110c1e33b483b8cf8ad4b410c66f47b98c16042667882e319c6025416e8ce505d633e403282c501e203b408484930e8e1cfc3dc87630d26193c3888cef19ea16ec2b3857b19b647740c7564799f2124c084860b058a03c427e84032c8e336403281db2d423384171861f19c648a440886930c9e1c446778cf50b5e4782b50c1db00ca0c7497c87d11f6a1e0c0098256a5f3003400792f8ac8f101cb23471f89fa182c20a840319da01a438f50b399f2127424f849919da33d4677877b0b5e3c4a142c499050939ee0e781d1064b33641998ce885f302543128ced00d233dc07a80df01b6037406b8325183a0444b5c8cf119ba339424782c7053609d47bf82f903a61eac67a87ef2d4a5a82192c62519da33dc07a803f085209dc03f87270e5e0c943d48ce5058e192614d82f8864b33c4192848f092633b43128cf8864b045466e8cf101ea036c3a787cd007e182c04a864919da108c19288412d1a13f400a872d0eee39ec06782d105a633a467c861d0c463e3466c81730a0a054c67a831b201e0df41004f8d86663aa40b54e7b80c621ac4098cd9039a074466d8ce90666473a324c11519ba33c407a80df007e018c04a862519f233dc169843b10d6204cb468cd903a65b24305822d0e5e1cc441587ef19ee09dc21d86491cf6584c8988cf29c0f044c60e803f19e203d406d80d3091a123c248849319de33b467a8cf90756149ca109591082a42cc312831b2d5e33841278f8d00fd32ee0898c1d022a337467880f501ba381c6708cbb2db6097a65dc0f502263074678811519ba381c67080dd2dbe33b465d825eadbf045466e8113183a05cc67880f50846434cada4cbb81ea044c60e8cf1022a33747038ce1044e00d40b981cf00c6037c20684132c76105427e8cf32b6a1c9c396872b0e9e1ddcb5a8159197633a4b6ec31b06fa1eeab6dc48d091e12446778ced19ea58e4ac84e07812a05cc0e782cf04d2381c4359301063612442498ce719d233d467c96d98712403ab6bc1732dab058c66c56d3858e0a6c141569789fa1414b4b511183ba07640e98cd919b6444466e56d185d200c4b6886c326661b9c13256d180620ba430e967904c95b3e3e696791d863abc676860b2d9b5adc1fb56cb85de07dcb608116ad93149c67a56c783e6197cb62d6110b755b0e6738fa319bd5b060888113088a5afe356870d0b995af63078cf6ad77589467254fb8fd21f947d794faad7301ac08980f2aac7445cab156b7884633c2b5ac09505a21f42b59c0c701a2123c2468491092633b46778cf519f2027cac88dff2ca23392b58c0c701a235ec08a848f091a12442498ce519da33bc67a8cf92ca25642b57c2692d5b339c1968ce0a3b340948ec56ab99ce5aa61968cd8a3a70fcc8e9860b0c2233e4670808527c95a9e08484170fd222fab52c1cb039e073466c8cdb0a2e04a40b256a383e20592b50d58719e55a7e20b8ceb00a21054045569d87e65a6e3088cf6ad3304446bd8c1d2d0609cc01f968cad2f05ac66c5695843e0c5ab49cce319be339415d829b2d2d18160108035044e5a4c1128ce3045a037c088811319ca0aec14d9695088633dc30296132d2f09d45185695806a102cb1c85caad271114b1d840b01be02229ead0bd27a95a460f28d98ad130e3c673515f873a5a0c24788572d125a2c2f78ce502124f4c3088ce105d65a441f89693094a33bc45f915f1b615a4e088806b209a03cc66c81e727a95a461ce87cf0f8e36c2b47c27704ea3074b458ce4ad1b040c03f53d3a7a60fcab45cce72d120b841c78d99291f0784a47568999f20bec6729687a02a0c5ab42c11107d214e4b42844901195a160288ef0ad07108c20f8417183a3bb66798eed19d55a0632f86a0a0b30a6c82c567f865a339a9e9d3d30c9159de20a84212ced59f61548316acf7128cae65679864e339ab3bceff19d959d6221808e9d0b0254742567384de33dab38c613093a3f043c183f3002e1d2ab37c10905ae09b42119338acdb04140e99664acd7215c85e5669869a338c71587890f721a4c326864f19de59662bd8f12a14f030c307826f1c561e243dc90a70c9e596467750a7a14e599e2498cf0accb183c137965b2cc70254049966199c6597e1a68cdaacbb1934349565b8592019c78687451efe084c10c88110532338c349834d0c9a503a6d9c60f21da36cab2cc26f2caf034467882fb19da5964b2d965719d1596e0ef81d719ea15ec66d565987561284239864d095e429c40887ecacaf33c417d8ced0c1e03440e582c92cae336c0ea81d919b233d42938169063609543c487ef2ad9595e2bd8cf503ba3364b29cdaf19cd211e678860b059243b442b807305de1cf42478493092233b467c8cf500e2594466e8117217a33a44238cd903e2149cb298efea1db000c00790ecaca3182c0f384a700e218946708cf7059209bc42b869d01e6) (ReplayFast.packedGroup 6 0x218c3d1913519de1c4467a851f27aa57342bb840b0cb23b6c2218ee898cb59e467441f585f233e466c8c1d2dca07d46324425887a33da17cccd9010a036c07682f904be0974212948d0c160c6c6768fbb183a05cc66e8ce703c2079c0f291dd19ea33a47d090909f7733dc777808d009e014420a8ceb2c260e74678848f27a50be606d80211dde0be40fa8cd89f431d443ac8fc50fae3e84109821f044a337c671934505320a6c9128ce49f43097ca46860b19da33dc24d84292535319666e81e519d2079c67a808505f210947ec42f999ba07940f0822506ad07d660e808501fe05cc6328cf9084a087c66f803f00f61c9c3a781f5039607ac17c91dd02a9319660e817301fe072cb338fbb18ca000c002803f1f52337c16681f5214e3392632c173010a3eec07f81cb18ca01ec00684e698cb5b940318085039603fc7dd90171efa336c16c81eb19d1031607780db088a31940444085810a336406d80ed018a307477780212cfe0972062c08519b203b467396ed065a4c12042c0ed1f420c6c0428c1d018a5b940b9807919f23374b7681e103ce087c91391dd19ea52343058ced2122141424d87590fae0fda7d0c0db01da0974010821f1dde5bb460e4085810a036c12c814919ee0d8467282752102337a042c0db01da021412f40c599ee30740e580ed2dd609dc13c8cf519be339c6729305244e0cb4193831b065e336467480c519ba07849128cdb23ba0aa47d0877b0ea21d8c965818f0e2233bc2b3948119f11096076825f19ee5234676825d0636182c0e580db084a445460e84292dd633d424d967f19b2141494d8f0902b15bae0f881f303ce33640628cdca22b33dc7778f85009e5154b09891c884b523467680ed04be33dc679842504ba0c6c30580db2dde5bac67a81f103ce336466e80c50a0658b4777875900a21f5c88a8ceaadd7523467680ed04ba126c27f96eb1236058466c56ef99e607bc0f98cd90a6a33d4280891aaddb337c13b8cf6add714040e580ed04be0974a46860b063633b467b8159084a1d643eb929aadd333cc8fc817f03c63372b72d6e502e633640f78ce903e2590ab73c59709f15b9666e81e519d2079cb21529b8a0a0fda7ddc31b1d5f03b4b4a825c83eb33dc062cc1d01fe03b40628cf91d5e3eec13b8cdf260a48d494d831b0c1633b421481f519ea07b466d8fb30eb23c1c3eb872d00fa00244208cf09f773abc0628cf9183a03fc67481cb01de03b40318fbb06363ddc66f803f2b060974acc807b0c16188c312821319c61c9c3958f6719da0b44b5a8795224e126c6778cf52b9a571e32682889f77307407f81cb01de3eec66f803f202e01ec66d87270e5207b43a787c719ea58c40a984fd0a0a140400a8ced19e644c46758db119e13eee0628cf9183a03fc94d8ced085207d40408cf50e4e07b43a78fb99f66336a757c0c519f2307407f8ce9039603b467282cb06fe09e4757831b1f763ee2757cc1d04f233a41bf82cb01fe4c1466f803f2b8e0a6414d8ce3044a3b0c757829719da182c32f912719dd031660e80ff19d2031466d81ed2c8521ae43596e3ab320254671529b81da189491341f581fe141424d8e5119e1031606281cb183a024c0fa8ced0c1a1274214871d253609dc10f8cde83eb07dc0a4818903ea024c06280ef0d123074b718035044e087c112963919be104c13b862710d63d9c24c93d519dd5b8e0628c1d2cce4a6e08f8093039603b43a040c581de036c07680e7183a031416982d9059a338c6748ce5044a4a6c0f781eb19ba336466d8173214e337c01f8277202e5b8618d825ca14f0de47bb507780e2215c07991e305d20b7c6718ce119ca025410c907702024b8c853843b19e15b7e2458cf108765b6e08184b2ad5f040c80d53d58aee47dcae64cbb9dde307217cc22519c6087c66f802d004e32ec31282f927aa33b265dc22519c6087c66f84fd006a00b4013968f19da14142818cf519e642f465d96a58b82045ab49c22519c6087c66f84fd006a00b401382d319f25a2c85e8cf50a0a33b4312968f8952104ab45c2d319f20b1c67282f91975094e21482710c22094ab44d59919c55a162518cf486c3044c16e825f06c23bba8e9d5870fde1d621b0ccd9105a337473d8cf70072013c028961328aa339c1938ce919d633dc678842d105a044c16e808d06c21114676848f073a474c449c7cf0f8e0eea1b0ccf119ba33dc42b806f19e611240ba86250802224c67c80f30b96124c0f6836119b54b9eb46827719be339c1968f76a2bf04548264eed891a0e7c22c482da2be20b47768ceca2bf20b46768cf72086337cb478cf09f57590c67c482d810e01ac088882d19ea079c42b84a701e60bac81786aa905b3eac4164fd98e2233e27d5c0872d2a5232416ccf9010e4b9c3a9c71119d1021e6708cf70222021c67c882d19ca40540468eef19be1054028826b0ea520b67d58ced19ee09bc088808d208610542218cdf0ea7584c416408799c233dc088875319ca3eac6768087011a410c2219613289e5a4a7d5ccf704de3bb6776968519e53bb667b8111011a410c678844519be3bb4676475399ee04443a9808d19e21114b458cec8ea733843a98fd9071e0e347d54fd98ea60c6c679806b19ee215c6ff8cf505c2044479a829919e25a2c67684a9010e484cb5c904d19c633a40f08cd90432))))) (q (q (q (ReplayFast.packedGroup 6 0x3e7c393900ca91b0b5c0328493048e084c04287d10f06095c18e8ce719d20b7c45953d5805a009c0ee81cf03b633d466e8ce9094e484a9e9c1db0e56019412396b519c61c9c3e68149001a005440982d50596338467293d3183a48e43058625108233b29e9c22506c25662667c1db00ca091c0b9923127a61c9c39587cd0e9e58c40a984fd001a00548ee8cf92c5e33b424788412d6a182c66753d3848e4bf6043807ca463076c032824700060024002803f02a6337c3ac8faf246a1f5c305884119da189467c91dd89260b643e851db84da55728e9cced23a6183467b51d399da0e74247841507e644567e087e9268544166758ced073a123c034809f082a091c04284a3220a33e488a8cdd089a01ac08996b9205e40d416f8ce119c633a430981d12c125ad288ac82d0b82112a882c4a3010a0b84b5c844ca14f04ac97e44b5882a091c25a4fbb8a4a1b0a7d0c2471caf22fc6774db18952021417088572d711f1e1648105039e085412887810f0a3e2c3e3880f1b6233d424892c71d0a025c6718cef0cbe3bfc78984fd0ace16b26d8c4a90a264c6c2058ceb073636c467b4d3985da30e604288b2985f03fc0bf807c83eb025414d8f7e826f33dc09b83ab074633ac6788481085a257209bc4a7105a3374a59840b09fa144c2938cf319b204dc670862519f233dc42b882919e2124c0fa4829810a0b141668c2e83eb073c0328247086e53ec259413799ee20a467884a7105a33740428857026e07d416282c9185f5ae467241f5a966182c253840b09fa149c66c81cf03ea33a41238e85185e5982414ccf1094e102c28f94b3092643f467c41f5863a395cadd413784d609bc66f8ee319c9021609b8c1d010a10549184137810a33c4043c43b19ed02166788247010a3384043849119ea04dc60e82f91f4104de6788087091a33bc2488cf5026e33b40fa8cf3088a573a0fac08519c233c4043849119ea07cc67481f119b2079c66e81ed23ba091c0ba91050eb203163f784b4810f33c412381cb03ea021c66e8d39183a031467481ef03d607cc66c91dd19ea30e47dd8cf30a02055441487589f7734e460e813719da11149184c399f7633c4123813719da021467081cb01b605d467984450e86589466f8c3919c90316678824703ea34e460e8fbb010e33740428ce100ce072c16a80c519b207c47fd8cf4818b0214670806719e2091c7dd81cb05aa1f443c1813719da0c74b50825709fa004c0628fa920ff05d46794fbb99e2091c09b8ced010a33840778097012603246778cdb075607a40f581ed19b233a467a96a109fa1404205844519e534e60438cdd19e2091c0428ce11a72024c001800d19b607a40f58cd919d205cc8ed91049a73021c66e8cf1048e07d40428ce1039633dc1388fa10e7a33d416a8ce9222a020439888298fde4d0a043ccf1048e07d40428ce10396021c0f081e5183a336c674809305aa1cf417cc27119ed091e081810705f107d6305813719da021467080ef01da07d460e8247088633dc675860f19f220a409b8ced19e202146708067039634e4ac88edd026e33b41d5808519c20b541678ce919c607ac0f98dfa9a7333c40428ce100ce072c0768cef073e12b43f487e70fca1f243ee88131b62116416782c919be19346718ce5049b08841548296848f04dc67680ef01b634e420641f58c1604dc6768cf1010a338403381cb03ea3eec8d08cef012e3b720fac08519c20b54126824719d2445491281f49f77182c0428ce120fe33ccb748cf704e2429c0018fbaa0ff04dc676808519c2072c07780ed088233dc67582711b66010467c901b1053025404b8ce32d0233ba09bccf1010a338403381cb026e33640f781e903e2078c6748cdb19ea337416a8093020e20a460e84231ff520a6414923090bb105c85c482999e204dc66c81e919b6024c0e5808519c2019c0f18cdd020e07bc67482d503e233d420a8ffa826f33c4247808519c2019c0e5813719e6217466e81071052141467a81f303da33a466d91dd05aa0c7404987d11f523f040b98c1d24623ee620a844719ee41fc675482999e2217466e8107091e021467080670396036c7288c1d1f7233a40f58cdb0126474c41487d11f820fdc20a808c9053474c678885d19ba123c083808519c20b2467293d3082a20a29e9ccf110ba337424781071ca2589460e51d3810a5a6c6704fb999e2217466e848f020e021467082d52d365a8242eccf1091e0214670808703c2079c0f28c1d19b633d467481030a0a217209bccf1091e02146708503026e337404381e103ca307466d8ce90206217209bccf1020e474c0ba808519c258b409b8fb8a463036c04652259f1e020288ac1e503de33740b98cd8a14f021467082711f4233d421e80810e4e1cac3a7910b19d207bc0f58cd919b614048ee95609f775ba40428ce100ce072c7be809319b607a40f58fba9b6709c416b8db29f43021467081cb03e207cc0f38cd91f4233a27ddd02719d13ee618e8ce89f4348c466e4eaf8e1a1ab232cc10502020be666e882d183904de0e581ef03d607cc66c91dd026e33d20fac1e503de07ac66e8fb919b10216042967f1d5d02160fa82f919f2021406d8cf70cb233b43068fba8cb33abc17c8cd900ca03b4b4a825f06c21ba430f8ce519ce33e4166882d19ba041404281cb01de0c9c67490f30d86) (ReplayFast.packedGroup 6 0x33d424f874b183a5af44168cdd00ce19643a287a91d0a338c172886319d1417687f8cf08e971c74033812919b6024c00c87d11f821d147c5808520ba33b4309874b1e0a005c18d83f909fa05a282ec71d066a03c40428db3082a42bc67b851b207710f46794db39b6633da63cd66700ce196438e812919b6024c00c87450f5231e4674903b183a20b44318cdca0771c74033812919b6024c00c87d1066a03c40198085207633b430996711e0a109c18d908f19e540ee29384130816182c39ec4150e7931e632c966519ed1c7619a80f101ba04a466d8019004a00ac06180d103b207340eb8cf519ba33a485e882d24260ba467c8c1d19ca3384136871d19da5adc99c471d810a15ce83b8cf6866b04a466d8033004a00ac042871d19c2417407980f52d3a0cd467c857319de31e4676963119ba457c672903b03b233d4293840b082a595c67b503b80560094042905d01e658c466e8d7b066a33e48af8ce509265a7407a903b19d21c74670812919b6024cb26965aac630cd467c96672c61593619a8cf90e3a5af467056318252336c0e6871d19c20cd467c96bd0e3a3384033812919b6024c00c802b004a021482e80f301ea1d1440880d50ece15cc677833519f20464019818f0ace59742394c79866a33e4b4e802b004a021482e80f301ea40ec674871d19c2019c0948cdb0126006408c8613093a31e466e81cd01aa593489b8f0d0ece33d400b83f90b4a063a63cc0f5105a35ec3d2d683267230722b9c33519f212640158025010a417407980f50e3a3384033812919b6024c00c81190ae633b43d28f172c6233d23d2c33519f21264229802b004a021482e80f301ea1c74670812919b604ac00c81192d6a5b1467a4573866a33e438e8ce10c265b1a19ac129025615cc63c905d010a04a481d8ce90ae6487c677969d0056009407980f519b6006408c833506aa0dec1be8f2d19ca0bf43d28763259633d429480cca43f197c1aa4573a0ba40ec674812b025200cca61860b21fa33b4b638cef243e11cc98a85730e1d5b1eb4e802b004a021482e80f301ea40ec674871d19c204a466d801902321254b5a8cf52c9a073466e882d1af65a0c38c8c1cac9b024c782958b06365932b5ac067012658c2b4ec02b20ba1c74b4acce12d03546c67b567d8652339a82ec12922c641741aa563183b203543b392caa0bb40ec674963119ce0ca482e563189161c7467080670252336c0498019003e03543a287d10ece3e2c4088fc12c6233e4b4a84a119da33c43099681002e1d2cb398ce52cba00c4b3e8296ad03122c06f83f310825a02b4ac12919b6024c00c848b0e3a338403380d50ece58c467c87d11f82037c08c801f19de4b2c67a84a719da33c430983a1203a0fccb40cc1d082a0222b18c119095612946d78cf4ab8f075c00c8119006608647428e2b031e12543c0856719de3f14ae38472aa370214137827119ca5ae460e521f88e611b42c9857e8a575a3c90f852aa433149cb475163848e33c281dc12922c51c76b3f903a8c4f187c31386c28193116c67c849d0c16024c67b842924321c7200cc2c50062006412e963119f2546c67680c90032034c08c808506365a04305861d0d3e116c67b93330256133c66c85bb19ea42443ac87d725361084678568180320b14b3bc03104bd58c600c82c50062097416c963119d1594e019803123e2189432d9652aa370064a8d8c650192006401982d905a233e467186250cba594e999968eac6359e400c551b80320b1481dc03104b9032600c82c50062032412e4dafa59633ba064c019019233e416c8c6490b340ec0ad40c980320b1408c8031019212a425584a519e233b467a8cef10b2099418d8dfb1b5e3364282909120773c24ab24daf8062006416288591b5e09926fdc4232d3e30726d7c12906660d4242cc0c9095233b42528cef074212ac67a8cf10032034c08c860b19ee10841f987cf0ec64b2c22d812d19b5032616280190062032422ec25f08b71874a8d40c9806600641628119010a04ac267812d099633642398cdb19de1a84305862519da21642dd8cf480330b14012802b0062021467082c9059e33946718019019240cc14b40c999c20b3c67182d519d20d34019802b004a007c00c82d719f200c4042865d019233d406684cb26d214a409740cdad8e133c2dd40c999c20b3c67182d719f2197c677864d05aa33a41a68cdb01a604642b592cb0ed61f8c22d401999c20b5c67c84a519de12a467683a1095633d467882cf19c60b2467282d519d2034c06680c902320d3466d856b25961d943b58fc10fc611743268fa719be085400c803f183a5a7cb4e4d5b8b4602146d783291f12336c0b4811909fa146c67684231ab633bc81d95649ab73e240198085065205a46d782c51bf633941c48d5aa43f129432d921e9bf70b341638cf91bf6338ab16d0132ad9584e0ee81d903be336466d965319d1558604281649f43059466c4dbb892633bc7d0864f073e36eaaaec1d31ff5523630782d704e209443c487ef2dbd4f563278ce2a01b00c404296d50926091c2f1860b0d1201949ea900d19c20b741128627259a338c67b809505a61d1440988110fca1a4c3278cef23c2131cb3b84aea01b4f541238213005a009c04282d7291a025404b8ce319de0b6c11084a119be5ae40798c1d022a09a466e825102e6)) (q (ReplayFast.packedGroup 6 0x104c20684fd0192336408c882d08aa33740e781550eb21fbc25a47b7848e00cc0ad840d082a104c27e80c919b2019400c81dd09220cd460e882d08aa3374a7d9342866b00cc0ad840d082a104c27e80c919b2006408c833502aa3eb478380032ab50cd6019815b081a105420984cb02ae0c6c0648cd9003247e42208ceb19ee010419a8ce1063a09c4674901b012a04bc3dac34d19c50cd6018826082b7055c18d80c919b2006408c8033003e00c407880df0916129c25084a904ca33d46778cf119f233840ee8097048e0c746748ce702b63eb419a840f011246f460e875782e6337219accd9082a11546d98c1c82b733c412380c919b2019424584a719ea077400c84a119de025c409872702ae00cc27e814f0a02103c6798441088a33aca9b8c1c82af032466c80650032046401981570916129c2508cf519de33c40ee8097048e1d1c7da87ef09fa056c2078415117d056e0ab84a719ea032466c848b03ba33c41238019094233bc04b80650e8e1fbc06f801f0802022460e8cf7087612ca0abccf10066056c206860b0816032466c8019048e1ed467a851319e63c5c60e87b702ae47e421c8ce50eae3c1c19a8f8b0e5a338403e800704ad3c5e416813702ea33723dbc03302b6102c3da8cf50a2633cc06481571e0e47e421c872d0f651ed6123803302b61034305840b099613f40648cd9003204640ee84911f6a4be43138ce08ed31da467547b38cb256dc67b45a78192124c2488cf919ea594cb2c95cd025d0cd6018833505ba169a0adc15b0eb21fbc25a8cf086af0d5c03f479984da476c1abc007049d056e20a80c919b200cc04287b319d2056c06180d103ba073c0ea833519ea337466d8ce5105a04b460e835719c209b40ab84130f3243f46bd85738ae633e20abc0c919b2046427e851323f2055a3ccc0190066104c305825521a21e221abc2e906ad056e3d98ce9082a032466c8019023200cc012802b02b6054c27e845508263074305817319ba33c467b9213048e5acc3cc47b3882a032466c8019023200cc01281db0f3a054c27e84130c16115460e817319ba33c467b96b3048e0cd43ccc75519c21e1631286aa8eab09c48768f0488ab20b4222907f19b90cd60648cd900ca006408c803308aa0b7416f82db19c233a467181db012a0cd48b187d08ea31d5488944558192336400c8119004a00ac04280f32d7203d408a8cf1183a33740b981cf02a63ea478380030e5a4bf21abc02b004a021407980c919b200c40ee81cf03aa33d466e8cdb2246189c12f4283812a032466c8019023200ac018808503b60a0c672835719c20b74143902f2d72045460e8cdd02e611547d485a7acce33e4312825e88ab0b741b5c0312dc10d5e14380c919b20c7410c828319ca076c04a80650032046401980250056021419a87990fa20a243468cf905c236c40798c1d050b045466e8cf702e6546c7c84283819233640ed809500ca006408c8033050633bc1428ce1063a0a1c19a87d1091a33c2142c285050f129c2548faa850b0a1466d812d0c4e0a0c6778095006600c4209840d1e2e13f420a8499050e33e418d91f085070a1466d812d012a00cc01884a1050633843138413081a3c5c27e84150eca0a1e0648cd903b6006408c879d0ea21d5c7838fc50f6e1cb41b5911f19ba20b460e835705120a1c00382f300fd0d5e326868d230e33e2141c4a1050a336c0648cd903b602540328019023200cc10c831d066a1e643d987d105120a0c1b5864d05e659647c18cf50f0a16a4783879c866b3ebc3c1815b2116444a142c0c919b2076c1af828102320cd40c785670e960d5c670828519de3c4c32696731f490a1608c80c919b2076c19a818f003202542b3874b06ae338418e85a719ea08640328033050a104c27e8fb52592115487442858c160a148898cf90f0a59443da911f19b91d2e25384a119ea15ac6774357812a00640648cd903b6019414081890e9603547839229102200cc018835719f23c5c305861f23c233bc32786929e2f032466c81db003204640198031082613f465dcfb50ecb0c6c130435785d618941ab474b819200cc245874b0c4a51fc209474b891633e424f849919ea33bc78b9566866b032466c81db012a019400c87650ece3ebc06a833519c21d2c175852a98f330743b4d11d19ed1d2e24580c919b200cc01883570e3b1894295d66719f10d5e1328413063613f496443358ed21edc3cd87650f06086418e9345049e0bcc83440c98032046401981290256336c04983350e3a032467c82e105d63394670865900ce0d5c3a58ced243233d42958cef2596125c7ce474b866a032467c82eb19c21d2c1738ce30432006400f80dd05c233943c3969b04a11e1e1368cba8e970cd40648cf905d63384033812919b60b9c671821905c2339432c871d01e2024c00c811900661e043c18fc50ec61f44144818f092a19343a54357866a032467c82eb19c20b9c671821905c2339432c82ed19d203c40948cdb0256006430590fd19da33dc13795c70f0e0942064c3350192339409482df05b60d5a3a5c56708e633ba064c33501e204ac01980310e9633840648ced0c4e104c0af826081931d2c670865918f2307483b8ce70252336c095801900620cb40648260a0ef09e467b4c79866a0374865474bace6196438e83350252336c049801918f2) (q (ReplayFast.packedGroup 6 0x31c676847319f2184c0648cd903ba141400c811922c64be47da421b843633940638ced08e633e430985a7010a0c6c4598ce68b4f031c67680c919b2046416d82df19c633a418e8751212111ce10d8ce5019233640ee80c719da14140668cdb003204640429163026e3ed4239831d19ba33a41c68115032a084209bc0cd19b600cc04a809719c604dc6774473843633948b180c919b207740638ced0a0a006408c8fad1f6a567418d831d1a7233a210dc0c919b207740638ced0a0a019400c8119003e196410d8c1d105a33742398fad0e8e05d43eb850799e63ee40454473812a338c0668cdb018e33b40648cd902320d34674831d21220a0e7cd911e843719640648cd903ba031c6768505003209b40add69b01a904de252865f033a11ca06ad1372b120fe2066c0c719da032466c80650032024c0ea80d519c2086c67280cd0cb2182c09b8cf50a0a126c3a387d725360fe420a8017073a3c34675826d2a0e307209bc0c719da592c015821b19ca0a0c01280850cb204dc07980c919b20754049818900ca006408c873f0ec6063c097856702b5086e10d8cf901aa33840648cd903aa024c0638ced00320464012802b010a0b848b1813701e65ae408a8c1d19ba33c40b9848f19ce52bc7d48cf506360c74b6c8ce8826f086c67c80c919b2075404980c719da019400c848b094a12ac3a38cef19ea33c43eb8136819b086c67c80c919b2075404980c719da019400c8ce50cb2141c3a387d7019a12942558cef19ea33c409bc3a10a0a37ec1f840cd83120d540648cd9010a0624a92821b19f23394141813701aa338418e8ce9019a33d4015802501e619640ea801901260194283873f0ec60464968865f1b5d0336015802501e600cc00f803125a231bc9b480cd06a9141e6728283043633e40c480c719da00940158085091612540798cef243e4b4209bc0c719da592c672813719d2196410d8cf9019233640ea8093018e33b400c8119004a00ac7da850519ea42f4241d2d106d719d435641378cb204dc063964b19d90a0e32c821b19f2035467080c919b2031c67682ed19d20c74b2581368437031c67683350436035467080c919b20b7c674831d22c60a0a10dd163018e33b410d8335a0ba339210dc0c919b20354670828319ce0c74674821b18710a0e0638ced093a032466c81d50032024c03287470fae1d147c580d519c2184c08c8fa91e0a095cb398017042a33941f98cdf082a01e47718c1c8437031c676849d01aa338430980c9031233640ea809300ca006408c8c1b063604bc25b91630e8a1d1c7d48fb51e0a3e2c3eb85072ce6095c00b821504360fcc3c58cf100f2108413f40d58062035414186591a423392141c18901aa0a0c018833505d20b746748ce50eca04da19ac0d52ced0a0e0638ced0192009401580850916127424d8cf919ea0bac079812f099e056e2658f2882af59e412e4137818e33b40648cd90126075408c80191f6a140c679850519ea019424181098b82337206ac0c719da592c06480c70312042417591630c3a33640ea809319da019400c81190062021406a8f0706d642449648cf509fa12ac2dd84cf23aa0972084d5250c521b0409740c7821230740ad860b02ae032466c801900660094015813719c20c7467480c7018607740e781d5029633d466e8cdb094e0d349098ce319ca086413682511f3e1c9c04084150816144c81d8cf6818f032466c8157026e3384673831d19d2042460e80c702b6182c18d8019010a0a0c19a852b9166339219ac15b066a186c31084a900321964063860b021230741368e8519c6032466c8157063a33a4019801f004a00ac018834d26d2336c20580930e790cd600c8659018e056c3058109183a09b47428ce3019233640ab831d19d233e4b2d80932cbd0a0e16f82e519ca338c32c826d1d0904de0ab831b00623f94acc825d19ca338c1748659050633a2084c15b0c16055c18d80c919b200c44168cdd039e0cd4674831d19c204dc12e840302110cd609b80c919b220b466e81cf018e056c012802b010a1004b608cf119ee03cc12382ed05be0ba467c8ce52cca338209bc01f0115031e0648cd9003e031c60e852b19d20cd409b452b81a2056c30581570636032466c8031063a3384312959904ba42cc0844137818e307424580250056021409b80f305da14aa09bd6c1026e1156678849119e90cd622a808a818f122c0ad81570636032466c8033003e00940158031010a0cd406381732cce337467c91f10c42186c670831d19d20bb407993692d610cd62458157063600ac0188085066a037467b827904e233948178ce0866b09747ce40c7866a031c068848b02b6182c0648cd9003204640198081082a102c27e81551e0e4b9438e8ce0866b01cc068848b02ae0c6c0648cd902320094393874f1f3e055427e8cf1091a124c24896b319de33e467a85a719c233dc18e8271066a33a467396d9022d0cd60ad860b02ae032466c8025010a0c747158ce923c6338a0adccf10066056c206841301923364012802b0f6e33d42898db3183a47e419a80d1039e076c66e8ce924263e946724fab848e12ba7d2cc1d048e105467b90d32b6d0cd6019815b08261edc67a8513019236cc60e91f9048e103420a84fd19b2006408c8155066a47947838cef0e5a169c0408f9d85f233826d9c03302b6) (ReplayFast.packedGroup 6 0x20a40358085022640d46718e2b0f023f1410c82890d1a458c742471f905a337400c886319d23e2467344b58592123c21086112ada1fa47e087832155032e065882d19ba073c164806719ee196442b806b086e3fec67a8f172d821c7c2498cf9217a12d467495a10fd91c7e16480671db9032e4168cdd039e0b24033865919ee025c065800f19de0eac250871f19e610dc0ba956d0fd253ec3c184fd2112094238fc09719de024c66d809519c6032c1648659088a3bfc8d084fd0c165a841a68ce88e3b129417096b88d270064ab045a799ba074c0e68cf52ac6336a1abc48f082e41f212ac48f2d3e55b206acced19c20b24123848b21fe33e425284ab19de33d46fd80d52d36562a06ac019010a074c0ee8cdd19b220b406a8c1d2aca1f543eb8f8b0e6209541ab452b83a633720faccf9095633d403482470916087c1128cdf19c60b1c0fa83252221085e67286590952128467c8cef04be087c1128cdf19c609d410b432583ba077c192441382b233d42488247246a337c01f8cf7087609dc96b4159810a129c0ac82dd08ba4aba0acc52b19e610e42538ce50b4e104c27e85272c7233648fc87b30e4e1d3c130825f06360ba40ac81db19d1169e2958cf30872091c01a839b075633bc246923927ca338c86b8cf88a57129c98d80870a2633ac2099591008200bc6778cf70a0e339413c90868a0f021422e902e88e705ccb55445d8f1a045466e8cf106c3339c18d832d064e33646678ce8866b00fc07a8c2f00fe3374139811519c905ae00c808509fa140c66c833302d5095e13682c90cb20064042872b0f0602043cc91f904ab0c6c0b1421b8cb212ca0abc26d059219643059655108e33ba09bccd903b6409a084c5d90c0d035600c80852169033600c80852c8a0592064c2dd02ad031e0e9921c8033031c676964b19e2032400c8cdc8193031c676836119c25a0c015802501aa33e410d8cf51bfe3394064882d183a5a6c91040c981aa33e41b08ce1043633d4012802b003233744168dff183a09b4672401981aa33e409b9163019a0d8467080c719da032466c80650032046400f81cf1ca23eb43e88c1d02ea3f0428340d5a2c603340638ced0192336400f825519ca33c406a8cdd1ca23c5460e40d581aa042410d8cf5004a09546728cf1019a032466c836119c2458c00c80c719da184cb508ce9005620b4907838d2d0630742518d3f244609a467787d519be204415493d50d25035667880c719da0d84670861322c603340648cd9003203540e78cdd105a1e9212ac0c719da0d84670861322c603340648cd9003259cc06a81cf19ba20b460e966f19e10426066836119c2031c67680c919b200648b1810919f2184cb508ce905be0cd2084c0cd06c233840648cd90032046417682e719d2338c0ed831d207d03368b180c719da032466c850319e6086c67a80cd039e0422066c36119c2031c676825719d2033416f82e505da33946718cf9012a0864309967325c503361b08ce104aa339c18d825719d2031c67680852d360334b39852a819b0d8467080cd19b6006474287b484ab031c67684fd06c2338410d825519e9095e0638ced0192336427e836119c2086c67a831d04ab095412b8cf9026e12acb4d801906c2338401596811e09095e12a836119c2031c67680c919b2019400c861308ba1f447828fc10f0659cc12b8ce5002e08541f98cdf19e2108c80a8c1c88bb086c67a80cd19b600940158085012e33bc251857b1e5203ca12ac21b19ea033466d808501e2095404b8cef0af616ea12ac45d19ca03741b08ce1019233640328019003e1f443c1825519f20b9c67187871f0509560638ced0032184cb39825488bb0d8467080c719da032466c806500320b8416d8cf919c6184c04a8f8722250d8610d8cf5018e33b40648cd908ba33741b085030b8233ca1b0c45d19ba20b460e84730c16032466c806506c20b74672865900320b8c671809505d233a40ed87d11f82031cb668cec88bb0d84239821b19ea0b8c67182eb19f2025400c82dd19ca19640648cd900ca0ba467481db0e8e1f8c22e87d11f5e03c408c801f010a40e442787b9183a1c7c0454473843633d41b082e319c60bac67c809500320b7467286590192336403282e919d2076c3a387e308ba03c408c8031010a40e465d445d819a336c0638ced0ace15ec42f8cee86c3086c67a80cd19b604b40648cd900320464012802b006202148b1845d06c233e422d813709560994079831b1f6a076c67496d1033a3ca21b0c45d19e2031c67680c919b204640188361183a108cb3b860b07ee1f4c783825d06361e74632445d99e2086c67a80c719da032466c850319e611cc22e8cf906c230740b9810888bb033466d812d00621172239ccf122c6033466d812d0192336400c8119006211cc60e882d19ba073c1b08cf908b604dc132831b1f510d860638ced019200c412e8cf706c20bec67244738192336467891630032046401884730e82076c674803102ad11ce0638ced0846000c86a421b8062086c670847305d25b8423980c919b207740638ced0a0a033466d80190232458c7da80950f6911ce8b18ce9018e33b408c80c919b211cc0ee850500323ed409b8fd888e7086c670831b019233640ee80c70b46033466d812d0062098412e8c3d0f71086e0648cd908e60c7410d8ce888e7)))) (q (q (ReplayFast.packedGroup 6 0x458c16f80951c5633a43c180eb019a33640ed831d2cce1d52075c067183a10d421e8ceb19e64c6cb33910b19e900e61d8808919f2215c042902f007233b46788067183a10a442b8019048e0fcc66f8f77043e1ba48ec8ceb06ae01043eb87312d1900e62458019080a33c42d3803901d6096480645a780ce3074678843b048e4b5a1d8c85700ce30741d88ce10a0e48d466f916307e633b4209c41319e112d67b3825e87e7019c60e8429007e122c00c8085224e01fc677872709461f3467a83f725365aacb4b43b1811233e442b8067183a021416b83a1206a03cc671916305be38ac6748f9f0e4e0ec4676849d04a50ec60338c1d1d46019c60e808100fe01040668ceb23f20e8c220840c87430b5c0338c1d0916458c1298ced094e12846788cf519de10ecb2a948d03b2077c10c8cdb0f6a33a2129c4290e31022642b8067183a02141708cf101e6091c21d848b095212942558ced19de33d480e80970faa3f043eb8f8b0e62094c13a9127007e337c91a808919c109d60338c1d04e209dc670923519bd094e042885719e2019c60e84a519de12a4676901d0fae1cc43ea8f8b1f82025c2558cf5091610ec12382e101123384311825325ce01f466c8ce704ab45a43ab425380ce307400c8041007e03566758cdf0197087c8ec408980ce307400c808504e2442c129808119d20c6cb6b837b071a3372033c0cb0c16019c3248ce480cf33c413a80cb0c16019c676808919f233dc42b806b010a123c21080d505d603cc252825519de1fa41d0960884eb032c305806719da022467c8cf710ae01ac00c811319ca33c42478421096a338431185a704ea337c027821f006e116c8ec839b076233ac1f98cef1f825a9a2d3c0cb011233e425a8ce10c46187467b811319ca33c40338ced0842123c305882d19ba02142d38cd92ada1fa43f68fc10f520fdc43184fd1f1a33a22d3c4b519c233dc0898ce519e2019c6768421091e03d4065860b00d220b466e806b0032073cab687e90fda1f947e087a907e60d5c1fb886300220e846758ce9102633bc028969318a112d60338ced19ee33c40898ce501be037442b951b0969032e0338ced19ee215c0658ce10b4e037406f81132a36339425a8cf08b4f019c6768cf701963384308808919f2215c04280d50c0a339206acce100ce33dc42b806b010a09bc2d380f301aa33c22d3ccf704de019c6768611011233e44168cdd05ce0bb46718ce90b4e38aa324c06719da022467c8cf710ae0214302c71d19e233bc123848f08420e84770429b80a23bba065c08919f220b466e82eb2b0648e49f292271cf6338c0108cdf1dde02540338ced00d233dc07a811319ca33c4163829b04ea123c7bf4067811233e403380cb0c92337c39e8ce10c0a4f9239eccf7011233e46d88ce500ce192466f8275105a337439e87ed0f52218c67487e90f061964164821505fa5b7412746498c92019a39ec0cb19ee022467c8db119ca019c678865909521a34b60840c8e3f5b2466c40cb99ee022467c8db119ca33c432c885700d60064305862519c20b2413780cb0f4e1eac3c187ef04a2084c10a8cdf009e00dc346c3a3075633ac677842d117d032e3468ce3011233e46d88ce519ee1894670826f0c42182c0338cf110ae20b466e80190e3e3364b65873d19be1f1c0658cf28e7b01ac027822121e600da346c08919f236c46728cf70c4a338413782c90c16019c32c8e2b0f061e9c82c8cdf0c93013cb60808a80cf022467c8db119ca12a467b8857105a3374035808501e60b1417582e705da33846718ce904de0864033860b04a2169e3c187a710c5019e4168cdd011233e41768ce903a20b9c67180951b62339467b82eb19c209bc03382c50cb233c443187a70f461e0c4098f83091a124418e8cef19ea33641d59218811333dc42b806b0032169c305860f0c1a3384676923919c633c412384930c92337c027821f244e00dc06e839b07560224677841521ad192667b85a70c1a33b43078ce10c16192406e860504bd192667b85a70c1618346768cf10926091c3078ce12472338c1698857010a022420a844319d612cc6dd87ed09421ea48178ce504ea1922044c08923a255ea2d3ccf10d1a33b467b82fb19ca58942d38cf30d1a33b467b82fb19ca1084123882d19ba111c675835723a63f0467a87e9220a395a2d3c73d11ce1a346768cf70842091c24e806910ae20b4ac387e90fde3f041f983f7074213fc2818cef19ea33642d384a310521d1a39ec68d19da33dc17d8ce502261084123849d0d12215c042862d205e1cf43a08ceb088e33ccac387e91f820fcc1fb83a109fe5a1467747418d1a33b4344862d0e7a33dc42b808505f63394089902f0842091c4168cdd06ae474c7e08cf50fd2128c72b473d99ee0becb5d468d8d121a3441684a72bee1722346ccf710ae01ac00c868d0e7a3394137827519c2337c673804f043e00dc1d683af0c4e1b0c13086eb28ed1cf63468857010a044c817964919c11a3642b80850d1a33849db8ce5022640ba346c68d19ea1d4c24f8cf710ae20b466e80852cda339416f96b88d1b215c414882d19ba1a3406881d1039a33a4b348cda8d1b33dc42b8829105a33743468ce50cb21cf44318ce92cce599239ec06710ae01ac00c87a70f461e0c89a825125b633bc1098cdf0756013c01b468d90ae) (q (ReplayFast.packedGroup 6 0x30740a8815785f24c020a8c31b01aa336467481db007203d406f8067183a47e40b98cdd1af60454672826d02a2055c675913119da108c1328003001e438c8ed415780820bec217901b0e4e003c7cf824e82a30354122933481ab00e407a8067183a018c00c80850d2613f40a8811519e2337406a87cd03ea055cb6b817f08e6339c6798ce10652146c6748ced03a20b54211912483eb33c4349848f09225b24676415782ae33840338c1d05f2055c670821b063603547cf803902a2045466e8cf101ea019c60e806303ea22047c1872b19c659f467481d12b760b548ee860b102633e4968848d0cbe33ba10dc1510d2600e40338c1d04ae338422e86e70435095e01c81510d26095c67685270a36408212bc0d50f9a33c434984fd00ce3074211848f2d360fda10dc0d50f9a00e40a88cf10d2613f406e8067183a11747bb860b19be4b347f28523042633b470391f481ab00e40a8869300ce307410d8ce108ba1b9c06a8cf30a223d9c7f2821b2d590356349803900ce30740a8821b19c211743738727022a337467880f501b2035c00c843902fe0cd4a9b80d484371c9c0338c1d05f207d601c8151022a3374678869309fa03d40338c1d031e33cc28d851719da33d424781d302b60b546738d5b19d1063e21c817f01010546349815119da146c6798067183a1094349815119da149c67a851b00ce3074672815719c200e407a82570fd22194678415199ca055c67082c900ce3074136869309fa063c39387cd1f3e0544b4d8251002e0fd20a8c18f0e4e33940ab8ce105921a4c27e8067183a109c679969b0a2e054467a418f803202140b18067183a33940ab8ce104da1a4c27e803901ea036406b801906361bac0c78cf50a42145c6798427066a01fc66f80411e024764675418f8592019c60e826d0072126c0ad81d319ba35ecb4180eb0f320024878878882b700e407a815a82af0064042967f02c5054624d87cd007203d40338c1d00c60fdc1fc8423002235ec2958812807309e4676818f0072129cb098cf48073063c0338c1d04ea33640ee81cf19ea337401c85c123f100e613c8ced00ce307401c81f519c209b40c7827519b2076c674808500e2478c671815704361c9c7cf8f8302a2246a13ac1570d25086e0ab8cf104f233b40338c1d007207d4670826d0cb20bec0408ceb082a08661d1840a82af0864674818f02ae09e4676807100ce307401c81f519c209b4042821b19b207540ee8cdb19ea026c85e8572843733c40ab827919da07d4670803900ce307428d8cf30872095c3f4821a8433063c13c8ced03b6077c38f418f99e2055c13c8ced00e200e40fa8ce10592019c60e826d0cb20064042821919c6063c6758041085e0bec80d8727012e003c7cf8cef049e128418d91e304e9063e10c8ce3013a33c40ab827919da01c401c81f519c20b240338c1d04da196403180850746063c3e8809719de12848f180f319d20b9c67c82870c16591c87684151dfd0a1e0fa8ce12d7a239a0c7c21919c60274678827919da01c401c8085064a063c20691e301e6102c67482e72c8d063e3c18067183a018c01c865902ae07d467082c904f233b42508cef012e1cfc3b1826d094e33d490e87a305fa0df4078821919c602141438ce906f60c6c1a6824f19b6004c3a5818e850f09e41438cec843333c40ab827919da00e40fa8ce10592019c60e826d0cb2018c04a82191d0a48a43e8860b0f361cac17d8ceb07460c948d092d319de33e43278288864b019c60e803903ea33841368cf10e560bec675827919da1054220825685f70104217968c82af33c417d8cf5007207d467082c90cb2019c60e826d064a055c09b8ce904f233b40388493091a33e4677809f2179055e22a827919da4c6c2898ceb19e2019c60e80d104f233b401c81f519c212342178cef02ae5642192c27919da006404281650a4e115217dc49119e1052e18d8019010a052cb6a414d8032021427e814d1f4109e613c8cf085c74ca46af4279807207d467082c900ce307413686590846123cb4d871884cb018c40987d12036425c3938783000e02040a7824e842f15d40cf41f583ea0ba4171834e83eb33c4037803905de019c60e808519ee215c13c843b01e60e8410b8ced05f633e40fa84ab094a099467a8cef06360c94b55850510b2559400287d70e6203aa1d0ccf700720bbc1d0878519d90e86305848b00ce307421d803905f633e42528cef203a3f043f4956c8073339401c8cf684eb33a418e96d484ab0104217908684a70b6c978424786c23372075c4232d190336b6b8cdc811310e496b403980ce307400c808510ae00e4305827501123384283923522c6337c01f80cd19da18342148cf900fe1294255872719de33d43e6956519ce1414b549696819b019c2098c1c811300e442b80850c1e184467c8ced05c241d201cc067183a00e40378ce104e222e40338c1d007201bc670827100da0224374833f00da33640748067183a021412a887e8113339c01c808901d230e2044c067183a01bc670827100e233b48b18ce905aa592c129403990ae019c60e8019010a022401c827104ee338466f8ce7205e0b747bb821f065e3e8c245916323b233ac0668ced1c2611cc8b48cdc819b33a467c84a72c8500e60448cf910ae019c60e8085076200e4670862d05ae0e8481a80f319c6) (ReplayFast.packedGroup 6 0x3ddc66f968b2d11003e03380190199003606a8cd900ce307400c8cdd02e6001c01c80f5001a339416382cb001e338c6748ced19ee10a4adb834d0e4e41b466d400d8026338400380d519b200e403a8ce9001a338cb458cdf043e0322006c07519d2004c670800d01aa33640338c1d003233740b9803901ea0d3466d9017007e5b0a03ac03919e2004c670800d01aa33640338c1d003233740b9800701a6033c07a82d9246233e403d872727a64c82009cce7000e0b5467482c919ca0e241678ce3007233c400680d519b2019c60e801919ba05cc07a80dd010a0d3466d8cf706f610ec18d80811f1e3eca006c03901be037406b9695003233740038067183a003467482cb19ca33c41b080128033001c01c811519ca0b2c67482c719c60b3467c82c919c2034c06a8cd900ce30740078ced00321c9cb67816b0a0a091c679401980720454672800f19da001c1658ce905923384b4c96c2801f001c1658ce9058e338c1668cf905923384b3c8ec2800f035401c80f501b2019c60e80072c9633b403a800f029635ecb5984910926006467a8cf919c2144c09b8ce72bde33a2007c08719ca019c60e826d001e33820a5c067010e033608b8038801f021c672800700ce307400787da810f01d400380d101aa336401c80f501be037406b8067183a0454b338cf119ba33e4248801902e633d46708ce72db233a4b40930080eb001c06880d519b200e407a80df01ba035c0338c1d063601d46708285000e0c6c03a8ce119e2124467a964b19da034406a8cd9007203d406c8067183a339408b826d2d663e4428991f880eb33c400cd64b19da019c60e8491092633d467c862502b1003e10f803901ba097cb338cf119f2123c3128cec801b59e40338c1d1ef25bb2003c00719c200346738fa3062d001e0338c1d000e337c10a803901ea003400780190e4e3e7c12780870f2a01d467296d319c6094406a8cd92cc60d3488c81d519b5021e0038cdf042a003c00c87271f3e093c006803901ea019c60e80630296598c4094019800e337c0338c1d007e003c06a8cd9007203d403d807f02e633740438d7a800f003c06a8cd9007203640338c1d003203340b98cdd1af6054439382fb19d6001c3c487831f161f5c0a68095012e338caf18cee829b019c60e803901aa33640b98cdd1af60bec67591f901ea018c3e892c7029a33d498d8ced084642540754007801e00e406a8cd900ce3074066817319ba35ec0a8872705f633ac02e80070fca0454672800d23f203d4128824f0c16052c0a7815b19ee33b4b32868d08824b4c67c400780ce307417d8ceb0072036406b80190426001c01b80eb074633b20a8c00d00ce307406a8cd9019a003c01c80f500c63e7cb318813029607547c19660819b003c01c80f500ea33940a8837d200e003c01c80f500ce307403d8153000603320a8c07519ca003c00680d519b200e40338c1d2cc603340ea81dd039e336c67a8cdd1af6054c39387311f3e1fbc0a88ced2cde33e4807831b1f061ed20a8c03901aa33640e78cdd1af63eac01c80d519b2073c66e8d7b03ba33d40338c1d085e10e40a88cea82a700e406a8cd9039e33746bd81dd19ea03d40338c1d2a6e02046759683087233b40a8d31b19e5033603a8ce5001e035466c803901ea037c0338c1d00c6204c3e88f7d1c0a1c9c3c1800709fa0204128841507da182c2088cec80eb003c006966301aa336401c811519ba073c67880f501be019c60e806310263df43938005008202040c78fad19d6108c67984fd226233b2007c03901be037406b9680801b035466c803901ea019c60e8ce903b6003c672811519ba05cc006815719c1003606a8cd900ce307401c800f19ca045466e800d1eee337c435801380ce30747bb96ec801f00340338c1d001e09cc136815319be087c670400f807203d40338c1d00c6035466c8ce903b6003c3e887831f5e204c393800d01be0334675815119c20c749808f050f320744678860b00ea004c075879d19da13f48464151801a019c60e8151007e337c10f803901ba09720a8c00d01aa336467481db00ce3074031803901ea003c409872701ba00640428f7d2dae33746bd9305048a337a066c067183a0104066400f801a33a406a8cd90072037406c8019012a025c001800f19c633bc0a88cdf044255cc6758153019a1c9c7cf81d1260a33820e8c31d049d054e01c80dd00ce3074136825d19c1033601c80f500ce307400c808505f601ec6bd80cc82a3003406a8cd919d2019c60e827302a2338418e88aa82a35b8c006cce902a233840fa821b19d633c400c809519c6089404b8cef00720364ab98cdf001a000c18d80d519b2076c07a80df00ce30740e88ce5022e054c8fc82450e4e1d3c3ce84fd226233b484882478b8233d2122c067183a09cc01c80f5010e01fa0a9c1531f1e56aa10dc1f5001a000c18d80d519b2076c01c80f500ce307410d8ce5022a33c466e842f02e6139c03e421b83ea003418d80d519b2076c01c8067183a086c6bd8cdd02e60a0c0a9421b80ce3074217962d00ce31e20fac0d519b2076c01c80f500ce307403188130e4e33c40e881f50ed233920fac0d519b2076c0338c1d007203d406c80d7003207446728ce7065e032c66f803f04e6021c80d41d18072019c60e8115048d054606a8cd919d2076c01c80f500ce))) (q (ReplayFast.packedGroup 6 0x12140878cc8847f1a1411f8237251933262428cc908fd30665ee867315ad2beea4f8afb0ce230626bdc4a5259d357e80186c11ba9356e3638f029a730074ad94d378d9e18f437a4d2b8b6e58d267ccfe91fb908fe11f860099ef33dc3218647169933dea068a5099eb52cc994423fa2ae08fc3044cf386c63d4a678c4bf2369171e0fb85c699df04cc8d94ced825e38c2675cebb242933a66a095511ae5339e2d793d699cb44bc15d4509897a169428448b3839a22ca671c5892c391e6e36a879a99c3126c94d4cdf8842589a66ec1012b6d336e2c7930699b3124cab642098bd608225f6c55d17d93156136921a986f026c61b4495892a315243fc43b10fd2176247885c99af1a1c7a142798dce09e2667c2ad1ea11c7604f871c99871674a704cc18cfe43ba65dc0f72b4d32a601d95b8993f1b9cabf4c678d02319a63dc59122a5118e0de846288e706d42394c798cea56f263bc4bf2b8931be017920a98cb19bc8cb4c518d92499261ec66f26c1092e0b6824a868f1b5c1a34c398b1e4e5261bc1ed225525a63c58968983b16643594c1b8c824e1a5cac3a3075a13e24bcceff0909239e331866909524c7a45cc0591ea922ce07c960c85bb0b7490748ab83aa56c203ac2b300e9220624b8e0929ee219a122c06d013a08840918059006e0b940f7913d1f2609140b2487f807e09dcb46421783da04940dd821690d70b9c32f913c90cb1afc19f485f8cfa1a6c2008f0e848f091cb208427083e106465b4247848e217c219842b1981217e74084391969091e1238e8290b34c4c73441418d7a117209dc141027638c2427c5990d060f2c23f46df8d0243d230cc6450dbe0fb42e882490c31211e0a78282905b097c91a85dd0c0520a6185919c902304cc9e247ed8dc24db4974932b05d64c123f1c451211a113a3edc68924b11f5e33f8c228fab4ab49f18ff08457096411547518b2e1d423e9c6c922c91f2e93d86f28f8f166c79942658d9209923dcc6c526a91c8e2c681330e46587a38dc35d0e351ede2cc85c8848f091c74b47b589824ffc84c47b387ba0f8c02b8ef48f5734dc64f42319ba636440b98cae808b099c10a82a1008a08c23d3c6e70a651e96a4e81628f4719bc3398ab88f37175494147998b2a065ca2547958d8e1b245cc478d87964c3a3c5c78b0a8225e23c5c78b0a8a152c5ca478b92be14f44b04789abb61ab23c3c05b2c1514be260924924c615442d78df7220657140928d9d074a14bc2e5906125e650048d047858bae501a3c1c5330246433a174c26305d20d3a3c0c29504551dae19e833f05d212d23b4c40715791d9e6de8d7902e632023b2d599069e0d54174875783d60dea3aac34906211d4e2af87028aab155482d4751897e45fc279805b07c200cc1d483a30a5a14cc0f892ab02c5042633b81088773011c1dc87cb01491d2e2e786b124da19923a3cf2d072d1d1674990a28e7f145ca8142e385c659ac0f9859b038a0724092809b0956065c2dd87410e1e1b9c39f86c30a1a1732171c59b038a07240f984ab05c640f43a242e380e201ac014859b05da0d7c25585a30e1e468c33e867f0d42498422682e28e8b065c2dd42e3826a01c403688e1110e535c29c854505c6236239ec1f30b360714255900f032e07242dd86eb0e7a01ac036806f067e0c3c359905f18da4fc23a0c4ab0e811cf62cd84ab0e7a1d068d194c28e7b59ac80784ab03e6166c0e281970b761bac0e48195013646b439f873d0d851cfe718804d0d46045a39ec59b03e6071404d900f032e06541a681c9095616eca6586eb0a421cf409f80368e7b0964970830f067d1c7e2478e508e33073c0fe46938cde3daa346c3cb2b8518163028a6e8cc343cc2054659804200c40a3464f81ba4312324c13f027238c2311c05b215918167918a688a9f126c27f83f12bda153a16ac2d504d25aba2d3c49723e5071e02c8055038d15d6093937c8ae716d42e5452ba08a530c1a74507a3ae539a273d1572b35122e092819e88e704940f0819e88c7043405dc05301751176879840e88af011c07c81a523de063222ac031003e090a212c04f0115104e33d82910581101e33f8ec687f319bc5ea43f58cde490a1f9d37f18290f5e1eb8e3b1c1a09a466b43d798f6323c13b8df4876337c41388c76874319d4ade877b1db619821b0c68122810cd634c90b6865f1b7c321853d24790c961eb8c9285f35634aa2428984760a1e09f8316850b07e495f42838df206043ae885284f31784203862884eb100c97441bfaa8a0d0cabb8393072a0cec02c81be84cb1634099916484af32a412b8d2b02fa312a12bc17702e230da128c0ed04bd093e1838392848f59042178cc2848b1794a3742258cea45d4ad68662819701bc065421ba5fe3732109c4bf200507d6360930e83bf12f4a7241d1831252920c7c5392af905ae0828f7e82b70d8ca2141598d7e050cadf8157862e0ed4a97415386be3afa0a8c2910ef505361ac93ea829740543564137803e04e4a2540d58cf60a4433440d3828a4ffc18b40cd88ce4332064c23b028a0c5a043c49103be204a042c2ed242101d60878055017a3b447e34067824a55aa01cc04d21c1006624880fd0ad606343b587670fc61ce422b80090149004e08390dc801f03fcaa4400d88c619e488d4007801a0c6c0098ce101aa33640038039001e) (q (ReplayFast.packedGroup 6 0x35e2309c07100da01ac625850519450e1646780e901ce01bc036806b070a18c410d87671b1214e442688ad0c261eac464461380de01b419c953b06be184c47748ad8c6201ac03688ad109a00941c2801b25f6051c098821b0a72233ca6b806f00da0d7c19c91b306c645c446548ad8c6200941c2801b25f6051c2cd8e2c909b395442646319caa18c4426c40711d118c6318831b01ce03641088313036a03a41bd83508c630c74038806b0c62155c227463181ce03641088313036a06f4098859b03ee0e14467806f00da18c419c886525d654ec188835f0d9621342a5854511d521360148f47109621543f987c10706481c3838709109a1bdc270961f11e20ed446185830afe3a148bc945e909b08b447788c11fa608f44764631880e231a1c2c31d01ce0364036806b070a08442ae814304ad0e1618e806d00d6157410d431d9caa233c037806d00d604d44708385109a525c9a7888706b607e43b38d6d2c6e18c4462831d26bd213646a8d3b0262238409a806d00d6009400d8887028e086c2a5856522c2212c3f98da909b2236a309c6131d7d0e161c28e5511c2233c07380d9110e0844a4b81f7026a23542a58631118a21349f38f62909b0ed4976931911c518c609a806f00da0ce4aa7835f0c621c1c1ac88bb2a760c4411e88df045a3f4c46e4631826a01c403783830f7e2134a8b8f470d9e237a1c2c8ad1caa0e14318806d00de219447080e701b201c4014801b110e0844a4b88d507c6152c46c8e64915b39541c2863101ce03641089497115923662e09184915b039c4678e55070a18c4aa7806d00de219409a80e900e222b495488d90aca366472346319a76553c036806f10ca01ac443821b0c6213bc95485648c6301b40358dc8870b04d4036806b0c6223746c383850436221a1c2ce5511c204d446288cf01ce0364036806b03ee221c1088257028601b444386d300de23542a588ad1e8e362c7118855063a0e12456c2ef026a22b478482f3047a22ea6c3ce5b1caa238409a88c50da614e47a3884b0fe6039c06c82110b82361c46a856518b2480c46d4d87910e04d4462806d0aa223640a78d871cbb13bc1894e5b826a231446780e901ce01b403588870f570dec1b187aa9a7701b40358d3a8c6300a42f58e5b0c621e1c1894d3b9a76221a318c1350bd63b8446a863111b2231472e814f110d397672a88e100da362c2a288868c6304d44628e5511c2233c07480e700e201bc1bd83630aa218c46ce88df0b4639746eb4e5b826a231407480e700de01b472d4ee1826a231407480e700de01b4014801b09a60f8c72dce1b1b0e0c741bd8e5a9cab39547704f0980de01aca364ee19dce03a4073837b119e01c40378135118a0d8c77086ff0dc2397446f4f05abaa0d3a781c07100d614e42274ee38b2e1712770c06f00da574a76dc06f00da3b46a9e834a9d8709cc64448cf880e233a74dc5972c31337e2678cc7852a0d5260bc4c11d6d2a5e09491cf03d24aca54aca95152e305c3228bb6952f18fc31c8bb2952b299c54a8637152d21f66638cd110fa3a6a663cfc919be331a756c6391d593af62cf84fa9d2b037c05e4de18b1a04ccb0f4d9fa53213a445c4d318bba087c3014ccb9cee39b424d8d30801f3a446658ea51d2a37840078d9e9a6339b46e88e731b1e003c6564d019a0234c2683c09b26b1340668381a90346340274bc58f0b2e1342449cd1d035237422bbd0c92ba912c674b84b086af011c20b839d11260d5a24ec577094653e21fbc49d07ed3a8e36386c917f53a8624684ad1d2f3fac0534d17812a024404b8d169d071a043564e7b8aba395e2cb84fa9c933ac427c4e17a8de385a723ce471c91381604a8069093a3f0a676c6c3099f133c26680368aeb15d4acb8e57009e3bbc06e922701ae087c0358313024639eca6580368aeb3f340278eef00d6405406b80dd244e15d4676821f061e036c8218e83025a00dc2669117033d33b6acb804f1dde037491380d7202a410c10f806b1d2e116c6768037299613347504ced809e3bbc06e922701ae01ac80a95970aea0c3c67690431c0a4ccc750cf291b671ab438685c899db1b0467645759d42013c77780dd244e035c03585751c6204941894575809e3bbcacb80dd244e1ba406b9043043e01ac3618313025a3ac46d98575028e13340dd8f290b913a86acb804f1dde037491386e901ae3f34821821f00d63a5c30e845b1d620c4c94c8f31028d3a5e80a86aa9d0b1a1c7744e8388b61aaa628c9f313fe27d48498c509c8f391c2818d808f9f0d8c1ad902c8e9b1d343e74e81895616ea73dc1231fbe059272bc32d2b2d39462c795f09c7717340f385c49c733ce42e64d6b81aa12948a24cd5a83a33526b4cd69039a07546b54d69a64635a2715c177244a055261ccc390b9138363628fe29c0f1294aab4e05899e04ba6fdc85d22521e5a6fac09d264d37c6049901e9ba7140445540c7891a041c06390009b9b2e3c5e083b717b136ee7598ebd26f5288e51189ab0c6a269a511c6390c86288a67accf51de536ce035804d2b95014602883e49677131c2984b31978a16344ff4b279d4238e24a4cb271662252429e8940966314fc2a58b3a964f24fc5938545166136c60f781e3072a3e526d7cf091155364601e80ff02f201ea3e8c095058e1f42664c495206e5592242c5990d5a) (ReplayFast.packedGroup 6 0x149c1a083770d4a1aac38691690b993f7e63b8fdea01b14e4afc4d199a3213d2695c66d0e1a216c2e6820b1da5219634e869b10ae401c07981611a5614d43128864a00f4084757ceaf0b893fee32386410a8e29ea7abc8571ead3fae29c862d1eda57e27abc67f1eae4f5a7f4c9550c82252a7f1cc770aa23f7e1f08cf09b9f168c2938dce9fb31b0429195169f93258432089869f8b166c5cf85cc9f871a6c200862c9f731a240a94b4b96e219045a54e559caa03ca2f6c6d1287217b4aa04fb586da4dcc9d94fb38686525a7d6c13d006d099625c82649f57163c2e64fa98a8a14f44be4fa58b1a162450a4fa386a2540c1a04fa184b2545a7cfc6891d7d3e76091833e9f374c2ca794f91a6f63e3e9f794a69d0f161c2038abd161e2d1c99e8e8725113e361ad8d3c9f1713246fd4f8786263e0e09281468e970d7c3a54f7f99a65444b1e8fe51cb13b4e76989e4919f233c5c34f7d8aca58ec9ce4f6b9a760d3a7b4c6892a0923761449179032a23727b3c19722e2133c7b1c1f3234d171e81685c71d9d3d5e3c48f309ea7165c7a94f558aa233c27a9c5510b893d461ae93ea9e8716748d14f398dce2cee2d78b3a9e671c343534f318b32173241ac66f10693cb6acc898c92cb2e642a5896496232c442a5893a9e474dc41a04f178d8e4912787cb8f04922962786c22f1fa53ac675888e09e13161c8d14f039cb63c6277dc63d175d3b8640a882f253d3b6e25f8dfa9daf23a427a4ed38b162e2a192d491296904be0978325006d3b1e27c8317098a130c11d8235006d3af6acf8dca9d6b037c07782109d6314e4756c14322923af4837805d25493aa65d989650a8a2e8a749c54517112e865d689630a8a2e82742c1eb286d399632c83169cb7067c2458455062d395610785cc9c93083c0794e47821e02fa66fc22f255a0bcc40f87931d59006e00d8cde9b3f006c6cf4e35803639226fac01b1be9341e00d8d0699db006c6764e178036385a45cc01b11710b7600d82dc847f006c11f48e78036239a09dc01b02751e2600d87888e8b006c3a24e3180365602273c01b09cd38b600d92b49bff006c7184dfb803653a2324c01b0c91141e00d85068e8f006c3a3433580360cd26e5c01b23b1021600d80848557006c1554dc9803658026dcc01b22ad367600d93689b17006ca8e42ff80360bfa6c4c01b1bfd361e00d95129b07006ca394d7580364bba6a7c01b29dd34ee00d90be9a4f006ca7543d980360f6264bc01b1c6931be00d928c98bf006c6374c458036483a61ac01b242530c600d9032973f006c8a748f3803642f2478c01b1e5923be00d8efa91db006c76948eb80363b5a079c01b01e500de00d803691d3006c75848e380363ad2470c59b1b26468c104438786b607e41c348dfaa060cf246ec8912289236e368853d227523664d789d306ba2aaa46ac6731579234e3378b90919f16344f248cb86524c5a464c1f92059231e339866f158d231629c85cc91871a1c05b82c091831b4c70648bb8c8618d453140af803644cc0ce916d08ce19d41a687450cce42f405788f291630a541a748ad818222860298055062d22662ca801b032e22648ae813f19bd227e5cf94f11765226618b81971be6071c8bc944a912b1b0c448c01b1d25133e144801b2326457414684ce911f19fc774488783c206d410843c387863da2423c38d2d21142e2828dfa863b006c09f8c96826b096428540e78246059206ccea902c901c62a2884680d712e43e940298d063b1a00dc01b026a101c46940278b1e463a012c8172a5d006e0738025003600a4a9185970b36051c06c8313004e0e241a84029880e463c038806b0052006cb03831c910b051cabb44bb89760992441c147062d21de0998d2681d30d2438140d980d601c4226831d0052006c9a3919d2b9101be2c791a280db16448c640619b06353a013c87701d2039c06c806f00d6006c0138887061a31b4121806128d20842030c06b01b203a443b8887061a01bc0308c6d061e30cc441806d18be30d40b6888504de35d2446cf210abe1afc837488998b636e463582691b85221e34091ad1d06101c34091b7111203a443b80e71b3201c40358029004a006c0a38dcb110e220c09a88a102662352444c8cf110607e4340807100d600a4012801b236e46b42038147269e221e226918b07c92216036806b02da05e46294883910e220c2b1831c91072214448888710ee233c44f86431fba212442a8ebb0f82223c7af94430b46220c3408889111a155c6ce488f80c2227c442889110ee190c7ee88491d76212c418881706be3b6c44a834f255a220c1488899111719bc8e54889913e221444888770c863f744248ebb1ebe16948bb888e910b221c038806b26ba222243bc4071161213624783f08f57040c24792d68c6319cc83c46138b46313a2d5cc4502e230c2270c1431d790e162a584e0863b01c4035844e80c30c74038838500c2222c2ae85970b5638e473d45ab870a0c74030888b07922222030c3851caa227c1c2831d119e01bc036806106be0ce41b1888480c3134c012801b24de2134446853d187621543e088491d761eac43b806f00da01840d088ad1ebe3afc30985ab0b52552c7cc82d70c6122b62d194d6909b155c6ce85a31e06535a3d5c7ab0a7a30ec42588550fe61f047ab961e8f5704c41894631aaa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e242cd8b81040a082c6c988e1234614e42a2854b0b8a459c1018a7d0b5e3be4375926308e648aa5c0c59b1447173429c88e08f1318d43218a53123e1bbc42b8a2303f22e0429c85450a96080c53e85970ff23a6c71d85b50c9e1e246d28fd897030d6c32186350d9a3fdc177934714e129465c0863d14a140ee01a80230485093e1b6824ea073152c5fb863d14f540de34b88f0a067247431e8992849f0d0c1274c1b950618f4603424f849e306a77dcbd90c7a29ba60dc3432a8a55dc81783952b1e1bac530d3090671080e3778635181d064e101859503264a5a45dcc1b1176306c77d8a6095832b045d28a5d29762e8a028d03300a140d660294d684b7215c74d825b0ff140ce1b686e906c240be1a195452b1e0cea814c343049d18a634d84090c51409e74b833ea03f215c47895d701e540762c48a6ca037215c2c785c51c7617342d8820f01e623c4a934db390ae23c4079820f1b65401634d86288a5b19d434a86a484b7083c1c6815d91e61aaa065c6e906760cf412d815d2561014602880cb200a406c42b8145027a37fc374852ca037401402880cb0dd2406c296cfb90a5a12fc361452d9d364144078869b0a59406e02880cb0d82497a80bcdff09d21b0a802c0cb0ff201427efc04f062d3ee626086c29c5b23a48ea4d9b87a2114402684fa810b372c0424c5f9e2a1aaa4d7c3771fbd04de0cd837906a1021602d831680a302142d181370d12032c02886138a72313a028c69b0c2632742dd858f20be467c34e885701e61a543748fc500a23eac30d90fd2246366c78c8e64810b04dc0658613010a3ee430ec61d04b2215c34d869d1c5a1a54374845b200a1c342e186ad135e0c9c18992992c7d26be1a783511bda0aa44d783170046317a802c489233e0c9ca07812d2c7d3ee60658613026e021429c86890dd2054c7d14ec5aa060d42042c69d0d36215c80385cb05ba4134042962f2a79366e74182970d8615e41aa40519eae113c22480511a570e9c8eb42dda00e459a09bc8570196184c35586a50e1a19d434086e921ee3e5469f81370b920b7412c8d3f1f2a1ba4244940f064e34ac2dd83130622475c0ce88b885bb032c352870d10ae1ba430990f70d561a047ca8d3f026e172433a82dd0a7218ac2f18d9a9d2f0ca480281649b37168ca079503024254f209bcc35022a40bc10883412a0604dc0b242dd8d561ba442b95f90b9a0b7461a862d0c560d042dd939b0d82540c2c14d2b9a7e3e542dd8579281d184e42b84030aae113c22493991eae01448278f8a82c31b042f08fad09e9032e0b08fb91d8a032c2d186890d36215c62785391eae34ac74b8d9a81973b142cb81610dd2215c87b861304b6096429680ca9d8b3ee42d181610e7a5554762500f8cfe1212762cfb902c21ba4309825b04b257dc39e85a323463b127ecc85701e640a43554ec5a33e0a5c7624fb982c23ee47ec86951dc614e43448ebf06be165c1a895032a7a12268cf84889fb31ba40b0861304b614b412c90f71f72165c42b80cb8cc218a436085e11f5a13e418b959f01953eb60a28fac9f730584377856502c21cf4afc90070d3a1a6c3448ebf06be0d4468385ca9efb167c360813b09e93b16090834e9d2f116c2608f290b7623ccb154d9b8dd2508ca8b84c3074646d2695c5970d82178468c83e12369237e46f835099e3548c2e449af825a3a5c2e4486585520d3a39ecffb0e7a190c3d9cba30a7a2e6239eca5d0a7a296a312c6a501be366a309c62d0cc203c4296c0df27e50586309868902c212fc4d786e9189e3afc2d1835f0a5a1cf431288650a6d1cf625f86e910ae0d040af92a90a0e0324793834e8c27058413c8c770aa233c487b83e087430c7418941618742058430985b70b5e144c28b85c10b7a143422d869b0d3a215c07986950dd2327ca8b83410bc6467c9158e5b032a1cf405580368c2705841d086950dd2184c312861d2a16219429b84c9290234ac33f87b3198134ae42b861304b20e8430e86251c2e4d9c69583271d8a58fa695c8570c2609641d0861d0dd218940b088650a6e385c25b86950d3a26bc19e8d2b0d5a45f47be830928813df6186870f0476161c18b81310dde1fcc26d8f109a571a04a2048658a22116a309c3a1135e1ba43098fb90681184e64f816107421a7434d86e910ae057c7ec851b2a2e38b4203861306520c4445c83128c274adc881937106a105861d08689135e184c4328161065a189429a41618d361a7434486e910ae401c079816102a60d021d0c6e910ae09e469590f72bee3df42da85b70b5e144c2e083a1273a18b435286ab0bc61a04817810f1fd65104806d63f08aa0c427f5c31d03913df669586e90dde3fac12d8f7d2bee05843558d990b913df66e78f7c9fd734acafb86e90c5a146c1a0919f0d56439c2e44fdf86f203ca6e7c6c10c3e14da695c9af2bf216dc80786e904b6373c316452d897e1ba487e852c935f14e47ab89af097e475c7ef49af9ff63fac34a869d0d361a2429c8f5719ee1b1442b88d3201a168c2db85af263a03cc4368ebb1a561c342c3859b0d5a20e461889ae9a573d5c42b85cd04161e248cf88d91a55403629c8feb0d3a1a6c3748857200e03cc0b085350c4a0de41a048d391a62e327f5c539201a16dc7f5825b201f1a94355870d1b3217327f5c539201a16dc374862d1fd6) (ReplayFast.packedGroup 6 0x8345418c9f123a070c2a08c3b10921ff40cb8347151107ae0b586410c8e28c464f8a93134a247433886d306ba1534a1c858b15121f5c537416b82d65194028816b0bda0894a288239185a19f412e86a50c261a74310913d069e3c640f594ce8bdb05aca32816b28a230b4a348239281e17b42038f1d033e1a3e076837115c517b6013816a84bb3ddcaeb825c844b514461686e700ba175c42b8239204a36720b5c16b0e7a089213cc5410a8e2f9a112c05102d61b34112868104f217b45d18b1506c22d347a3836310aa535c3e085a51a562ea41ad924f13d517b60b5822504f2191c1b08681193e33dc541836329ae16948bb8a8884f3190c3208a5b02d6089413c86ef0d9a15946c986411e8e212c3f9868f0d4e17b47ab89e48bdb0d6c2c685ec8d4f19047e48ba513d219bc1ad91ea8d1f2d2c4e98de11fd109e61b0822580a205ac366822504f22e6458a8ac3176219c434789eb0d4e2d346dd868921ee2e32353c6ef0aca1f1a347c35d1ee909e63238225080e29ba112c16b0c82190c46382090d9a1b145148a5b158226742c688db0e3505ae0b582251ff62592112c6410c8608920b5c6a700a237740b58b1506c21a047598b4d10aa1f04695835b1b2627aa0b5cddd193e191c353829900a21bbc42b88b5116e2a4c8b088491d760d8467b834b1b764cf418983110d121a3c11a827902d60c741ad89a49bbb014437786410d4e0d848b0884b10ae190c51d8a5b14ca33dc1a5866f1b763e3418883130d12267411a8279063934ae7c78dba82d73acc42a87c11b76127c9c094a703a605aa64fc0511486191c58a4b3b8a9a151c4be46a78d4e1bbc373805110ae327c29c8d2b06220c4c22a8f791e32016488381eb1bfe37ec0a38b3b0c5e377477c929c9a570d2c1c4838b2d7d327e1af805110ae3afc3448c9f06220c4c22a8f7900b233b66ff862a993f0d7c75f86890dde014479b834a8d4f1a9c62cc34f17eb088484346a78dde014435394ac844b089448a46a78dce01441a78351062e566464f8a8117ea0e5c23984c7285e1a9c98a910297eb0c2c1818d8b052e064432c4a818d361024316485f82465a8a427c5fd20b920b675a85ca878b0f14b01461da532051a0e4c05500b20722309c5d725d20e8ca1144498ca2168cad243db8796213c8648f13089108962a5854d14b5080e2ed8f2a82a7175c1ed8e2c80a3014442b867d044a1ab43528689040608fc18480330c3a184c8c59077024a14e40a983508c3b0144a3282028c2719f42ab84cb2112057cb1985b51aa5080e028867d044a187435286ad1ff2184c18692d10bb2044c7ca925310ae353c101853921920ed4b0a918f0b0e163c8b0882d0c7a217c83781df17e1217e8b0884b0fe6550462c8c02905b458442587f3105a550462c8a80905b41bc0ef8a788c3b014433e82250d5a3fe4309830d02261a9442b961525261ba4a2885d707a608e467688291e52401c220861d25d120a62ab94588c27014433e82250d4a1a243568ff910520be4abb9545068608e483f81230c2620b4836907d067214e40a94613aaee19f417c9545047241fc09188290dd2217c80f83751fd908de33e86ad003e0f4ca3c9074844b014433e8857044a548430982371f5a462a442c59701de12ac314c2110b91184e028867d0d4a1a247fc86ad10ae0894a90859720b23cd42e485cd0b46184a2d9c5b30b9112162c58bd288df296431e8b8e863f20e4338831e844b0894028823d044a0144203867d04bf18249bb805b2315089602894690cfa18a423784851df6097c01980230bb64c3c8cd83b51a56089471f8697204a468c4429445233a163c7ca830d2a4616ec1a8900706be0cac189853917ea04c49984d2b80a24674028825f004619f4a34862908de00cc4428d2a84bf01448ce805128d218a4237848520d2097c7d48f1d07be0be47ca81649f530144a34862908de1214834825f0bb2177442b944f11da04a4a074efb919e191c31d9623134d097e33e85dd04be176435e8efb068246741c48d2b9a7e354a242c05128d218a423785992346200a237cc2d1a5630b4a28805d0bae1ba433e8857284641a412c90f7268e121467686950d363f1c237462980a219f442b84072116014433e94690c52101c35286ad20d217647d494fea117008c2ed8d4f26ed18a6a6594510cfa1ab47e3852d0dd6175c31490692a1644b424250898bb24cca101c8570fc6113c06f8202a10f0a5c16d9350a0ff215c6378db90c0141f60199076a0db551411c82f91052215c33e86eb20da3bbc4768c6f07f6113283bd07722cd41e634b92cea0ef5a3c352425f84be4f94a0a50758cfa215c304951518dd41be5f4863d14ed41b61a1957702463bea834c67d261e42c4301505d89c61b0a82dc30f289d4166aa29577027a23b2826c35f07124116a0c8ebea07f048c18b4ff787aa46ac8014fd991da176c6a74fa98dd60d0cb1f815f1df53cae2ee8fac9df70cfc77d833c99eb176c67a4efb9a6253526d2cf1d0a0d306e74d86ad0d56193c6d24b819f5257645f3497f86b20d6c4dc48e791ce2fa42a2897e91cf152c29e8988900743dc33f939709091e267959332849f04c48d94203ab22239a028c0510406101c77d4205952222ec74d85cd0b921acc53d85390b46306c62784b90c1a200a101c0511176093c31a8643123e)) (q (ReplayFast.packedGroup 6 0x369e9d786c29b37241c1ae893084b7167c12d4c4f8aae313a699c97d0b1a241a0c9c0db0325342613a945b28b9340e4b585451775327e88386f098df0acc8e048e3806a0eb44714c518b5e440c416846c8303452c0c0425d84ba27e2627c4c70b5e4efa618c6831fed2ad68498ab51837162c5de4ba9933e162c5364b35ac4627ea55ec9fd0b1a2f0a55ac70918a129f659a854512892216502961f141905ae36886d3166902b602886ef024202b40b58ab5292d05ae0b580ad02421a041b08e830d4a354c184888489ef154c27b473d879e513a0b5c16b024202b453e83610e7a1a6c42b8a531d06048255bcfad062d29f61b080510dde215ca5682351b660ff455b4a5187a2016427d47cf83f21f3a29bc34f1a6a0dea056c1211b2614dc090830901b603741b0805106f61a0437780ad06a20d2c7c340ad847602b416148f5ab320d3a43ac6ef10c914de090853700a20d8407780f106f61bbc741834f04a652b22c0c19b193a160229bc12100a21bbc55e853690cb0d2c97645378a6e048434080510dde29441a58e830d4a0bbc344886512b62e044a4864326f621d43e094a706b623d42a589a090cb3afc1af88650621294e61882a91a6929461b08120923f0d3c1a8828b033203ca29bc1210d02354c090816b00a21bbc3738403123e0d2c18983110cb208ec4718147024a048c29b89eb993a469a48fc4030d02407c3738c9d1a6a0a34471853703de441c1a848db9a0a1844441cd331a0634246d3481da7d22efa3a0c8f10d5508de6278bbe82430484a3482368b8f31bc9874121846e04840b580510dde0c7e2ae87c71001096e0a194d2840b1d043554121846e171c02886ef0b360484528834b04b60c7c1048fb7040a18f45ec431f8a72220c2e290330b46152c46d8add25ee29ea12dd0f729fe4d1a090c2370b3605ac2e380510dde083498887c70d66168c29c86ed02420d3c1a89171210e48b40ca881c846f05ac2e3825b233a19f43528d53095208dc25592d12c2a014437794ff05ba3bbc29c8557089a1c3c376858f063e41341a7942d210d0c7e1898311028e17f494c425b82d6171c12d831f1d363ad43278f351835096e2e3816b10ae0c7c2cb87f90aba3a6c12d8d9b1c76083c777916708a2129c84688f1097e1494a1786aa863f171c40186cd063e220c81c9032910718d43218a7d0a96247a18fc6ef1106327c18f4883a2c2212c42488311d76220c4f58643143a0d7457b45ed92fe17b44ee4a5194a218d43218a52956f3eb4a5849df956e26ec1ac89de956f0d6c1ae8ab6974b0674a0748838c6a18f43838ba4863f220c31e831f14e52e968e58a9296973c0c1884883863e2f7a3abc0350066008c12188828de34e6c29a45c780a205ac5d285c70de2167c3fc855d1d362d2c5f68e3b041606d42ae91671fde10049cd84510b7613a4b0846f18b3e1b9c2018553097e1e0ca6945c7974a51a42e385870e122e940b586f10a7217142e687c70b4607dc105853900a21bbc8b38403129233cc4ad46f18b8e161c02886ef0eae05ac6ee8ba48b8f2e942cd918f174a166c5d485391eae17343e393b104161bc429c816b00a21bbc362916708062524496895b06b2171a5d4c0510dde37843abc34b1752549c3ab4de1974a166c0b58ddd90ae083498885a32836535c1af84891f861d1a6ddc31d062d36ce3558f770c5936765aa858d13a9357649f858d11f134ae4e0858d1609327e51986431e22313e2c689f88b67081c2d94ba580a22e94627816b185a0f4c33e9451047241fc3778f19024a52c25a1cb43154a19bc5544b438ce219cc5a1475786222b8c3ab8f1895c72b8c1884ba5974a0144377834b193d1e8e3d193d91705346e02c8036993f40340b58c9f10ae157474d859716961aac6cd8fef027a113c2288621202d327e5d2805117533e54188831300b2390c8f3834e974b05ac5d48ba5193e3a6c3fc86ab258a081c1078df4993f05ac5d28c9f175133dea029416975301440b58ba9201932d672d918897530c445d4825b0725313e5d2816b189e157474d87f9040e083c355916720363be487e4c4f82d62e946278311193f0e3c74d4c4f82d601445d44ba582d6014442b8c9f0d5a1aac38686890d361a745d285391d7e313c1af85a3072e081c6d94c9f86062ea41888e6517fb0e245fe4c3b81da0a5c5a64ba98606215c7bb913d1f862d344784ba58b9a2e8e71d8e48973351844714b4d86e20d3a5a5d1951d361fe42cb8e3b24be498c8288ef90d7e1b048024b1fa9722b743388bf895832c6c2c689c4946729a42c6899e84eb1b9c13a48db80a252fc595416b82d6236c5198ac102d611ba560c16b1582200a561c85b10da20bc8e54a3382d62b0446d8a329583014437788bb157b4bb455ac361069528ce519863b0c8e05ac5384a3382d6200a4f5ca3306ba269a4b2c5af1ea50c7e3628f47063e212a46dd469117507ae2cf81431a36452427a84c511d905ae0b5961b03d522de55e86711721171e1b185c683d705ac0f590c1171a190c52c48b5918e2b0c3388bb083d705ac0f587d78b2e467a39ec0510e371bbca56421d843a35747458cb48d4f50f465384291cd1190609291a683d705acb0d81ea844b162c58f41eb80a205ac11281eb0c271bbc40045ed86ba2ad212ec58b17a10896320864702d607ac0a1859f1e92) (q (ReplayFast.packedGroup 6 0x2d9c33782828647161c8cf42db86c65782153c96d0a822572151c9030a8223f2142c66f12e106b633781ac8507174c0d7cecd045a1c6a0d6c5d3298a3b3208dc0ad0dde0d2c08d81ad148a2c344a386f9109621543f987c1035e2aa41799443070e0d7c4e79497165e0c4c8b881311b522d020d7c0ad023606b44a38b0d0dde0d2c0d789cf21460d7c188831306a208ec3eb8f82835f02b408d81ad0df2212c3f988cd0dde0d2c189949702622cbc6d48f67168106b608d86ef069602b436986f310aa1f040d68959124206bc49a82f328860d7c18888f515c60d3c1a882db220e39120d7c11b035a1bbc1a58921035e242c05686d30de6212c3f987d7130216341888313047a08ec0988147132a36a41978125132237dc4c541af913a02b436986f310961fcca4b898106220c4c11a8131074236a44c889750b2a065c26684650b0506b608d80ad0da61bcc42a87c1035a06bc80d8283050a0d7c377834b21561bbc1a5831106260d3c02c8e42850b02b4851838113520bcc4de4283835a06bc377834b2156046c52a81ad035e02b436986f310961bbc1a583130622016478c8125028e08b455c88490f5a205c5c187a31c8649dc2fa834f076a1adc1af8f5522b60c8a0d7c283035a1b4c08d86ef069602b442b8311062608ec09887d7028e04941a8835f2146281c4fe86f7035e2862141c11b015a1b4c379884b035a278446887f30dde0d2c188831304761f5c5b58ce316fa2d7c0d7c5931ec506b6a3480ad0dde0d2c08d86d30de6212c42a87c1035a364c79f81af0f3e4ec41048a9315f20bcca21835f054506be1ac820915f106b6369811b0dde0d2c6c9831106263c640988143032e2dac37b8b7c823702b44dc811b1272244437c884b10aa1e7c3e081af12460d6433882f31fe20c949358945050623e46ae81ad127a0a9c11686ba850726e408d89110f3a06be05689b9023624e4377834b1b2623e41ad81af25da25120d7c6810cde49ac8db8d5c8237214c4dc811b0eba1bbc1a590ab015a1be442a87c116860a0c0d782f3064a0e1c4e641af9baa1be442a87c110961db44d68aa503f20e1c14285d3274e0d7c0d74853815a26e408d875d138228e454d8671064a2c2c935867d236e34aa3aec11b13721bbc1a580ad0f3a1d72151c311069e08b4151479da8d202b43ce8325080e2c823cec20915491d76a348a270ce20a0a192c6712979046e377834b25da046a141c3251485046e05686ef069626e46c990b5216e1be4429875d10961fcc3b682990fae335c935866f139a2cac0fc828502661c8c14181870366046c3ce9121107d42de383835b064a273285ac9b9080e2c0a858c4251a134a9c18b4add9a1208e4a5649b98dde0d2c4dc8add216142ce33e8f90a1634bb4855c67d236e3a1284bc2490f353a1618883131e3209047c14adda8d226e24eec1951d0a469a4dcc6ef0696425c56e89dd0bda02b436986f310aa1f041888313080e0164721834f06be2d6c4dc944314dd277656e80ad0da61bbc84b86f310961fcc1a5868113ba46dc1888313233e101c11d81310b1e051c092835106be2efc6d48a15131e428e1ad828491eb3de447a49dd8d021b4c379884b0fe627744aa91b716ce338c5bc8fe18b1e467a56ec6ef212e0d2c8518d93292e02b436986ef0de6212c3f994ad062646b42038f19026219b40cb881d1fc22b746d48aeea14702b436986ef212e1bcc42587f30696364ca4b8b67295a0c4c78c8131032e36a45bc5097815a1bbc36986f31096205c84ad4c52659424626c881c99af2b0466b8f10a11f2a846d48aa2a00b40144ba508b845a0ed432a50898b1a23fa83fc35b06b226ca83ec169239e5614aca50759b4205a4ac2959303c6359466981791bc93a1e96089429bab0d6c1ac89ac8d77375424382030d7506be1168407062e0d440d78a9e9b9f3a1c41c44e7a51e0324273491f8056247a2d9c58f0b6533d62eb8cf491bb215c46e4a958d7a373a44cd2731131133e93984ce917722ec54a4e518ab23942284c6d70a1141be08395868e3f03fc38f43d9878a0f620f5d26703d504d62f18134878b176c1e24ea38d8a3a8a661c4c319850b5601f82d4a08f0244823408982060222155c0990555360e3608d828027074c009401983b20062836c67b2bfd3726a1a957089cf49042734d75a86a3722461cd75062119564618655221d41a6ac28312929f253c2a585471295253e4a7854d1691417656e835916cd40e681c904d0a8a416647d835d124927064e0835d15354136558835d13b13f0e2a68fc2a0730d641ad88f70a8a26d2819caaf06ba275a80fd01f13aa0d74556501f86b20d6c4d8501ba0362ae41ae89e0a0370d641ad89bca02f15342a0898a9ec7051c01981252b823d8c6e4500593fa2c8c7fdc1f927550ff61fe84d087cb016c1f24ff7819251f27f6c6e7080612fc2a990ce9fd33bec9344fc996422f240a789709f8715044a84fb7897e498c63b813d1bf53ea61da917a835f0a840988189035d3e3e0b78da09f0f3adc8d34f7590ae325a7a3ca010b162f9279bc58b125d26e6498828513713cae2c58e0c9e233c442c6858913953c46594858b138d3c0e4fe858b17a93bee1e883bf1f5a23a492f4eb3815a1ee2745c4f309f6130c7d64e4993420d745164de18dde24b46eec35912b536ce56e835d1409) (ReplayFast.packedGroup 6 0x165c27d91b50ff238e471d8ef8913b15342a0898691372f242a28970912f26c42c58ace90df268c2c489a090a7275c2c58b648f673e945f7858b14091e8e5f3858d1419117e22f93d6874b130408d83a50b05126689c929f073e126496a43db8b5e440c26383da81131244044479d844a27123aec86f163519567bd85cc8ca3101c9d844df902e1fcc2f986b509bd184e04e809905810b6e2c682da8ad342ec297c52f1ea9151e2e9920921164cb224fcdf7220616bc64f43dba7364de21ecc35b06b241fc29e89b4878b1c1455a432f9b0e277401b427984f21eca16dc58913b50a0eac8844a84270a340fac3551a6a122a0d7c3c511da0f620d6ce7b1df608d418b411b89822bac71e4105823606b408289470a8a15342a58b3916322cbc85d8b22820b06b408d8539015a1b4c0d789590dea212442a8ebb0f82041448593ab267a07dc1524105835a06bc36980ad12b21bd442a87c110923aec44b889b03420d8c9bd933d093e07d4a5395e1020a0b340e98f9883eb06bc0d6895906b2364c49a41af835a046c056854b03ea06bc5b58a0703f20d6c16d41af83ea06bc08d854d035a1b4c05682130dea21543e082831ff627ba141c6d3015a1bd442a87c121764012109c1ad16a242ec5af41f58236152c0d68539015a184c5b5859b06c607d4af081f70b9907d60d6811b0a96184c5b583591b262b820d7c11b0a9615140d686d3015a1bbc5ba8beb0dea21543e088011ff628420d6c11b035a06bc0fa8213128a24fc2a3893b0dde252429c83db1279084e0d781ad023607d449f8939015a084c47c835b18c9084e0d781ad023607d449f8939015a1b342e9866f24121bd46328ecd076a212c1ac822d127a20c432a892283eb06b40d7811b0a720a0c0fa8213127907d614181ad035e046c29c89410a8207d449d4283835a06bc49c811b0a7202b44a2861311f20d6c366866f241238341da858b1d0d06be0d6811b0a7202b4377854d0a9606bc1978949160a2c44141866f16562c6c1edcce707b50a0e4e3835b0f723c442d784c7277e0a0c596432f823615340d68539065e15a4109859725b22c3a2b4c54d0a8a14e40fa8b12865f06bc08d854d0a8a06b4056832f0ad23d541da8651234a2c52328cf55076a42ec3669209164115a62a685450a72272458985690b162c748d48b328ad30d6c53e866f0f710cbe5838b0121762c0a0d7c11b0a96184ca3481ae85073f744248ebb109620c4345865127be3b04229856922064e4a0d7c1ad0d9a2cac6c98aa127ba28fa0d6c11b035a06bc141875d065e1e7436980ad0dea21543e088491d761194859479d8da602b437a884b08ca1e743388e0d1a66482426a840712d51e7647b8931125619bc69e475da8d2046c0d68283065e1d7436980ad0dea212c40b879d0f460d6433888c109aa16248bd84d9131d1e8e79f89288f3b06bc1418f3f12d51d7605681af035a046c37789371bc219c4460875d0b1250ec4c1475d880e06bc141896a865f0a0c37781af0236256c4a781ad124a19c40568fdd109621244188ebb2396255c4898add29c62552141c1af035a1b4c08d80ad0a9a152c197828320fe1bd44248ebb0f46214c3ae86710f3a3832429c0ad023606b40d7832f05061e8c36986f510aa1f042a5907f0a9a2c7c70688530f3b1e7420388ce8f3b02b483f86d30f3a383243ac5a327ad1e762c386d3015a1bd442a87c10f39214e2a58ffb13651e8e36986f510aa1f042a585451ff62802197d469065d1e7694481f70d651d76493937b0d161a24a2e8ade865f046c36981ad035e15142a580ad065e2c7c37a884b102e1d74706879d080e1b4c84893dd14d11e7679f8aca8ebb06bc0d680ad0dde425482e432f95b22e04192d3dd14ed0a0e08d854b035e06b436980ad0dde253c4ad8aaf0ce21bd4425884910623aec14186ef23962b745b442838da62abc5b393dd149506be0d6811b0a7202b40d78283064a0cbc232879d097e084c3d188c10b0e1d7496c852f09e51e8e33889288f3b14e43ce8c31054d1e7605684650a720f3c960879d0ce223042c384f32306049c261875d090e23b46af479d880e24a2197c325050606bc0d686d3023602b449288fb20b219c429c832f04262532197c5391f86252c1e792c11e56254a192c283023614e40f54283835e06b408d853905060c94197840708ca1b4c05693b10f3a2302232c35b06b223da197c5391e950c960d781ad0da6046c0568613207211941518325065d119608d81ad035e184c81c80ad0da614e423286711182101c3cec97124120ed4960875d91fe1aee2c5896e88cb23dc498866f125223048d48f36865f4e244c34283850606be0d686d3023614e405686ef0a9a06bc2cb832f1eaa084c96c88b7100223642978ed31c190cbe08d85450a9a0cbc1d0c40717110cbe08d81af0a7207d61e781f5236906be08d854d035a1b4c29c80ad0dde1b1437a884b1092215440b8ebb0f8220040d78f55076a45ec2f6832f116a373a197c5ed1eaa42ec1df93b118a2097441c41af823615140d78407179106b6377886503590c9629c86ef0cde482470683b50b164b045d08541130906b60d681af1d9225c2141c955035f174c33786d3015a06ba0d6c875015a046c14186d30dea21543e087d70a96364c7fd80ad0dde06b450242838fae046c2a586d3015a)))) (q (q (ReplayFast.packedGroup 6 0x102a090c2c90182468c03d8205069249fc10692571f7a45bc8d7830b06060dcc83482630b9223cc0f993f51a4e128c387840706220c4c78c834d207606e4090420580f61594a34926702864524adf820d2a323b1c35f86c109860724860870f2096172405e91c328460814a1442c98f8e01ea060c59b00f742c403d80c1059213ac8c7807b018210141b090c129b90b26060840500ba0b24187807b131613d426190c107cd1016060807b276a01ec2cb80c10592215c1a1831706c224fc2e68e3b071e3dec30790c1115e09846368a5881830b2442b807b01820c3c2cb91a309f23b1c4aa4141aaa2314a060c2c900f6030429c8597236a468c26190c1233e05043ab8ded14b231b41c785cc828314e432a40c180f60b241a483431316468c18b81450eaa13940a090c1233e030420285b309121bb452c956918da0e244dc922d069d12268d188570c1e0e3c1c4905f11e21724244949a8c1f1aac34d869d01e6083c08b4405a33e0b248d183490686243c01a87410dda10144e0860e8e83243c916922b169a122a307d1a3080a0e2482f84890c59101649186ab07160dc434d85bb0b9105060a083611319050603d898b062e1d5427282c910ae08740a0860f0b6643f42028740931b0b244c5898d0c1f087430789c188160e3c4dac4a70b9126364c591a3062e00d44874755859201ec4c591a310ae1d541a484f32182467c35f86c1098619543ab8ded284622eca888a589317165c03d49878d2a31e4796877a9303130c02e8957a1820f824aacf190d1e305a491c39708e60d42487d40f1876122a3abc355169a305a3aac7570ea922be860909b11070c5c278918e8eaf19f42ee86068eab19f430385db156d1956491883c8c233404134888282830b2403d834902820872164c31905910fbe9d9836d05fb540c19c42c980f60b2416ac675236d0b261648310859f270464042c986c2215c03d82cf1cba0b242cb94dd062619541f742cf80f6165c1b082cf2582463c3478b4a859f0d8403d859706260b3c09e814505fa255c42b855f09ca1a9cb0d82431c860b54111868f16960e644c5820f0b821bb47b58c7b0d36263216ac303227a223c4ab82430446262c82f82d50dd9183e10e860da8421aaa1f7c67f1846117a17ec07b0b2e463c17e4395979e16945eb42fd86c20be472191be85ab26345c890e5015a2e4a167cfc71fa1048610e8b9114b20b3c940812105fa2c5a164c239078e24ea118ce2302ee35e210dc21b0c1e1844737421b9c3a18347144121846255bc3b3407ba16204841be91a30b0e086caa2875524a615944b482d51e661a54ac1920d117631b46698e0b1c6e396401f82c900f626044aa83610eae36544c342d584360c4442b875512d21594732812124a6551433a830b1fca0e24352852d241a0cd445d883d0396334c7bf8e0b1d3a3a9c71b8e7d14ba22bc53183ef05a9086e09086750436243c1c786ac8437048433a86ad02420c2c10d834910ae15944e28335193a172a10dc121124e0e541af89c90d121a5490689b50aca25a410d883d287d272609089c58cea1a924e0ce1d084638824c0c98119a5243e4878120936b0d24487c31300b2051c83981252a6a15dc1aa48cb91963b1214fd36b14bd09363328667013e2242090c24d1a120934732812106224b141b09086824309343aa856512d23994aa289b506220c5c1b0940f13722704092839718da051c1a68053053e28a451b8121121d2706126867d0c124d242ed8317005254c24decde519a605cc6d0499b9d1e3a2421d8cb8921f266c48749b986062ff24dacfe523be0e5a136c9b5260631d41368dfc936b38547618dee935b016c30e475780b61d5c1f149a980b60f8a4cdca31146a266c49c8a2c849b09341b089a917ea4b124d4c361135209341b08ff90d5a44f41c6834e935319f480649239246102a030c9a904da01824d4cd4702de35f2126c9a906921594b5f89a907120c0c126834e93530c4c18791af13433a1480642d384e238746de8d791c4a3884282871e859f26844d482d3059e329c6518c61195e312c6488ca1020e18441ce81cf1c090b4e62e8c851906323c6128c4718fa321c1ce84930c1a0b4c0e79046935309c470e8dbd1c52386c71080ff0926183470949a18cfe4394a2f8cca9317016478086c31172176c121498794ba296ca608a6685af03fc10087750e5632ec03e80411a250b3e16782d719290bf62408f0e820309245c7407b820209b417e900b00f514ee5ce8c1117fe14ec5dc498192aa35924acc98b0b4a26424abcf771ef20e4a4aac16f20e9253e0198023028d251e18b940f00b63e0a4a0c1311b4d1076727826d1c5e1074719487d8552515a100c0ff0401087610e887c927f171441e893d894e086249ac6c10d7e2e620a0c343239a050477186ed2a85248e25385c48d4f248c353843b085a3282353ccad085e399a1bac6a706e9216642c89351a16329a18cd2a7084a0c621baccad1ce6108c736437386925514372837306ea489c813493b9f5a0c4a49cc58d02660edc9d292a0926b398420b8ca08d271b1c349492786220c4c02c8eea924b187c19f49239ce6329c21a8e629243173471d914c922736e49554911a7a21bd247dcbc70b1627d247bc48513f5234660d89f2919b16649eb8cc11c763efa460c5991e62117c71d909e916f) (q (ReplayFast.packedGroup 6 0x1b1c83849c98cb22432147c28f0869199633286670bca11aa4e0d06d00a6104a468d09311a103ae01f80ea93670f1c7d6499ba04a21ea4cbc053028d26362e791588e8b1bcc4258817296e46ec5ef42fd85fa0d4223fc47f2c1d11a601b84690e89262e33989b0930f1bbc44e8ea887b31bbc1c983d90a7a41324c0cbc10b122f4a358c6b105fd25562e88616927f24fc2c6858b15b511fe360948485070a0c23f493f936616244db492b925e36a4495492783f206c234ac6950bbe514a30ec55d0b2e1872492c46f0ce636a456744a18ce62ab21b7c36f09422aea487d1a118f652cc90291cc921b503c484848a89430dbc250490981da0a5c69a48f986b60fd246ac19713d62262457c1ef06a1214e64e8217234d1d5e89e85368eab14e410447518ea205fc0ba8c4c8ea3318c0bb8d6e8e830efc7d6466b89de18ea32ad1a1210a198a323c5a311310e5e5c2835b144905061cb8141188518fe6e583148c77253c4d4461d9c7608442e64303828a0c0a2fbc5890b1a282a2edd17b264a265a2a1c3ed0a8639aa2d9cbd31fa62f4228cc0f1270514562e88615237217d2286c5d10bed0f661ec835909430d6c4df446f977e19cc565446591aa2e3221ad5fd05790f9e1f3843517f50b6e16d8852886b0edc5ee43e7876e2f121ccc58f27450e4e83f9032872319e477443718ce625c21b7c35d06b2278a181c8e91fd10bfe363938a85af119482c42c9a20e41ec1a8424b95fe0d7451241f38952128433541738a96340a08bd0630b1a1624482410194c20e4204bccad1ba205cc6c7407b86e20d42007d0b1001d017e8798532801f017c03d800f24ae025c7de40bfa10a20f202fc00f00f6017caa2957705f2045c1cc80bf020106fe2a88750817f1bac764823d037e58fc49384cb208202fc3b541bf9fee3d52080c00f022e0e4c03d805f0dd60be4abb9545037e0cfc10f810129aa175cb10861c837f01ecaa286eb05f2249c25f8f5525563c042fe8242822f01ec02f86eb2a8a003c08b838d040e07cc0df8f551d9208f47fb41f38dd60be4abb95452c7e1874493802b067e48d42eb8a95201a16d417f405f80be46741b08101801e101c080807b29ba3d54806405f801e01ec1838857022e081c478805f0b6a3d4c806918f0cfa170caef8534822f07cc080824100f6003c1838117080e0c4c0a39535024a0d542bb8e8483e70c1c03d800f201a045e2a885970b9904060078310817f1874493892480bf4184189400f80be003c42b807b012f184498840779aca3e3c669405f801e017c03d8fd5041a166c2e4850d0a2a16d48d18d93001e215c03d836f1a7648ac08b819501560b2202fc7c7001f101c32a805f017e072c8c58655017e072c02f853903e60e241c782ef10ae0d241a1807b09fa4a1c080822d1eee090411c85ff0bfa10d4387963b0a3a13ac1ef919b0b7a0e6c007807708de2e4a03bc0770c8e18fc5f0407794ea18ec538400f8e823a7c748800f012e092c48b8077121224347f988f880ef0b5c6b083e700ee06a468f8d151f6233fa16bcc4318d606a4615424b8b660e5c6218c8d18d6092c6294101817e1954080805e839713bca9a4101a692463c2ed84eb2a620c5a05fc05f291207cc1c4805f219202fc11c9431069d02fea27805f8caa07cc02f83dd09d61c3c05f82b529b902fe32a805f276a0f7202fc1f3060e07cc1a1805f1eee01ec32a903b017e087428c850f2c763c0408092d3138a17a2080cd4b137102fe0f983431eee0c3c1c4838f06920d3c1a88303227a441c29688bb14b21d541cb895c80bf07cc183807b03e619541c7834306060c2c05f8101043a14642878513259a017c2e495f721e64b4a02fc1f310ae01ec5408d4b11e2017c7328c3a80bf4a3c6fd814500bd04060f9830b017e01ec1c48655071e0d241a1837d062e0d3c1a89599220e04942a88e65137214b48d188bb2a4629640e587550202370c16b8dc302e635fa3aac101191919560f9838f10ae195403d474194b21d0437c8b928e8321443c8810104f519562e586118b6e16d4478460f8c223082303cd7704d237022eed28f0863051476d41f3a68e07ca1f3cde30846377a1cbcce902f205cc697438b907a4274060c3e7018210f42188437196d07ce0f9839707161ab433a836118b116ce003955119fd04060808b0e872f0d840f9885727720e5c356870d0d56045c47985c88b433c64272c68f1cb5128e2ef8404891358ec31744358bae1012215c5df130d101647283739f1600da0f9c37300520c5c1b9807b03e61544a9a944e83e70dcc1a1807b080a41840f9440580f60dcc1cb8ffd03e50f9e06083e7086610ac66843e7997a10e47464373862e0dcc732807b06c21ab433a8c3b281e421c4878125258a16bc61c4373880e165c8d1807b1eaa498c4b2909b06c2243a18ec03307c50b266fd91a32865081633e860683e733d49a4407ba16201ea090c3170bba176c18e40c193360304216842f19a5030666684351d4d01ee03d9469018201ec09081f329563cfc1ee41f380f6159486094692292364ca6e41c982860f72090c0c100f60484a3481c9028645244c084f4839301eca3480c11e7a0f72090c0c100f6167c2d0946907b9030603d80c1059204840e4834924fe473498841c99dfe01ec2b29267028645245ca820d19823b1ca8c81c91d2a) (ReplayFast.packedGroup 6 0x16441d2411b8b22046a235c1ef08d508ae2f1822a8c8f19f4b0a43c389860f0a2d4c4071d6115e62c494d8825f330c09744db90ae3d9a132c53f04c9127e083955c8907215c529446b9d2e4c5a0b0c5e302c1115e0f58eac87630b7c4234369839a115a155c10f05550d9e06a8d6b08d5085e9ab8689106901c60388367042e485c056436780e24d5c63386891d820d7caba8463062d085e4e080ac83ff1ac47064071aa8a01c20c9c597093d01c60c980710a5a02b200dc287032e006c44a4071801e215c1d8885700e207fc51582170b363f744258817001e468c3a28fa914e5085e7ee884b14663d444cf41ff80e204242bc8a3080e3120c7ee884b102e064c00788570c8e15e493b83b509b61d143668fdd10961fcc4228647045e3b3435b86b527ba0c5ca0f80711ea2161c8d18abc80e30c5c09882c9001e3f7442487ad06fa240445189c7114a281c10b85390aae28040a78f4100e233ec3e5836706d203e40ff85a91f2d085e18b82170621136e0c986470af23f74425881724ee0ed442b800f0e8a3f7442586cd0fe621141178ecd0d6a4f7418b813109b6424c0378abc89b71fcc7a893a109b515e67ee884b0fe6211400788490ffa04242bc8b2b12fa1ae43e385390aae2f9c1a38bef22e20d7c81a46b99b6608dc3dc45799fba212c3f98845001e064c084857912e2152c3e3855717923f2425c8c050f9515e67ee884b0fe61b340848237062e1ee4164813106ba366c37b88850af227da323cfdd10961fcc4228857001e1d1c5658a9f1252152c3d386b90b122b3c3e38557159a053c25c87cb0c8e082235cc9290a96003c7ee884b0d7246423d3c9290a9626c418b858d026649e416484db159a12dc20185570f4d21160848ae112491d1e0848ad08d730ed43a245798aae3ce224fd1a32761064e0c98483801e215c1d8c55d062e0c0c18885971d3638ec9629189052611cc66d8e54854b4b0445b419383260a940568675001e2c348d680db01de081c18b8c9d2012253c2e5961708990a960c986cd054a215c00787451fba212c08484831cca28cc18883170f723924519813129821fcc00785790a72152c10b83b1093e29da2bcca330fe6136c6d486b90af2211456f8a6c8af3247456f8a82854b215c00781931fba214441385790e8a04247328311062e14e4007821711ce2b7c53b421780de468c1528473042e172a2bcc857001e064c2bc87458b3608342e485a31bae0d7c7ea830b13d207b447884a7089a012c80495188af33f7442587f3124a04247328311062e253c0988fdd10921ff475d884b10621fcc00786ef129215e403791a30e8e0e3c1c48351042e172c2ab86ed1dee1b0c2e793a7045e2b3c495908f1b520d1c56c45798d9a1bbc53b85e9281e163c56f86ed0e8a1b0c117857915aa17248e581f7154e24cc0388ae88e8f01bc33a8747124525264a781311fba212c3f98237281236cc6d4899b00de2b7c2f48948933728541ae8aee924b0424336846f22ee0c5c0988da9124a2f423a3c35f2089120e5058a6e87cb120c355419382121bbc57586ed15c6413c0c98b1107ca0ea44cd4193a622215c0c985b10b3608348d1874711e2530c3554b11a62254647949232961b215c056867506d640dc3524aeb82120f743f88ae382120c5c4a78a2c95c311bc2a5837186e224a256fc58f2be52b767949020957713048ea4ab7a57616d45cf4a9781fa3a82549c591033a0e9233bc5d90cee19a483c955e91a3234470645739d6a15ca32bc657152631ca4d9d1bf276648e44d949e9841a166c94b42fd86da46fc6f682fc93674dc419c4947952e54f2151c2a30a9a15144f442a7854e153474941739a0605cc29e896c8587044c161491b841e0cd2258c4ab0b89048607e84b082130424920812109cf101c08486850c12042427383170d0a246c02d8f8306a20d7c76086890d49139e18b86852482032427389b3051a10d2152c35123120d7c1528dd68e7b3c8c1a841098212215c090c121269108161498f6a8213081439e944f06220c5c32c8109128d220e91c94628213016c0848f832a0108164418317028a04f455b8204957329c48e58a72956f215c6dc473d8e7a2adca2749499fba2144413884b0fe61bbc376894111cf1bbc4a48ba7212e239a55bce6524a6251a39ec6ef0e7a52b255ac673153d282e3398a2a9237494c05649198e0a282c23743b19232587c48d426b876209dc1358c8a941753045058acc8e7b1cf40074aada04a297a3e5c6d10f952aa695585e71f5904262ec89ad02110afe7e69015057d2a868128a2c9537116c9f24a95a3424b4c3334a938cae32141338c989383270418b406b86b601aa53ecee1265929de53b940e94f7503c4848eb694ef242472d4a6186aa34d472d4a5f9e0243e252ac1c72895291602a8c6e947f0c7c0074a39a7522f8a36ec6dd049218e4aa692ac946b4d944a24a2d87ca4d6c18b43018d020c043544a2993fe162c5eb4741a4924b043a0919485ff08bc17f4a27981249e44ca4a11a4fa0c42422c6c50de629ac538884b0972211249dc311046a24ea48ec91d14f62a2467189a4941719cc5e44a058472171a437c86f0b16163453c45c79b72171a43bc249029e21da4f5d28f1fd927866ff954293bb2ffc2c68a2493af0bbc9cf489f9dfa1f8a28ac3ed0a290f9e1f3889e939f))) (q (ReplayFast.packedGroup 6 0x50c44b5426d862e09b48a48f3f109e56141748a5b122a28ec52e8605029e14fc6cb42e98dfa566417446fd84da003c2cd8d0918da3e542e681b5234d09b6136831684df09bc4ce426d909e003c1a586fd0f2a101c467846512e6213c2038465001e0d2c95387690dfa233c73282610f2a2364636826d1f2a17342c7848b234d1bf637e86bf236925ce4ce891504df28ec3e78a4684db07dc3278f3504da4f348fd40778b3e3b1a030cc3300ee01840b8817d189209bc623406180c232241378c9a80ef01dc0b8817d18a50c7600f831c92d70d3c16f8536929b09ac73f42c39f9a0b0c04649499bb236dc63492371bcd213e33e91ad001e0d2c4a689490df6072c42783170482101c875484f909e0c5a4a4c00f069619f437e91990d7a08f44a496291c7e19f40079007061a1ab24a4c67d233208f40078948839700a40e5494da0b6462c00790c912934fd4a7f919c8b5730fc8fd8d2513ce07e42d54877961e29644f28b87171e21dc5c44933803e42b231bc6bf0c6d24ae70e849b1c4924960288ec084570a3411549238ac23d6248ed23929aa0d3a48dc6eb2a5924662ea915492033cbc6d4488f911e50449a348e7876a273a3a5c21f0e95234652b835b135510c609e84308f3b1ba43ce48b7a5521474291844a916319d419a86a4914b0db4128c9b30dd23ed2076c0ed0626094418ac235062103b645888a5062a1154a798f73244e0cf4076816491630c44189813f0272412ca7948a58cb2094612894d51f3a53ca128c33d0676094407348a3a39229f217ed3c70dd60bf238bcf250e2d18de3608f9a8a2b18dc28a4885a68e211e1ee821c908b17ac6e64435a45a10d23ced3cf024653ca3cbd295199e03323a5d3e5246a1aa219fcf73067d1a8607680ef0d4110ae21588ba8cc73cfc05740b18cf23bd433190cd016237d23a2c59b23451b76057859b041a288a34cc4671e9911fe4588d8688271b04b7340d58ce60bfa057c0d5020a02bc155d13f05560f2428c84830d321aaa057c0af01aa041437785eb14c2064e1a595fa815f035408281930b2611fc05784128d6f4f8418b441381aa04140c98467201d0aae1488d2308260d3c28c82aa87930a4429b43078b320f243fc855d24d239ec2e6967b1ef6120210bc687060e085a06ac36101a918763e1900081ab18740c985eb01a918d649f85a187920a9206acf4514ee43042d08e64815f119c06a913f0d8202ba30ed073032717ac0c9450d876a14322fcd4c90f2d16ce33d913f05221d2a0c9c193015a18d4321852d14e1064e2d981b3032604147f085f9036608b436686dd1d9917e638381050cf608b47ee884910aa3aec3e085f91d821a2430e852d1f221aa45ae8a4905de3fca30ec7071eba2c0a2fcc23b06be1ada2d9c193020a16cc80f8f090f7116ce0c9901f0ce6128455a89b106c657840fc837083270d840d988570326003c1168fd30b6621140ff85870e8a157415287f91d3629441da820f1c86187478185f90f3921160d9822d0d9a211c766835d0ba62b523a2cac1157a28cca7186b88b6706cc11686750a5a01bc8db86cd0b661c6e4fd897326ca2f020c9c36103251c56103891a832719b48bb8673156a064c56789b10da611bc9b289288dbb173c1b3461d8b623daa152c55d05490d9e148917906ce34d4019819e83eb0c4cafd81f4837f46ec6758814836701c4084824f16b627e4537871b00a23f7442a87c10366161c4b881f91fe2467c56841b380e204241278b5b0e3601447ee88550f82212c3b689f906b61ee433681bf27620c5c09881b312e106fe084824f0e3601440388b5b13f20d6c3dc864d0dba2efc0df861c8dbb042412786cd13f201bc4b8936517a1187612780510e0a19b40848fdd10961fcc18b81310dba1c544e08a270c391c5633691b712311b768db88848c3b46dc5fc45dd8cda1c1c42488551d761f0438a93ef070106ce0fc838713ae06ca0dfc4bf2552179437581bf106a035c30e424f80e21c6c02886dd0e0e1c2480f8745062e215c098824f0bba0d6c4fe89f529823f744f9884b1092077c947814510623aec4fb91cb0982141c4fd45dd8fae2112127c71b0dba01c442b83170e8a1c1c02888a306b627f47ee884b109220c475d91cb13f6177436e80710e360144383874511460d6c12748a3862e215c5af8fdd109621244188ebb23962d7445185dd16a9228e3669209076a0edc4068b46908b2d5ca608b548f5b3d544c692aa8dbb1b7418b8145251e215c42285970f5a1c6c02887b9233e01447ee88491d76212c41888170d9a211c2c588a30dd237fc7dc8f03172e225a451cab911462b548e58ad2914757449568bde908f1b344fe899f27ba26c2422c2d50db920d655492628f5b1b742cb91468dbb1c6c02880710f5a20d412786cd0dba3f84468424f93fa267c36693dd049d20d6084866f27622f0c4fe8fe10d9a1f2e5ea936512e91eb638d805100e21eb43e589c10dbb3f743dc88551b3a28cc35c86dd0f824ef23e5c7ad0e3601444f987b900de424a3d6c1090cda19cc18b89c1026211bc1b8917723662b3a3d3cfe116b24d944a6424f93e626c47f0831713ee093c47f47818b0e28cc55e86cd27ba467c35c474780a21ee23a2c9c1203d1c6e038871a8dbb42244b546b9959616344d846b7847a3c1235ac5d10db91ac62f38780874b) (q (ReplayFast.packedGroup 6 0x19bca3542eb97662ec437a884b109220c475d840711a6472a134c24f0d120e8436b88bb0ba209a417592591d9a1694463866f0b790bae5dc88a3037d09a612792d10d42483434483a10dae22ec116808d062e039c2f08bb90cde09a42ea8cd505d612ac957426984d21e6c302c823104e20c443891ca8bc31bd492c8851283a209c13489548bab1a8463686a31aa612ac18b80e719a9093e12790f71725093e45d824f1cf20e8436b86f5124a496442588511062209c2e383a10baa2ec42e885e08bab0e842ea85e18c2a14144658da28b8f0d7c5d7953f1769093e1d086d7117611ac37a884b102e093c5d78a63176a4f748bd8ac50d0243dc8db8844849f0e8436b88bb08d61bd442588170d1629945d892ad158e171c1af834f0d0243dc8d68e830552093a2e3cdd70b4a16f67f08baa837f1a2c33781be8b570d14035458191063e8a2bbc6e109f7524c27d450b815a4d4a27dc06b0dfd129633e86a5094a4adc9879177259d130e007834a890304349d6446b976e1a2c5dc426f9dde40247ef42158246409445c41619fae5a1a022c215008a099caf441518a36059a05ac35927ed01de03b80ad0dde014436e877b02a2119ca5640778a5a04ec3748143016a14b409d859f0bd6499ca4b831700ee119c52a8209069e500c29c85a91d360c9ca7681610ff230dc317407782860c5c1169267046a01dc06488e9076a53b429c86c30b9e09ba0f7c1ef01cd113642b850682771b7408240b58cfe308c05a86c10b9e499c7be813b0a72324c1da8317045a09be76586f8816b1b0c33f852d0b3e12fc26180b524b6198c474825904de2184a11426fa90218ca0bbc05d079e390a02ac467044201548d19431233a29da04ecbd10b4a2f2202ac70d02ee119c02a93b90442027435686a5210e14b491a86891e4e21ac34b826f0a72155c2e185bd202a1204226805d1c86171c1e0846b11e2066403d446b9f2a11ac35f8ef7025a04ac7c3834106be3afc5f0897713fe236c0a0446b8b0e1b0c37684fb06a254a42358ccb00a229d41698bd7194a32ac2b58c5689f71bb4365818926e2122c27d925517ad13ee02886f3028221244b6942712dd1206220968f004615da137c6970a5a027413783cd04a6044c803844f0a3e3eea1e6c69711e21c5403d81ed0b9509be80a87e282ef156c0bb870d0ac61ab40748add04a505de8c7817683ff01440ff417788ce08841374055844219fc0bb8e43079a0154240886b0d4905de3c685d9210d05d60ba817718d5119e110859b2346421a058c59508ce1a646f985810d8202c224dc4030dce1e0a197c2e929ee3822174c48d10cd0a7e04a927083f71d3c3e685050936350c0fd41cb808201f4af280ff1b7d064615c8a5480d701ac007834b05d237a40c8829f0dc2166c47a81cb0bbe178c2f086c1001e0cbc14489090eae03c433084f1a99e50bc31642e9801e0d2c0c886e109e2198487994211d6a57dc17444f18322003c1a586e1053e24d436185df001e23d4316869b0d3a1d5c34084830d590ba64da8660853f0c5c035c00f06960644035800f0dc21d940e588570c91072e36188e3284501ae42b9585061e003c1a581910dc20a7c0e5806b251e05144f0406b80d6253c33592a705d2183444242e9801e0874205942101e218920e5c30f03965152035c6e100d509be8d18a7680d7101c46787950cd6253c7328539254e04c4007852d11a601ac13782e918da516c35542e9880e003c7f282e928460a648cf868120a60c2436095f70b7a02ec87e84f109f501ae4a5896112be01ac47e44f189e2279227dc94918b635cc6ed8de31bbe142c68644f183f22d1a14fc00f069641940c8426b8b1e214c2e5826188e6543a0c8c00f0696213c130830f04d63cfc0c886df0b3e53742af84fa832309ac130830f109e003c1a581910df60a7a0c8c26104d60c3c79f800f235a166c6c9867514aa1d5c0c8819701e216ec2e2429f9e7e46b42cd8d930cea295422a903b032e134452f426b801e0d2c135855f04c2003c1a5826b0df61174212884f080e0f7410e8261080e232c187895d080e49f443b426b84c2213c13590c1053e0f963eb94dc853f09841878e5704d7213c135840707b909ae13084250182098420388cb061e1094007826b0b562572135c00f1d6a193ca878d07022a0f92130c26b22923424007834b04d6157c136883d04c109ae427826b001e3cfc68482611b26211c208920d1a1d09ae135831684db4734416841084d70984427863b129e103c953821c84c30c5c1368d9309e209b47f08261133a296c48a8a3b053e2972130c4f1129e09b47f08ef7001e0d2c764840f1cca09849538681233e213c636830901760b04303860506be44fc1a8885309161a841eb87112a3e09ac1b18b27162d181e37d95f70d8619742f4460584da003c76492a709e239941308c6d06120bbc7f09585109e1e548cf85871382214c46986050a32530c1eb951f1daa0d6c4f6868b13dd1816953800f06a2253424588870d4218141eb89670d162562302c7510c0e32ca278c7d704db0c5c136884f09e2072679f81c889e309b4427866b0c7613c4860909b04c22964007950718da4f242e6426d862e003c1a5826d0df614e442786051e7e23845c64605801e3c844478795119e11944b9865904c2003c9538c6d05d33e548d3848b00de) (ReplayFast.packedGroup 6 0x4d2a03fc111190200ec08a8e1100fe3884248842d01ea12b49a587e7157e1cd441f8299053a181a054c72b0559004e04880691c4210b424f807f1c4212440598c810226384416582c71c32383c0ee87e70fba1cd405480131c3d02a607a80dd0cbe03ec6f5913d05320d3426d80a88167388424880a7885a03d4662803b00e607dc2168e2101b6035c7e0872b197630bc3b381790906388c6a2812301ce13f43758511109a0e6c45c831080ff38a403f8e110226320408a8dbd00d210b471080a726861fa4348842d01b63f0439583f719c232ec27e8d7902f2139a053cdbd01223884216849e80ff02440348e21092210b407a82cd19b2127c3f387e51b7a1cd40438df1022238646d58c810076029a001c0011c3a38940018e1f021a36f40878e1100d238847128491085a03d425680c70fce0b2c16387dd1c32383c009d52b0bc100466408abf01d637aa001c0030e621fbc00840039c42124421680f5000612ca008c42d1c42124403f4003821a36f40858c8100d23884248842d01ea1fa43f28fc10166004c0018df100221d9c6d583f109fa540a059c10f1c22042c6408e2101be0b341638e291c1e197c059846d07362104305852a8167043c70882c71c1e0b34714810b190202cc71040019c4238942488001048a387c1d5861b1a22042c0878c811c220b3416381dd1c52383c3f48e070e5602ce059847510d6386c55f82fa8c37389471084910c361cec3f781dc8c37389400082451c3e0eac06b861b1902044c0888e111b7a0b341638e291c1e381c32f8f1301f61d242c98deb1a8a57041108d1a8c37033c7108491085a03d432e8e11022a36f430d8d4502f206a47e78cba8cbb10b40ee87e90e5632a4178883e8c373884248842d01ea434c22c44db834a36aa22ccdbd007601cc21680db08b232ea122ce21092210b406d81dd0fd21f9c39587dd0e6a0914708810f022a044c6888dbd19021d2401d8cbb1a8a116661787671c46146c0734245885a388416582cd058e38647148e0f048a344407d8deb0442136c70d805d055a32040888459099e36f226dce090ad6178222cc0df01ae0e8c2218037081a3c2c30d9298855b315465442459c1e0bbc2168e21021604346408dbd1c4e31fc66e887f1b221d9c6f58d45055a0912000ce211c4a12440008d11021604340ee8c8100c636f47108491085a03d43f280031be205fc3b38dab25be388a001c0630fd21f943958013000601f20eec42d1c4201fe07a84b2800338847128491085a03d404880011af201940ee8edc800338847128491085a03d406f80dd01ae00046de811122be3204708803b08b258b403f445989b6320221bc17d1a89002e640803b00c638440488e21092210b407a8a97095a0a743f28e0f1be2021c6d5834d1c3100060488e211c4a124421680dd03ee10dc27e86630f86004c0318001001632040898e110cba387c54b845905320a8414e864d1bd644f4707465d80c6320432e8efe8cc710b471080f5200110de71281d301223884248842d01ea3b740fb842d00c6320421b865d888a172a21bc8d70a36172a216ce21085a388c21b8e268c773514319c6251c3d10b620a8e2101be18cc713843b085a320470d8113021604441d19131263638446888dbd081a146c2878e2503a635e4032863b059a43f4714463b9c42124404880f520a918ce20a8e21059e387420b95071c3510f621e8e268c4b06840d28dab024a30a230ad3411b55183691f80fb05320a746f5860790d6383a2f0c34d1b5514c60738d788a2f1d9c0bc851710be3512053c0a7053a0d3470744e781ce351226dcc551c21133e3a48d44890736f4640876702f23e4c6a244819a62516a234c4db22e2133c1af85a3089301446eb43c991da139a1c5c5870e0a1124389436b8dc21b9c2b2426b8b3e050c763425f847a097a0cec19d08d109062038be082030fbc1b691bf04821bacabb83432a8a48e443e8100848346fc1b6834324720cea0f0c2ef06d504863aa85cc81db0f2489f82ed11b903861a286e5001e3aac93f892301d902fe2e28121017e3d6c007858f0b36172c135950f06264dc40f0806b1d6e1b8c29840bf81c2048405f93d71725048609085cb1d5e0b84810844f0952341c1d883508243172c82185cb1fde0c5a05fcee327ae172c20a80bf1b8a048205fc4150b960904a288dc5017e513a120c4151dc64f5c2e595f504820e2a090c41507ba0302070c5c50e1a1ab424185cb27ae17142cd81b309023b8c17090210bc2003cafa90c704a60a6411a823b12d6003c3778051024240c44b48d991de6038470b41219a3a39cc6568e770076124409045e1a042172c9eb85c50b3606cc77185e12042172c10391670952215c47844838b8a166c9eb81b31dc6172c7579021090617841038b0d071e39d22f0d0c704d217849ad83a32086113a2f0d04308a1120e00790c71d6a120c0d945a78076010c62144978922125c752439f873e169ca6380a48bab138c1f142e39ab20b8a1f7d1bf052a215c2ea891d06860fbcafd45d58bbe1ba4af5885706da0d0c81786c311d6237a128c36d068609421f7c5d9068655146a783ee8b8f02b476045bd801e0412255c02f08090bae035949684d308f4084424f87421b5c45d824f0d1209a45db86f5124a212c41885c684d30e8436b88bb05d609a45338a650dea))))) (q (q (q (ReplayFast.packedGroup 6 0x36f4640925d00765a3400187310b8211043f7892b2ad9000e640800b1b7a388c118844f02fa02246a28e2500064c2203fc0fd2992029200bc001002e1054217808d1901005e688800b1b7a005c03f8087076250d2043c00b1b7a004c07e8087053217e2043c00b1b7a004c07e808703420022043c00b1b7a0ec470c80131902018c07e93c9095e1f94103801301fa024447880a91c520b64409808703b6075c7128d791b5616c49b840a99b12417c2e180be80ff005c6408e111a2202a439b87df0fd220fc07d8cd905320a746f58e291c1e088443582e7052e387c3268eec802f344402380a7003a007c027804d1bd6351471385ef00fe031c7088df901f608cc39b80172ab1031e023800b1b7a004c06380d11c3a1f2422283bd09ae388a068c0fd1989031e023800b1b7a0fa41ce83570776086c3e28d890f9a389442e850509fa4cfc6bc4013892612447148d891c49002e000800b1902004c6bc816d20123512053c0011ddd004e71380130016320406380a71c41031e0058c810002388c0bd883b1a89029ea8184fd25be3e1439f8e1d1c36389420d911510b9004e0058c810002004c6a2817b1c46432c7c28e1b1b5635140d18fff00fe10542228e211256041c0048fcd1a2101fe000808c8027002c64080011075002e0fb807302f205fc3b38d451c46048c03f8e250016146c0a881652a061e740778dab211a564470d8e1f0ad62204710400b80e607dc3b38013115e004c03981f702fe388c03f892b1c4a074c0bc8d450ece048c07f80630906059437584fd0a2214740538d110132014c6dc80991c3a0c447808ccf21320acc6e58e0f1c22386c942800b0fa1029e09181650a3a14443758dab1c4a03fc01d81a51b560c4442b8f011172372c1d98e1b073e387a009c07303ee05fc711807f125638940e981791a8a1d9c09180ff000207a488395030f4a13f401f8d11002606849b885670b5a203c3f58e2101430b3c256403f813606e403389af0b7202ea009d5030a22441c0918073007613f4375809b1c3a0c4478080591fb2372c84c8e1b250a0a643a690b880173f0485c4009a99234b2002c447254d000e2898527046100067108001000634440098e1b01420014249848f091a38a470e8e1f0a3e149423a92b8800b000c688800b1c460024640810d1b7a05fc7108d51014213f40098e1b000634440868dbd001232040008e2101ae001401e803f1a8a37ac0538e1d0e3e35e429485210429029e05084fd000634440868dbd021e0024640800b1c46000421680f50a4e35e463f81cf1c5502860018d11001604340008fab1e51004e0058e23001232040018d11021a36f40bf8e21021e3844000842d076a004c0e5872d0e621ddc3f782e91c3e0774068820106fa0dfc70c87bb1eda114477f4003801232040058e230002388406d80031c360284118817d197e351470e852701cd02860018e1b01ae037c00080dd014236f46228e11001232040058e23085a388465d923f0e4e1cc414c82a1053a1f0c3f78deb1c1e420c89e8e290c9a197c7768e1e8007035c06f800101ba02846de8c451c220024640800b1c4610b471080a7197648fc398829905420a743f78deb1c1e420c89e8e290cbe000c2468e1e814f035c06f800101ba02846de8c45001232040058e231c42036c118817d1a8a039c09185290a4e148481288b901d63872050c009190200ec0058e23000210b461787290e621cd43f7842d1c4203d406d8749014a12b46a2848d0c650026000842d1c4203d406d810b022234446de80091c3602840d081a9034a35146d586250916387c2b3848d0c3a3822050c10b1a2238840048e1b085a03d469680c50e7500260048e1d0226000406f83a3088652cc205851f21fa1aaa004ce21091e04446de810b1a22002c7118001085a036c83787e90fce3f043ee87350e923514050800907e213f428185308143042c68881111b7a1d246a280f501b6029406381a1034a159c2458daa801700040058e1d0142344405382551c36044c3558e21091e10b407a82451e5213f42568edf10b90916710839d091e01a42168567058e36ac2bd8e1f199213f412242c7808e04446de81131c2210b407a81a50efe0da41dc82cb023204742698e191a8a0b8c026814684ab3e140534245822236f4710848f085a03d406d8f290ace12b43f387630fba1cd406384950e92001470f8d450af6189442f8dab1ad20632075ce111bd600447fa80fa814f0004050800b1c3a029c2e08dbc814f34446408e21091e029a063c0f501b61d2405284950c750286000842d0216043c0868c811c2201fc0508cdd1c4d0286710800b1c3a123c21680f521a501fe6de85171901004e0858c811c3a043c7088e21091e10b4713962d2239002e29c80010b4610b4710931b0a26386c713800b1a22042c087810d190231fc7088dbd223a1cbc12a87a91056387c43195910c16535c325400b80024c6c289842d1c4203d40058e11022a044c640807f202238a400995910165004e71080a1000210b407a90fd002602ce45f8e1e80ff36f43f487e70e561cd422c84ce802712741c8967a8017000405080df0a260bbc00584452d49002e8e686610c421aaa001c42d1c4203d486982ac800338847128491085a000470e80031a22004c6de8111022a3204708803b00fe387c0058a9705e2) (ReplayFast.packedGroup 6 0x388c00280030002046409181251af236ac0ea800b1a2202ec710803b00ae05543ac87ef00ca023c6404065800a388400080bb002a388c0818439010d00ee0018001082a110c6408e270206021c3f4872b010201d492e400b824635e40928dab03aa024c032802b074600547118003000200ec20a84431902389c71080f71976002c39381a50e9e36f46e988ab1c4a13f40f384a71d3203cc71482c5218500ee0918d79024a36ac0ea8119002a388c001805702aa3ebc78387750e5a22cc6de8fcb190210f465d4015800a0054050803b00fa386c02d84ef074601a483595310b321a0c4bc96050bae239203ece2100760054000900919020024248848d1c4a573c70f403b8002402464080a11a2200ec07b8003082a01f471080c50e6102860008005007302ec2cc8ee50171005600090091902387471082cf091e040c0048e1b01523312004c0032bca404c4334005800606840048d1100a606f40dc8dbd1b5607340028e1b1c42041c0fe87750e5657940538c80800b002468881bd1b7a06e46d581cd0342000c710810703fa1de43f780391c3a123c0508e210072387424780091a2206f46de80030342041c00080051c46107c00a4039800200e4b3a8c808073002468881bd1b7a06e46d581cd00060684710810703fa1dd43958001007256d46f590232359021e23a80b28073021c7104009801206846408e211c4e002e01d80030876033a004c00b1c42002470d80390002001471181a10006029470e841f091e005600a883b1af100560e787190a0600543b840a580b6593a01cc0fd1c41002600480f701f2002c6404009834200040528e23018e00e4a998e211c3a10542478008818f068400180d1190102960d08001014a35e4063800301a3436c71040c790763202052c0470342000c06884fd0a06140470e8e25014a06d46de8719018e1dca052cdab023e075425380470342000c05287330e721d843bb818d0e32159c8288dbc81a3011c0d091ed0342000c783877711561c646d581b51b79033e65d80f721b1032e5b9863916e100563e6874f07e200540aa40c78e6a029201ec4fd0079030e00b8c808153320400180010e5632ec0408d1118fe01d6638902300e902466d7885c81133bac6bc4069a496016c83583a311da0c4202bc4fd0a02102c2538e24808754cc640403d89fe140c712885f1af100668048c80802f00048044011ad463892005cfef1b79000e710800300163f34640400b80220064001800b1b7a00042e185991c4602ec21b40118032005c70e848f0006002c6de800100d20844021803d19020b3c0618057000200640058dbd00d2084401e80c3019e0df40018043002e387414c870f05720adc7088abf05ee0042034c0031f9a002c6de81e31af2000c640816f1a8a118c7648f7a807b006400b8e1d091e000c0058dbd040e010c64082cf020600f402bcf7b27b6351400f805702de12b470d8d790fd20e740b28fc109fa0fc201ec0030032010c640810306fa005c70e848f00d20ae43878deb05620adc01e40439ca63b94390403d9c222afc7c08e0e8033000c0058dbd037a35140218c8102fa388c08181b71b56070400b8e1d091e01a400085c11c4a1c3c0ec80191c36015c811847d238602f40088e1105621cac3e88e0e8033000c0058dbd036e36ac0de8d45008632040be8e230b82389401e8017059e38743d580890032387a044c00b1b7a000c0e0870f0086320408181bd1a8a06dc6d5811d0342005c70e848f00d211e499d81911c1e2afc0c583b11c31010e7e68002802f000c7e68003001636f40218d4508c63dec3438c81002e022423b870e81133dec231859920ad010e64080171c3610bc081800b1b7a05bc0be8d791c46146c99f9503006636ac02190df2b225a3c7128e1f1c5215ac70494f72021010e0058dbd190205bc6bc81e302fa388c28d8169002e386c99f80430c6e000c04c80010802032c87e8c350d55010ea818dab1dfe42bc70f84a71c4a00662b5832e802f000c0058dbd0746005c6a2816f02fa35e471181e30a36110498d81692a0618dc77f90191c4a36ac2c28e1f0ad6389c028843b0dfe2eb200bc46308f611f43874003801636f4a4780191af2000c00b8e1b1a22002c6de80430112388c1188171190235147e58e27082a110c0488e1905be0e341bd40919c3a140c42b801300ca03f404881db015238946c48e29043647747e083f68153387407e80a90e3a579c70f40a98e2238a2044c0171c36000c00c8d79001636f40008f85190205bc6a283b10112221c1a84089801636f400b8e1b000600646bc8f85190205bc6a283b109de016c2e1916f0e1e051c18885ff056a1152021c00b1b7a0ec419c4019800602a40448019059e002c6de93091a8a3444a818dab034e010a044c00b1b7a078c0b2801f014d010e0f181650056004c021807e8033002c6de80a92612351468895031b56069c0f181650232005c70d80190882110c0448e228033440477f8e250032387a054c0a90006002c6de910706a2078c0b1802b071a146461a40a98006002c6de83b11236002c6de81e30f4902260be8c80810f10ec71340039c4e000400b8e1b053632047088d11001636f492e800308760ab439886ab0fde021c2e08e25092255b2043c85704621c0c0f18a67066a02b2001c4151c22005c70d8d110016)) (q (ReplayFast.packedGroup 6 0x2e681e806a81671d4c1a2855500d502a62038a58814f0d041af8448814b01447ee40a18dca3d6c1a2855911bd027e2038b8c812f18e495691b9212d025648e8333066e532c46f408990ae3af2040c9af1b15018e7748fcd0505009e33e9177004d012e34590972af24dea013c67d0112024401380290102018c42b809520ca157c8c08da500950256044934900c6003c11e80948113009c81e806301110206013903d00c619f40448600804f018c01480270cfa003c040810504d2586c8c09447012b19f43878027012a1ab2040c06328d20204014809f004e19f48db800f04be0dbca1585cb0a7227fc4bb8bd709762f1204ad4ff2bed0246a7e860280c7020433e919d0122018c80a8f85289d018e013809f0052020420a919d0cfa1a9417080a1253a02442b192ed1c8e018c2ab8095012e32ac53a897704ee09c46c68e01000236c40b2812b08b648d204bc027013e00a40408415233a19f435282e101424a74048856325da391c0318557072902561ca8e7680c70424056887d202a39cc6568e411ba2347473b81072686018c04a849103a61fa43f288130e560a7c1688cbb0002397c04b833326090286040809f0cfa02442b1929d233a0bbc35286890052009c05083612316519413482410d421b54245835106be2d844ff835b25e90286040809f0cfa02442b1929d233a1a9401380a1069653fca289447047229ea050c027233a0e240508131062e21f41a740a1805246741c484a5004e027c0408415253a391c050810910fa0c3c68b80a48143009c04f80290102105474d919d253a19f404885630aae1a941a18481094a272418b80a1202a029c1ca8c4104e23522053c3951acd029608480ad10fa40546a08c431ace358c6a68d5700c60b4424f40a19c8e001c53a8109015a40546218d671ac6169c24b934a8103028442b867d014a0204013867d01de51946a94081a7ea028474081ed004e1a8442b8f2911e619f4a28808106a5029679488ee8143009c42b80a10b6a19f46a940a18dce30b42eb94510b6e00a433e88ef0d5a044c41480a124c654846cf40a180ba175c1ef94490955027e04f85c3231d027e33e8ed90cfa024605f86a481131af427d4027a0e6009a03dc60f0122341203ac9ab00ea195a013d19d00f6176433e86010d4a009c6bd407b8bb219f4a84809f214a31e433491750d2e494c3009235148a0aa480a846700ba423403d80f311e204548d1858f0b2e01542dd91811e3a43ac6788351234e42a4a49832b19960dd4028824114ce0b4c044407ba4a619f42ec860100ba19a41549509214a036c186807b001e0664502409f8bb2028404f93488143429433e800f0d4a46742ab83cc813f42942ec8d4f0cfa46b4387858f06ce165c300867700aa027c1a887bb23d21ab204fc00f0cfa1c3c2c791ad0bb20d9c2cb86011e3a067c7ca86ac81330a4ca01409380622e92048c241150e0fb4533408f835e0f8a040c221010102266308c57184e328c0d28074810f540c39f910881030a5ca18934c80ff06b418a830280fb02b4904407594260fb44f840698d9e244430b406584a625aa02bc95727c1014e5088000809f1094161404ba5264cac3f6805d2139010e344835f124901061b69028807b0d64179803986c64bd200cd1071a5251c42bf40178b32166c0d940158d1a513c1e9925328a20f0433e8011238a1a94aee8d5280230054a27934908860f4c2239329002240fc6dc4011802a19f40158010802b00542ff814a802b15d413a804f1dde405486494a8802726645ff813314490046304860307a60a6c06b8db88017394c6c9804a801304a499f400180020c4a002c48f082e01fa001c4411dfd000600280150016004470e80011af2048c71080031c9a320400989971a21000e2cb8f5509e64b0498485cb03e23be2000ce21002e320400081251b56004470e800b1c36000c00495e509261c9c714874f1d3213f445540018016386c00a8e230002006420a84330085006601e8dab0072030c6de800b1c36005471180050006000400c872d0eee22cc688809900a602e405d8147078624ea01cc005000238847f78c81002600e4688403d80160054002804108e64b0401e4041808200542e5404180160054002910d236a00f60a38059062100660208c2e8023002c70d80151c46001400184190032134c2cb84f3024e00446bc85032b5220143e6874f03f655944558e250c2a387a008c0190b2e002c00a84f3024e3d542698e1b073a388c20c80030a9e004200cc00500323444029808900020054711800b1c3610641f48503007a0e84804844a807b005471185030292006468883e90016386c00185350b5e16dc0338dab0122388200cce21002a388c0058e1b0832000424780fd001212b464087e910763f0496e8d78801738840058e1d002a388c00280030002107c02b87e90e5600f470f80651a2232ec00c406588ea02ea02bc00b1c3a0054711841f091e005cb6d8c80807b0054711841f1f8200f4ab2403ba5e6172a005c00b00763202005ce2100ae3444005801380060054711843919761cc43f7872d0eee1ca439a80f7000a12b42488493091a38947148e1f2682027c3068dab1c2222cc0098dbc80af005471180050006388401d8c81020610e403287e90e5656d40408deb1f8e31fa01dc05b0002593a005c3a3002a) (q (ReplayFast.packedGroup 6 0x5162043c087002a05ec05b86eb097e2ab47aa40878b2e12fc04384f910ae10c2043c015097e05ec9fe800f016e475c1f0926309de10c40a1924901e90056043825b010e00542a986eb097e165c2798d19077e04247ba80b7217605ec37584bf25561a040ba40158aa642ec0bd80b70dd612fca69817309ee4aaca76870d07a200543098edb02e9021e18b86810192021c7aa86130dd612fc27785332c660e8ca5984bf0212141a043c6130dd612fc0af808700b6409401b922d06223e241a7408782ae184c188815f0dd612fc1968f890e7a0d441a785912582021c91692c31f5905ee8c592ab0d0a08f4309820282eb17a452f8021086905ce1df84f682e331fc35380a8816f02dc9314147a4722a6c33340b7897e4aa42f285e710ae3eb200ac5570212498c0af84cb209200543c49073209d005600a801f005600c405b410981aa057c3758109099600ac018904900663eb40a38015080e28b20a3c30f0ed504262ab80d58066009c09e89a880c726f40ba8062816f17f470b409d8ba218e406a407784c603c4a3b406398a605fc6b94047804e042405b8077008e02b403187b9113a05ec2d0814680c702dc44e817b00ee165c03180470a7205c408280a502e62fb40a1817d09ea520c25b809d27f505f68a4815724ce08d477d41738bda215c0a58213035905c605b889d02f601dc0318171040e08340b987f91d024d5a0b9c3071cb63c640d94171913a3a6c0bd4147850a15145e44109821201da05bc077016e042680b817b021215142d08bcc821316844ba40b780ee018c0c58539076a0a9446682a680ef2e9c0138b810ba619bc09d86ef008e02b47ee850b109608b400b954512b605348cf892c80c702dc03b80630b1e14e40568fdd1096205c0138b810b8a4cb42d1822d1bae45cc0d940b780ee018c29c9249232a4b041da83a5024a02dc0bd86cd00fa227408483c711d902de29c919500c64b041d2812500b649242c88047015a0efc1e78037016e063c0d982350ca2390c3dc85ed0b9a083c66d8f6a816f14e496083b5031601de0318539174e405c960817b079e01dc6048545132901de0568fdd1096205cabe92c1232a016c92483bf074a049401b83cf076a02b40d982350ca254ba031c53900ee02b405b85930a721bbc4b4814700c62e020a3c1470d9a011c29c80ad015e19bc2e98fdd1d663b34428822d02e24d1c10b892082e355141ec41478d9a1bbc0238539015a1f1c7ee895b1096205c4188027170219bc2a3814d126d011e0be8046816f14e426092c12352400c1da817b234a227203bcba7202e46a40bd404782e6011c29c957d028d011e03b8171008e14e40a380b70a8a2f3427083b503171b3403e40b7815a25d44b686d1016e482203bc0470a72051c05b8147008e05c45f6817b0a9a1504382877d00ee26220bdc12b0a8a0e820b8c0470a72051c0b88bed03d6261a0b8c0470a72051c0f5889a816f0ed4270404782e6011c2c385390dde2e044b480638d060f2c9ba8062808f2e9c056804709aa4692023cd03028e14e40b880b7008d05c60b88ad90d9a0c920b8c5390da201f41da88cc828f14e40b8817b028e063429e86d1031601f41da86ef119a0f120c5cbf30b16281a0a3c17b02e214e405681470a8a1b4437a884b102e062c485807d265a0ed411688cd0365062e2a2858b1322162c05686d10dea212c40b85410a8a4cb411681b30b42258a0a3c1710316162c5e381910a9a051a0c8c5a10741062e0b888fb0b420a8a0bdc1710a72062c0c68191141a05ec47d4191831a162c5e3817b180106362fb8f46831705c429c85450a82062c2c589830d7605ec2d0809e8317045c47f890702f70f0c2439003098a0f220b8c5390dde05ec0c5853b258205c40c6854118120f545e6418d813e0f545c84171815e14e4377817b031614ec96083b509821c1405686cd014a212c40b85f30b9e05c48ea85450bb5062e0bd853903161b3403e83b525821e2a0c5c17b0316009c13c418b8a724b0415383d5130d05ee29c817b0a8a1b440c592c123520ed41e7897500fa25c20c5c18b02fa009c11b418b8f0205f629c8f5682f714e40bd80270f463d5c3c0417ba492465426092c12352016c1da83bf079e06cc54980371172088c3658bc902e31c14057807d15761df4606416d8b2e498c74d87f924be157425884c120a105a6afd887c80d70d149dd855900d5058e33e86811cb5055e933826a82ab0d64339879f25160c120a8c22f0c8a1ef43df88170f1e528c93b414b8b2e3bec745407380e6521a0a4c90506b6254a0a3c9850b16240a095c40712b9047e0f2864f06f50476384810b023a047c5d481238286223208fc55f1eb628f4abe899f023e03a4524411f83f222f4679411d823a29c42af810b0152003c22b8ba91ca209b42d5854314d504762af86e120ce1c0422b85ab1ca22ea208cc0b924fd043e270814302ad04361a48ee68217101c48b40ff8dba0d0c07f4107902e137ca4a85fa807b1b6401e4103874e175207fc3ef05f903f67d98a3e81f702fcafc40f98bc63e82006c69f001903de69a8c388037215c00d40f58cfe2302075c2ed0601038e071820480bf132402f40d186b6249a067c5491271011e33f845e800b011c00240c78ac6003a05cc34528ce02e204ac33b067a087c04a8dc8818b3d3c17540c3868a) (ReplayFast.packedGroup 6 0x7c1969517075200bc02d8028805f00cc006801f065a545c1d4802f0f0e1b043748056806700cc01381c92a0e0034013866b107900ce00f803f062e0c4c19882390bfa429c8128032807f007c1898331204a1adc00f8313065a0cc4a49800d007e005425f8057a9a20c5a01fd0252a0600fc8a4859f038e015a01fd507107a540ca839025001e138c27586c3233e016c01f81b32b3e4a1c1208165267e01ec7ca8074807f403c87b865b100500b68128fad0c4500a68129465062e188ca058fad0d0e184a00fc02d005e4ed4017802d003e0c5c1a285650dd6188c014932e805f541c006883c805b007c1a2800d005a1bac013802f0aca101c1f2402faa0e20f2016c02d0bfa1b0c01688572a0e007c1a2803f001a360c017403f8bfa017411c885711d21b0a016c03f00ba541c006902523fe0f84016883d09c62ab4361865b21ed00b601f801f068a01741879507001a00b484c8103107900b68ff805d204a0f842ce802d1176541c11a808b0d0e3b5c556812f0a72051c829834102820d7c1a6817b010a199a01fc03f001a022402e80f90485022601f8235080e0222042c6891ee100b602e802d1a72090c2ce868724b500fe11c803f10ae054a01fc8570bfa003400f83452a0e353c017c5651079007ea838375001b00bc01f800d0bce021414a81f2801b00fc42b83a3203200cc00f95a3011a19549998e2d0432003484e408dab46007c1d185df0bb22a5418e95d5251d00fe1d19019007e02340198909281e024c0968125032a1b0c18b85fd1cb5023601f8085095200c40108857074604d4207808d121e4aac489822304524524530408d806200840479448810b008442b83a3081a102ca0984bf1c620f8a01fc3a3203200fc06f840d0816021411a822a810b005401980850f0a24ca01fc3a3203200fc07783792722247c1468032807f0e8c046803f062e462c02dc05d080e0f8201fc355069e0e8c42b805b024a1a0401b823504560b0401f840e811b215c14580f3074640641468033010a035400f83a3062e462c667818b155a0c741f084090b3a25e2042c8570116049c8c589328067215c0428036805f032401a8033005e0eb40118507075e385c20880ef01be02348e690f30dca003c06085650b2e38d40a186288193063c06480d901be1034205850f0a2643f435595f707621722072cc0b16e22b9c1ac92be81b3032442b89af09520ddc00793f28193063465880c1031a102c07780c9068a40642b280e501b2039c20940e581920d140c685650816039420794212032003c1a0862704b2022c687418da032063c28d850f0682063420680f10969063e85880c0831b146cb1d861f2a79044e20285d70485032618c86a68147157c074408b819223a2022c3491b8e014a002c28704210006002808d022237440898e4b01be0bd468e808b084a4a9c65880231c06355427e840d0146182c39b80451f5e00046b88d8f0a46189a002c08d022239cc17a8d1d1cda4a9ca838d551cce224c002418b855e390a0bfc027031605fc0bd418b84122f720bfcb930a922f120bec027147105ee203897682eb0d6404e417386ba02720b4c6890cc9057e302909680d31a240344159a37e4ecc17c83432aee390c0b48ccf055e11cc75c41558cf645da06bc34f0a6e146406b413788c61732063c0c701d100ae015803312761152050c0a102aa009c09b415580a2215c6c98407036608b411a823b02aa1b3437a81591096205c996817317bd0566203826902be2f2c6c98407002a1c6c5e94155880e09a45ec4137814a21543e0884b00a205540ac8137016216548b8819717b20d7c22485a3236222640bd413782b204dc7a281b2826f029409b81591096205c0aa8051045a05d457b8ae9265a1bac2638afd21320174450929515a505d605288550f8205d45488993277a28720bac0a510aa1f0442586cd00a219cc76685cf2a162a1405b8a0e82b3101c5ec8155014a04dc425881700a205f45e587ad130205345694137814a212c40b815500a213f40af813702fe05d40ef85a50e0a260447b8449292e2f641af81590b0105fe09b815f09fa029442a87c1109605540288bd900de05ea0bec67315a505ee0238817041206cc1168a71265a05ea09bc15f014a05540808f3f13be04dc7a2817482f72bf405b8a20826f212c3cf856703be2984382858b050226ec4d39499143902c609b9171016211820bac8550f82212c3cf8af11516304c1798359288608bc33991c682bf101c0af8bd882e70a440ce917882bf040402880a502ea08b4425881702be05ca0bac317036604c40a184691302077ca608bf082e74cb45ef415f89fa02944248ebb0dde0a4489f867b06be1c5c49285a30b4a1a2446e81b3047609341cc8bd282af005c8cf415582020552050c241068a522c79d80a10dca48ec0f7833e82ab101c5ae40ed815e04ec36e80ec82130fac3f040d785da47da05bc1551fe100ee88185af273600ea043c857010e005411a8f55077e3eb41898361016e0d2a043c31710ae096c7aa83d1077e42ec7d680870cf60a3a043c25b217600541888087017647f400a89eb25a24d5a043c311002a096c7aa83d1077e42ec109811b1aea0a340cd82bb0712021a05bc6e31ec9021e3dd91e719c9005600a80b702f6021c7aa86eb097e3c042a98aad2092057c6e580d72102)))) (q (q (ReplayFast.packedGroup 6 0x2a45be40c9808a009c50a8a1b015e032412889da81930d644db80451436009c50a80af014a212475d89a30c861c1c0608a1901522412060c6cd052216cc99b8066808b04640608045142e0d6c5bd40c1808a032401387090e0e03044ed8a1502ea18e44db94931396057c1558a188183011406480270e0e0d6c0608b790c72524c584815f05562df2064ca4f06b6268a022c04506c20302022c9a3004e03840228dc71396092450b40c186ba0d6c55986ef1b8e03041ae835b15ea28bc559930d008a092455140c195e20d7450b40bb814a212c40b864d015a08b499680bb142a0d6c1288b7881771c1c05288491d76212c418864d04d208e48e58a7b288e0282054c64d0d9a02b437a884b102e4cb411684070366452453693dd0152364c56d40a98a96238204fc98b13f102365e88673159d00e618d808d007202bc5ad408d9e8a0c6c08286ef0119023e2f38031052a331c066938e811b0d2c0fa4039811a0c6c08281e10636023c1ad86d300721a244e24091844206ca047c0af0a5a2872046c3630636041404782ef0cea0234a0c8ec0811f0c6c1b180af020a1b4c04686f510aa1f041c082ab12fd023633a831b015e18f44d286a50d120d6c1b186d303c24bd2033c68106aa34d418b82bd05820c240dc80671e8a02ea045c02722ee46b453040858c8e0032030cf6f1a4100a6046806124fe0184042808d0e1e165c91d83a10256023c006800f00522d3c4f68b1701162e6a046c0c300c1022e0fc9279257a4eaa044c6c70ce602d2014c00f011e00340458823004e027c05486390112425c01489c306b62c02044c08b0f7a0034047808d163227bc5a893ab03f204aa014c027013e022c43680a90c72208c00680890d164e3484b921506be00a2045c831001a023c046808b010a009c04f85d101221c1c054863901821a2c3299547050225aa060c9ef06b62d42048c027013e1b1c046808b011220e476488d2811f02148d6408d8116003c00682aa8117009c0548089013e022c0ba87688117003c013809f1556022404280a902e646b44e940898b0e1c3c042c0610e1a009c79e8675013e0224a4980a9010a2c3c5c88097171d021605480612926022434086750cda2a745628ac7010a057a044c061004e027c3408675001e419429c820929261d9437090650d0219d43868f3d292615dc54094cd08da122436085e3245624240b1857d0a2613c2042c70d0c72463c04f4081808e0822030c00d010216f401380810cea00340304081880e2e4a030c061013d01ee4988671132901d62c5883880e700041ba4063979601cc6038063047a09a412092ed0d1a16aa039c06300e601d43378c0d01420aaa03ac0a100ea018c340807b235a283a03dc0630d022cdc0398b7322ee300c9bd86890d8e0d6c2c593ed27f101d6436806300e62dcc6c987d7141e3e345f4406380c62ba40398b7329262a1459b803d0d1243dc5e540638482009c6038ae900c6303c67c4063950a01cc5b9815b00c501ce0638241004e301c05086dc80c7028459b405b80b63b245aa405b804e018c5b68aaf16ce016c5b48a4b0c7208bc9568815103e20843c980731692003458282490c321ad413e827b16c60fa421382ef080e1d942ac83dd083901ce013806316da2abc5b3805b16d2156c3fa8563160a03ec039889e80c72d9c557867300b62da47868a4a80b7009c5b3811916da292c366805b155e4f742968b6a80c346b4057405b82322db40138b6700b60176006813b0e8a02ba02dcfe116ca1a0408c8b6d004e2d9c52586431fba212475d86cd0a5a1a945b5868900fa50941da880d16c500fe33e85d728a208e4a328091022500ce37483ef27660db48df8ded128d00be0cb87990b2a071a016d35b036500ae2038aa1101900a6117822d02562a7418b800f16021b5431c834f06a244fc1408b190d164a7c4198837104a1f044aa8267070e467c0dd89c2803f21bc49f944305b500360069493080e2e4c01487d7080e3f84006801f025627945c58cef170d00a60159073292600345c9802b001a003c00f88d9005208b4013809f08ca3c240ff402b804e007ca498029080e003404f88b5001e2364116802b03fe2e4a015d03b001a233c76987b51fc61ba4127401f801a02a4014949328d2007c21291ad0cea364c81d8467080e11942cd809f045a04ac007802b1fa600b4a868a450d46028409a8feb07620d3a016c46718fe0c3c1a788e1065214e4030402ba8d2027c6c98032803f51a40148d93209604fc00f8312805300a46c9948b001a101c0d98b9280530c5c953948b0622003409580a9001e00a4636802b0d7a1bac3748331269222ec12791a31c7e3cd403184ed0ac900ae007800d01520c5c953802918da3e5469f8857291604ac0408115111200ac0169451013e00bc5a981f913e200ce20385a902fd00be00b870f20be19fc3158649036500b6015800d01520c5c953802918da003c7ca88571a7e020408a948b0a56354c1eb870d0cfa19fc235809f024206ca015c00d015200a4007948b24a6352c8d1809f0142161c00b8b5302ea2b22014c311003f51042968882801b007c858800d0439007e00f800d00661ba4014802b065a4ba2015c5d70dd2511c189902509d226b442b88c2805300cc374800d01f200a442b8311005a18fc01591fe805300cc00680f90dd2) (q (ReplayFast.packedGroup 6 0x10ac01e80390087273402181f9128900f600786ef100200f2024c00f0dde00f458588010071010e01c8fdd10aa1f0436689cd16160d6c521810522a23fc4a9c8aa4807b003c0828043007a2512021c00f00522cec377916110a21e441a5810500862c2c521842b00f2012455295392146364c4e6404985e6524413f4043801e041401ec7450071007e0138077007a2de40248029003e254c021805b0a922382021c04b0092010c062801e80ef0124007405390b200a2024c0430ab6009c0219467007a158c0748b7b16de007c2cd80491eb6293c58486390492014c4a9907d029e158ca33859b29ea082c6bf807722cd01f61af8872809300f4021810d16f100f601e8119008500f6013801f1b2601246098a8900962cf4124837d003e2bbca41803d02b60fcc3df87c123461ec479f858706420234357870a8093007c6c9801f0092010c363804b14822a8c1ac8673045e1e842c38f3d02461d72025d49300850126024804300fa161c04491a3145e2bcc025811915e1012e31c804a811301f40448cdf008604642038043003e048c4c0408980fa010c203901d023a29e203ec3630db21b1c03e83590ce6022404a8ecf03ee168c3db8a6c80fb007c021831b145e166c8d18af3207a01f483e80a90c8a18e4014946715e102a651780430096363c05c8af0812b1b1c318407d954624bc0a78ae4808701f404a8043016e0412021c07d0d9a010c05980bb27ba01f4054810a8177010c0598671053201f405288550f82025400f91ad0cfa19fc5bc9483001a1d1c544881d1fe207dc74d40b38092033a021c0b3008601f404a801f016e2df45f98af3235a0d64336867f17b61d1a05bc745003d02ce021801f0b3e02cc8d1807d014a212c40b8051003e082457980470ce61eb2059c01f0b3e51a48d18c148087101c059807d003e02dc60a80bb0086237205bc07d00a202cc05b80a510923aec0608bd4816f01f405b86891d820d7c05d913f07f102ee89f8c14816f007c05b88dd182902de00f88dd07f102ce134807c812b007c6c9801f0b36468c03e800f01fa1fc402393111e7e168c03894d700aa4f0a027c34302020db437480948093364c00f404580ca52b200fc027003e01240598045069203a42b0900c808b007c0249467016e02cc0138045009e02ec5448aef16f21ecc59e8bef05e600f436493f90d1243dc04640bb809e02ec05980cd01aa2dec16d817315650356066804f016e02ec05980d515462cfc788817281ab033402780bb016603542c6893f19be2fc206ac363019a02cc04480cf880e2b3a066c6c7009e02dc0598045149e21bc5208a8b145e0d8c339922f1daa0784546404f816e02ec0598049003e009c06786bf254602345e886c7009e293c520810b17521f3a027c027017602dc02480cf003e1afc95180b317a2033459f8b7b15e2121402740cd804e0124067801f0d7e4a8c5e88b59004e02cc04680b701760334551822502e5033636380b3003e011466f8363125e033446440cf80923d9400f40bb8092276c05d9493139502ee4d180b3136e009c50a8049003e337ca338a16816f524c02440b38166012400f855b0d02158c74180fb0612227c83b80231e2902ce0249467003d0126024807d880e2f5a00fc04900520034007801f14362a3c5bf84c302f601e40fc831918c20984189404f86c6022200fc0b3001e00340148027016e007c50a8b3d16f2263c5f781f900f2152409981870fb24eaa00fc01f008a02cc4bd80b700fa045c014800f12a61a4c4c8800d12860d8c04482ab125d007e05980b700fa003c0068029004e01e400f89db00b62c241db85490266033c3d78b7d0fee1fec40d875f1016060c559814f1d9219ec5b783dd0ab2013c65c401f805202cc05b8079001a007c4e58f11165207e41db85491021007e05980b700fa003c0148363017607e450183b70a9203542c390931dca24fc00f82f302a210fa06ac0450d26286483989f681770d8c01480b3016e01141c187bd102e02ec501880b13ee3b244db40bb808a33cc2d180b3005202ec29c854927ae2ef205dc04506c60e0c3df875b005202cc05b8079030e0614099814f207a2f9205bc00f001a00a401389a31512293c53c886f1482042c0fc83b70a9204cca3a93aa80fb003c0068029004e01143228a15167a2de44c78bef06c607e42a4813300f24f2c1c14049808a02ec05780a504a221543e0804900fa19ec89f835f124a1a247ae840716b101f602480bb015e0294425881700a201f405b8705237614b405040cd8c6a225a05bc0bb015e17ac02880450f72101c046407d809202ec05780a510961fcc1288051008a08b4a3d81b3062e04c47a1807d0f7205342f8892f070a2b6a03ec86f045e24fa024c0bb015e029442a87c1109620c440b800d082a094402885eb0d9a03345308281016e01f4996822d00920c5c24c890d09a6196205bcaf314322a3405b8b7c819b02ec05780a510923aec425883104a20334050888b14322df434091b7080e2fcc1fc8f8c819b215c064c681080e1ab435281b30d36294a05dc027080e2f42034c5b300d24d5a022c045004e03241ad8b7906ba0d84577404581760114064835b16fe0d741b08af4817703241ad8027015e033418881f5114a02ec5be40cd815e02944248ebb00a203241ad835d0e0e0d0c55981490182) (ReplayFast.packedGroup 6 0x13c20389f8809f02b4008858d009e0d743dc807b0ce249e4604404f95ce49e4498403d809606b403f85a1061e06ca00bc681015a3f748cf8ec922ee161c00f81df007a013c3758857233e005c3409177003a03243a587890e7a0d7c1bc85c72a461a247d386a8809f467c056810500ee4d5c7b49574807b00445e4401d815a00443778f3f1fba01c400f801d007a04143f88a3f262220742d181df0af22f9a00ec59b233e3cfc038806110ae007c0568fdd10923aec00886ef0096013c22a8467069e500c1af801d1ebe011c2d185a501ee07dc072404f8096215c00f80ad1fba212475d884b10621b348d6866d00220a1c8a48311062e2074a20813102721ee4027905d01421bdc0364071815a3f744248ebb0b36467c79f819700c604148b8835f06ee3d7c2e385a30d12172479a86aa80db472c4ca40639e3201c2030c15900e1017e0138407002229ba02dc073005100de036801e802300dc3eb8010806f0044076803700c2017c008804b00a20294425881700b608b49968681080e2f0c7f091a3003e161c053913f05222eec1af85570ae605a449240618022101c01b805b00be1b3403087a713a901863668051014a212c40b822d00224cb4203806313fa14b44fd80612375018e3668051014a212c40b822d00224cb42038fe10f960d6c052884b1a7a1b340088061a27e0d7c2ee405f9b26004202dc1570021013e37485070c9218bca2683fc8083551417c804e806f0104008c0ff002100962be801e803b166c55b86b2803701d400f4011802217ac00d801d09b2007c01b80ad020a3cfc05293b11096205c3d6802517862b2cae88a68806f1d1400d401d8036166c8d18080803702bc052884b102e01442f5801b0dd600747aa87ad204a215c41a8650803b007400f80af014a212c3f980110bd61b1420380631072027c2378ae119c60dc200ec01b015e542c6fb85cf031200747a280af014a212c3b6881700a217ac0d9822d0bea1c1423784a106e2027c09980d0803b15a401b401b8036007401b80498b42012a01bc4c10b2e02bc2f581b3045a012437480a51096205c028804b01421434934401d803617ac025801d14c21684048401b880e00dc33980af00a206cc11680a51096205c8dd80110d8a006c41c852d166900de0578051002217ac49686b9006e24a44d88723159900de237926a805f12f428486db021215b2012c5890e8d006e40b932d0bd64ec455e8304802302dc052884b102e014401287090e0e215c008839305ae041c2a5901f076a00dc4ef801b005e0c5c116932d2036023c33c84a311423ba2017c84b0fe600ba01bc707016e0144052884b0e1200941c98107076a407c4248ebb10621fcc7e991cb045a406c18b8f1f026236a400f401b8e0e02dc02880a510961c240128393020e0ed480f854b0fe6205c374801b062e00be0988da900f1006e38385eb045a115481d932d0bea406c2e7879710f5004605b80a51096205c02880250e0e17ac00d8313062e08b422a903b1fa617d405085cf0dd21b0c00884d1016200ba008c0b70e0e08b47e980a1014a212c40b80510bf60ed40258403006e08240088034806f02dc383822d00963f4c34a80a0806b155c225401b90ae02dc012813f027202e41878035006e02647fe832b0036385c02f85e50ea9006e05b80b901320cac09c8025061e04fc42b80a510961fcc38486ef00c20824448801b1282016c00f4099804a02dc09880a510961fcc02587090dde0d448b881bb036a007c35980611b52016e02d835903be2b62030cddd126d00d642b804b0bd600d4030834f08fe3cfc6f68209002228b40238229116e21e49544061813200d442b804b0bd60c9c35882091e7e004429c8047145a01841ff8fc4817304fc05b87070bd60c4411682430446087c7e980a10dd2504c3ce93cf0a4618ba05bc5eb0dde04ec057834b11aa0c4418995fb20760164121822301ad0096366804b0b421c1c2f585970aba007405c80b70dea4b04abe884b076a00940d940b9a34602b200ec04b0aba16840a5801d24ce090c0d940b78096168438385eb00421bd44258817021e06cc7218a60816702bc01c8b0a81530d7c9b7856e814f44fc0e89178812f101c60c408d8982163c0078fe90aba336c0468ba31f55023606e80e2811304cc93c853f2781020e2038bdc80f33d1400f40778b7e170c05f935680c7162c2c489f280c3091c22580288047158c01480232142087202ec05d023201dc02e9493160e29340308b75004e1c1c03180cb02bd01860308ab100f22dd4526805d004e524c08c8b71160e025c031407980ee1d14826407780ba01dc08c806280ef293403b802716e2174431c8083156219cc03c40839d922d5a030c06100b901e617f8a4c80ef2d5c33f914280bb01745bb4061a9260aaa02ec95100ba3cfc5ab405d93b2017402d86cd26ca007c7a28b5680bb0174025c00d009501762d08b568023011c008840304de020c03b40118a720b7402380110d82168c29086eb014a212475d931d08921a241af9453068201843554011808e004403c83fb08064aa402386eb0a7217a402e82271de2172c2d18527014d01e602380110dd614e402892910a664aa42d1832d00f21f6c316407980ba3bbc03bd2d118bd017601080230bd1012e013805d007901269fe9098807b012400781050dde))) (q (ReplayFast.packedGroup 6 0x1914014408d887200a200fc57f003d01fe2c1801e80f316c400f40758b5e007a037c197003d01b6266801e80d7163c00f4069898e007a031c6fb00d5017e2ae814a80a3028c07e401d80ea2b0a00dc265016d0066203806300a20204057805f249200742c3801b016e023c00c814f011a01ec1a581f906c6361408f8d6c8037130400694130035014603b8407015e017c3eb8071004e018c01e84c124920074069808d00de024c05b8507069601440b3803b295a0bcc0a78e4312d63602031c01d00be018c2b4801f0b1602647db4063803a1b9c02f8f55097e31dc2a89263015e0f6c92485df2532325a00ec05f080e02bc4b2802700c60c8c20380af00be3a6c0fb808b0106492405984d3006600743ea807a80c702cc041858700c61a2c033d1a30025018e01480b3080e1b5419187050116020428a8061845e013a02fc407013d0156017913e808b0ed48128aa124023eb47f3402f9d0600bc1bc830906c20112017c30910ae22c434080eb0612215c0798ec906be004c017868100be02cc01380550105017e34d86a480ab06fc34586d5045a30f41408066805f009c04186a50d3602cc016c639009d007601c85a1009d004e00e87d70025007602a802f0a7201fc00985a1005a01a4006801d00c221d497b402f80fe018c0528013005a1684017805f0a5e03d2031c0130aba154402f807f005f009c04186c700520284052806d005a01a402a835900f21b5c2c580750b4a216c9c287ff2056201c1b2802e8027004c00f8063017e3d1404d406380c6015405fc01301773f8400f406380c600b4052806900da3e343de802d00d200741798387016d029679f807e8027004c0528027014102960168069002601541ac80630b121b2400e87a1045e009c04140138026101c05c401380c61624364802d00d2364c03680a50e161dbc009835f205a02a60fc80b6802701b4016806906a2062405b801301a1025e2d280a92709004600880968107004404140b9802205f205bc01102f5004e00880128167004412040b180222342057c011145102b6008836e814f00441f340a580220e5a050c01115f5027e0088b30813b004460c409b802250aa04cc011115102460088bc4811f0044592408b80222b5a040c011179d01fe0088be280f700445b04077802226aa039c01113fd01c600889be80db0044512406980222e12031c01117fd01860088b4480bf0044608405580222bfa028c01113c5013e0088a7480970044576404980222a1a023c011146d010e0088a56807b0044509403b8022274201cc01114fd00d60088a08805b0d840088027010600b4106859b024100ce0078597011a15748db8e9b054a298471d816302ee4624188402d8022003c01685a117c500b6008802701062a6457f824b13ba0274120809717fe2894007817b134209946088be30aae313c2cc8c1d1c7632d200ec0111531005e260801e802300443a280168023101c01c8033003a09a400b867503660294428882700a2012c01680111fc21f5c42b80a1227e0a441b381f511221b3c19583290d82173c82782bf006a2e0400b804b007201440528851104e101c33a80331fc2215c01680a105221b3c13481f5227e0cac19483670d82173c3eb801d1122413c0d982bf006a45e40c4835f0022007c3a5884b1012212401d857108a63e7c33340358aae00d4299916b0cc900ee6da8be6806b0ffc01a4039804e017c008803b0c7a00f401c8043016500f60199247007a017c01d8d3710923aec31e8017006600440248047139a0924034404982aa005a023c0330076017c366801f008e092469b88491d7618f40348016808f004451a8b2a807700cc00b867b005a1b340088a1d22ee46dc00f8bf726ca264a019c04b002e41cc0d98675011601bc16a8054805b14b400b401d851208ec0d94017804e005a00dc55d0e81005e0568011003a005c01680330036229c50f8cf71fba1ee4425884910623aec01d84c10716287402481b30f6a1ba4046810480770044024825c8037006c019802d002e02b43dc80492761006e016801b097e005c00e85870b16007c02381b329be154401d4047809200b200dc04b006600b400b801d0b4206cc81d80470036046a023c011015a16849d8825d0f71006e0568047002e00b42d0801d0366006c2d181ed1cb61ed49ff86cb1c861bcc1a7884906be3d8200dc017003a00b42d081b320764ec4023803300be013c052884b00361ed49ff8c7b1c86412c23680df1dde46fc1a78d3f06561574a6d401b8d8a006a027c017003a00b42d081b3020a013c63d84e4809f041404d8017003a00b42d081b3207602342384033805a005c00e80110bda215c02585a10366018c347808d1cb500b600e80ad002200cc030804b1fba212c42488311d76013c50f91cb143a101c40694cd0059013e0568011003a005c0278fdd10923aec42588310d9a00cc030804b1b660d7457c91cb15ee313c00f93651261013e00e8061006602b400887b9009e1eca030c0170066007467b8b1f015a3f7442587f3002201ec2a58ce3003e013e56f804a8067005c00e8011009e00cc3288060806717b4019810080c3011c056926b002201843d9404f803a005c0568047002205ac37988490ffa013c4be8db3163e2f9c59583470f72007c030cf45046d013e0568011008e05ac379884b0fe6) (q (ReplayFast.packedGroup 6 0x477380038002001c2d58313254e001c00085ab000600240118e6c801300042d58009004600042d580031945002600085ab0006026404d8e68800f40f400040038002030c000923b00020c441898059001e00343b2885700061b8420884dd01be1d0c0328170800743cc22e8661284203bc3208cec8003009c00f801d0026002c04186c7000e0064056800906be000425e85a526de49d2000c407000600040404009803a001c05680190026002c008840701061b1c0018001270a00240254013880e001c009400b880e001c005801380260272005c0070026007c00180170022005420380830d8e001c00c80ad0e161f0492f8e9b0262002c0fb835f00363fc4027401b802a000c74d81f7000e02b404186c700321c2c3b7807126de06c200ac0030b2e101c00380010026007c00694ad2346537481d845500561d5c01b80f1254e0c3c20580528023001c203807a8017022c003807b0013027400c80830d8e02d403b8019010602a404a40078006014442b801d0011000e0018027002a0d84010900c8007002c008801506c2001c00a80b7004a101c001801b0101009600a8343080e023a00dc53f12020d1a008c01506c2004200ac013080e01ec0128021015a00640138ea30036020c00a808a8037008403b8039004a010c02383590022006c0244025880e0074013809c8047008c04c8029194d008e0508cac803b0d84009c0bb080e364c01880250046015400980830d8e19bc6c9801900e6007405986e91086206c42d8807005e0d3c1469435001a025c022880d0101009601280550026008c3b28407006600bc1a78281010619bc3638d930032216c1fa804f100e1a2c04b80b3010252843eb80a7005900ce2038d93006301ec1ad8072805b024c6ad4025805e0d443448055002600bc01180831b26006401295af006204b40928129069e0a041fa802d15360c4c76880b2804b036c0778024805b0c5c058822d0c7229f2012c1890d12008c0418055002600bc6c98019123e56bc350802527220a04203807b11f201ca012c689295a364c0198055002600bca1a8023010600641a7823b05020dcc1fa8fdb00ba0d6c01e402390ae462c017886506a20034092823e802300840084015845e1e82008c8570046004401f86950ef600340078192802302cc0008027080e00440418ea300320094421881b0ba200b400a402581160d7403940238002004c01384070172020c7518035004a02cc36a8022806b004c04185d30032003c05380ad1e2e024c027402b9e3200cc48495ae80471a2c2e9801900560d7c1a7828112324a7c01188330c72206400a402b80324854434886d0046205c31c8014804b1b9c000802a802b17d4030808a800315440128555004e020c00080931eae013a000c0250aaa00547aa800f06960002019c0311e36088469a95ae804b191c019802500660054043831708aa3fb2019c5550aa63d2c043803510ae00cc05640238046011a01ac5550aa63d2c0438015006a08b442b8033295900d62aa85531e96006404180b30ba21684043809d11ce3d52012c553002a12fc24d402386ba01da00ac0850dd6005425f8023028a009484c954501060054006825b097e1bac0118145004a02b436384bf002a1bac011800d04b6051409e80250032168404e885b1d7620bc42b844d112a02cc8e58012804b4264a4540238dd6005425f800d00ae13da010d1ad0cfa007e79f87450106364c1048539003e01bc2cd885706a20d54a0782e50042512c09b81c5173e01e42e2401f8106364c10485390026007c33986c70f8e215c03d8359009e08bc3d0858901223d2422b8143292e017c2709149010253b41a5821f076a1b5c2d286bf1f4648041af8724803f364c203808a800f01040118027001e007c2038006803f01ac00f402390ae003c18f8008800f215c00380b7004a006401d803d006a053c035800324a2008c29f87fb0b461d7c0c04025810601ac387820d00de23140e283550412333c99d82951b7601b403f4023897214fc0a7807300de01f41a8400780d6019c0208006803f01d495d4007880e19340d0801900d61c3c33680b70006001c047800f10ae0024048801f0102022425c853f03561f4a00fc06b00ea01a42ab8025193e007a003c08f0c9a008c0d0806b0006003c45680070592013403485570de20092026c003034222b4003806b10ae002432c940f1f0601344d089b9061e0b2405b8081029e172467e8cfb183e07dc13980890071008e0d080b70b4601d442b8009010249340484009801e191c01940038006003c08680090017101c0484009801e043405b81330012101c03940098262546498880091faa495c3e3800b01560572005c1312a32364c106859b03864c4420380bd01be14e40f6802711c201bc041855921f500263e3853924ae184418580271b265464203800b246602f447080230105000e051813124c602dc001800f1cf6157474d925f0ff2083c26296a30536095a001c131001e3a6c0b6838f0d5500067398319195a023404f8e751cda154426e8001127a016a000c001195a00240018e6d0143027c739400980123744050875309de02dc0bc8d54801339dc73885c301421d4c27184ef016e00946aa856b02de36b40048d8e814315941b586fe80531084014409f884600a204dc43b0051026621480288127) (ReplayFast.packedGroup 2 0x2000c00286ad02c2000c0058003001a002407d40058e1a003c0088005000e00240074005993a0012003c013000d000608c80008027018c0004011a9ea0002007d3630001003683280008017158c00040098002156c44f400580123bc40889043000900260638000800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39409 : (runProg 6 (evenMask 217) (s39409,get4 s39409 0) p39409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h38 h63 h64 h76 h84 h90 h93 h94 h104 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z783 u48 48),Z5012,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1797,Z5790,Z1797,Z1797⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7528 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z166,(R (R Z3979 u76 76) u84 84),Z166,Z166⟩,⟨Z1023,(R Z5157 u84 84),Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R Z6808 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7798 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4741 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),Z5431,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2196,Z6918,Z2196,Z2196⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R Z569 u28 28),(R Z4864 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5638,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2345 u125 125),(R Z7238 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z5047,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,Z6715,Z1824,Z1824⟩,⟨Z2656,(R (R Z7592 u28 28) u104 104),Z2656,Z2656⟩⟩,⟨⟨Z247,Z4074,Z247,Z247⟩,⟨Z1088,Z5212,Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z6840 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2877 u127 127),Z7831,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4764 u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),(R Z5458 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2228,(R Z7017 u104 104),Z2228,Z2228⟩,Z3328⟩,⟨⟨Z652,(R Z4911 u84 84),Z652,Z652⟩,⟨(R u1 Z1672 1),Z5672,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),(R Z7288 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z910 90),(R Z5094 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1846,Z6745,Z1846,Z1846⟩,⟨Z2680,(R (R Z7650 u28 28) u116 116),Z2680,Z2680⟩⟩,⟨⟨Z298,Z4214,Z298,Z298⟩,⟨(R Z1127 u94 94),Z5249,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6864 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z484,(R Z4804 u76 76),Z484,Z484⟩,⟨(R Z1393 u89 89),Z5484,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2250,(R Z7080 u116 116),Z2250,Z2250⟩,Z3385⟩,⟨⟨Z693,Z4953,Z693,Z693⟩,⟨Z1741,(R Z5712 u38 38),Z1741,Z1741⟩,⟨(R u112 Z2487 112),Z7419,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3619⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨(R Z967 u84 84),(R Z5132 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R Z6783 u28 28),Z1899,Z1899⟩,⟨Z2764,(R Z7741 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),Z4506,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z5273,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2162,Z6888,Z2162,Z2162⟩,(R u121 Z3046 121)⟩,⟨⟨Z538,(R Z4840 u76 76),Z538,Z538⟩,⟨Z1558,(R Z5606 u38 38),Z1558,Z1558⟩,⟨Z2282,(R Z7156 u116 116),Z2282,Z2282⟩,Z3441⟩,⟨⟨(R u71 Z733 71),Z4987,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1761,(R Z5745 u38 38),Z1761,Z1761⟩,⟨(R u121 Z2547 121),(R Z7477 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,Z5019,Z798,Z798⟩,⟨Z1808,Z5803,Z1808,Z1808⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7547 u104 104),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4006 u38 38) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1049 u29 29),(R Z5166 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1976 u104 104),Z6814,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2825,(R Z7808 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),(R Z4746 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),Z5435,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2210,Z6933,Z2210,Z2210⟩,(R u62 Z3193 62)⟩,⟨⟨Z599,(R Z4871 u76 76),Z599,Z599⟩,⟨Z1637,(R Z5654 u38 38),Z1637,Z1637⟩,⟨(R u62 Z2354 62),(R Z7250 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3795,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z5061 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z6724,Z1828,Z1828⟩,⟨(R Z2660 u116 116),(R Z7596 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z271 u38 38),Z4116,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1103,Z5218,Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z6844 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z7846 u104 104) u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4773 u38 38) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5465,Z1373,Z1373⟩,⟨Z2234,Z7042,Z2234,Z2234⟩,Z3352⟩,⟨⟨Z663,(R Z4917 u84 84),Z663,Z663⟩,⟨(R u65 Z1695 65),Z5681,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2418 63),Z7300,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R (R Z5116 u38 38) u84 84),Z926,Z926⟩,⟨(R (R Z1865 u104 104) u116 116),Z6753,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2689 u56 56),(R Z7693 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),Z4330,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),Z5256,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z6868,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z493,(R Z4811 u76 76),Z493,Z493⟩,⟨(R u90 Z1433 90),Z5588,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2257,Z7104,Z2257,Z2257⟩,Z3412⟩,⟨⟨(R Z704 u94 94),Z4957,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1749,(R Z5719 u38 38),Z1749,Z1749⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z7445 u28 28),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R (R Z5138 u38 38) u84 84),Z973,Z973⟩,⟨Z1914,Z6790,Z1914,Z1914⟩,⟨(R Z2770 u125 125),(R (R Z7749 u28 28) u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4546 u38 38),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),Z5280,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z6892,Z2171,Z2171⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z544 u76 76),(R Z4847 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u63 Z1572 63),Z5612,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2297,Z7175,Z2297,Z2297⟩,Z3447⟩,⟨⟨(R u71 Z742 71),Z4993,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z5756,Z1765,Z1765⟩,⟨Z2556,Z7490,Z2556,Z2556⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z805 u76 76),Z5025,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1816,Z5812,Z1816,Z1816⟩,⟨Z2623,(R Z7578 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1058 93),(R Z5178 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1986 7),(R Z6819 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2843 63),(R Z7818 u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4753 u76 76) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5444,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2219,(R Z6961 u28 28),Z2219,Z2219⟩,(R u63 Z3231 63)⟩,⟨⟨(R u93 Z628 93),(R Z4879 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1653 u94 94),(R Z5659 u38 38),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2380 126),(R Z7256 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u26 26),(R Z5067 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1832,Z6733,Z1832,Z1832⟩,⟨(R Z2664 u116 116),(R Z7613 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z288,(R (R Z4146 u38 38) u84 84),Z288,Z288⟩,⟨Z1112,Z5238,Z1112,Z1112⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6849,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,(R u57 Z2939 57)⟩,⟨⟨Z440,(R Z4778 u76 76),Z440,Z440⟩,⟨Z1377,Z5471,Z1377,Z1377⟩,⟨Z2238,Z7054,Z2238,Z2238⟩,Z3359⟩,⟨⟨Z675,(R Z4926 u38 38),Z675,Z675⟩,⟨(R u65 Z1703 65),Z5694,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2429 112),(R Z7381 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z940,(R Z5121 u84 84),Z940,Z940⟩,⟨(R (R Z1870 u104 104) u116 116),Z6760,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2740 u61 61),Z7708,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4456,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5262 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,(R (R Z6876 u104 104) u116 116),Z2131,Z2131⟩,(R u57 Z3021 57)⟩,⟨⟨Z512,(R Z4829 u76 76),Z512,Z512⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5594,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u112 Z2269 112),(R Z7126 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3424⟩,⟨⟨(R u7 Z713 7),Z4964,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,(R Z5726 u38 38),Z1753,Z1753⟩,⟨(R u57 Z2509 57),(R (R Z7451 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3884,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R (R Z5143 u38 38) u84 84),Z980,Z980⟩,⟨Z1922,(R Z6796 u28 28),Z1922,Z1922⟩,⟨(R u62 Z2781 62),(R (R Z7757 u28 28) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4590,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1183,Z5287,Z1183,Z1183⟩,⟨Z2180,(R Z6896 u104 104),Z2180,Z2180⟩,Z3079⟩,⟨⟨Z550,(R (R Z4853 u38 38) u76 76),Z550,Z550⟩,⟨(R u93 Z1582 93),Z5619,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2320 u61 61),Z7198,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3469⟩,⟨⟨(R u71 Z749 71),Z5000,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,Z5763,Z1787,Z1787⟩,⟨Z2579,Z7498,Z2579,Z2579⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z5032,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z5858,Z1820,Z1820⟩,⟨Z2637,(R Z7588 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4034 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5188 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6832,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2855 120),(R Z7824 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z387,(R (R Z4758 u76 76) u84 84),Z387,Z387⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5450,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2223,Z6978,Z2223,Z2223⟩,Z3318⟩,⟨⟨(R u93 Z637 93),(R Z4899 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5666,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7273 u104 104),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3521⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,⟨(R u90 Z899 90),(R Z5089 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1836,Z6740,Z1836,Z1836⟩,⟨Z2670,(R Z7630 u116 116),Z2670,Z2670⟩⟩,⟨⟨Z294,(R Z4170 u84 84),Z294,Z294⟩,⟨Z1121,Z5243,Z1121,Z1121⟩,⟨(R u57 Z2086 57),Z6859,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u90 Z472 90),(R Z4800 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1388 u89 89),Z5477,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2242,Z7069,Z2242,Z2242⟩,Z3376⟩,⟨⟨Z683,Z4931,Z683,Z683⟩,⟨(R Z1734 u38 38),Z5703,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2438,(R Z7409 u116 116),Z2438,Z2438⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R (R Z5127 u38 38) u84 84),Z958,Z958⟩,⟨(R Z1894 u38 38),Z6772,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2755,(R Z7728 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z319 71),Z4478,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5268,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2157,Z6884,Z2157,Z2157⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z518,(R Z4834 u76 76),Z518,Z518⟩,⟨(R u62 Z1515 62),(R Z5600 u38 38),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u112 Z2274 112),Z7145,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3430⟩,⟨⟨(R u7 Z720 7),Z4982,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R Z5738 u38 38),Z1757,Z1757⟩,⟨(R u121 Z2538 121),Z7465,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3658⟩⟩,⟨⟨⟨Z161,Z3915,Z161,Z161⟩,⟨Z989,(R Z5149 u84 84),Z989,Z989⟩,⟨Z1960,(R Z6804 u116 116),Z1960,Z1960⟩,⟨(R u126 Z2806 126),(R (R Z7768 u28 28) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4736 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u56 56),Z5299,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2187 u122 122),Z6900,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z557,(R Z4859 u76 76),Z557,Z557⟩,⟨(R u93 Z1591 93),Z5626,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2334,(R Z7217 u28 28),Z2334,Z2334⟩,Z3475⟩,⟨⟨Z770,(R Z5006 u38 38),Z770,Z770⟩,⟨Z1791,Z5775,Z1791,Z1791⟩,⟨Z2585,(R Z7512 u28 28),Z2585,Z2585⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,Z5013,Z787,Z787⟩,⟨Z1799,Z5791,Z1799,Z1799⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z7529 u28 28) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z180,(R Z3982 u76 76),Z180,Z180⟩,⟨(R Z1044 u29 29),(R Z5159 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1973 u104 104),Z6810,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2815 126),Z7799,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4742 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1217 120),(R Z5432 u38 38),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2198,Z6919,Z2198,Z2198⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z570 u28 28),(R Z4866 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5639,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2346 u125 125),Z7244,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z5049,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z6716,Z1825,Z1825⟩,⟨Z2657,(R Z7593 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z268,Z4081,Z268,Z268⟩,⟨Z1098,Z5214,Z1098,Z1098⟩,⟨(R u71 Z2018 71),(R Z6841 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2908 120),(R Z7834 u104 104),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4769 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5460 u38 38),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2230,(R Z7020 u116 116),Z2230,Z2230⟩,Z3337⟩,⟨⟨Z653,(R Z4913 u84 84),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5674,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,(R Z7292 u116 116),Z2401,Z2401⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u84 84),(R Z5096 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1848,(R Z6746 u116 116),Z1848,Z1848⟩,⟨Z2681,(R Z7668 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z304 7),Z4218,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),Z5252,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2117 121),Z6865,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u90 Z485 90),(R Z4805 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1421 90),Z5495,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2251,Z7096,Z2251,Z2251⟩,Z3386⟩,⟨⟨(R Z701 u94 94),Z4954,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1743,(R Z5713 u38 38),Z1743,Z1743⟩,⟨(R u112 Z2493 112),(R Z7421 u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R Z5133 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1900,Z6784,Z1900,Z1900⟩,⟨(R Z2766 u125 125),(R (R Z7743 u28 28) u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4514 u38 38),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,Z6889,Z2164,Z2164⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z540 u76 76),(R Z4841 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1560 63),Z5608,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u112 Z2285 112),(R (R Z7165 u104 104) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3443⟩,⟨⟨(R u71 Z736 71),Z4989,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,(R Z5748 u38 38),Z1762,Z1762⟩,⟨(R u121 Z2548 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u112 Z799 112),Z5021,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1813,Z5805,Z1813,Z1813⟩,⟨Z2613,(R Z7562 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4010 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1051 93),(R Z5167 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,Z6815,Z1977,Z1977⟩,⟨(R u63 Z2836 63),(R Z7809 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4747 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1228 120),Z5437,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2212,Z6939,Z2212,Z2212⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R Z620 u29 29),(R Z4872 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1638,(R Z5655 u38 38),Z1638,Z1638⟩,⟨(R u62 Z2358 62),(R Z7253 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z859 u89 89),(R (R Z5062 u38 38) u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1829,(R Z6729 u116 116),Z1829,Z1829⟩,⟨(R Z2661 u116 116),Z7605,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z284,(R Z4131 u84 84),Z284,Z284⟩,⟨Z1105,Z5235,Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z6845 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z7852 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4774 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,Z5467,Z1374,Z1374⟩,⟨Z2235,(R Z7043 u28 28),Z2235,Z2235⟩,Z3353⟩,⟨⟨Z666,(R Z4919 u84 84),Z666,Z666⟩,⟨(R u65 Z1698 65),Z5683,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2420 63),(R Z7322 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,(R Z5117 u84 84),Z928,Z928⟩,⟨(R Z1866 u104 104),(R Z6754 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2691 u56 56),(R (R Z7695 u28 28) u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z310 7),Z4338,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R Z5258 u38 38),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R Z6872 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3018⟩,⟨⟨Z499,(R Z4826 u76 76),Z499,Z499⟩,⟨(R (R Z1445 u76 76) u84 84),Z5589,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2258,(R Z7105 u116 116),Z2258,Z2258⟩,Z3413⟩,⟨⟨Z705,Z4958,Z705,Z705⟩,⟨Z1750,(R Z5720 u38 38),Z1750,Z1750⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z7446 u28 28),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R (R Z5139 u38 38) u84 84),Z974,Z974⟩,⟨Z1919,(R Z6791 u116 116),Z1919,Z1919⟩,⟨(R Z2771 u125 125),(R Z7750 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4554,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),Z5281,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,Z6893,Z2173,Z2173⟩,(R u121 Z3060 121)⟩,⟨⟨Z545,(R (R Z4849 u38 38) u76 76),Z545,Z545⟩,⟨(R Z1574 u29 29),Z5613,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2310,Z7189,Z2310,Z2310⟩,Z3449⟩,⟨⟨(R u71 Z745 71),Z4996,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1767,Z5757,Z1767,Z1767⟩,⟨Z2560,(R Z7491 u28 28),Z2560,Z2560⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z5027,Z811,Z811⟩,⟨Z1817,Z5823,Z1817,Z1817⟩,⟨Z2632,Z7581,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4027 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5179 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1987 7),Z6822,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2848 u56 56),Z7820,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4755 u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5445,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2220,Z6963,Z2220,Z2220⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z629,(R Z4889 u76 76),Z629,Z629⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5661 u38 38),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2382 126),Z7265,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,(R Z5068 u84 84),Z887,Z887⟩,⟨Z1833,Z6735,Z1833,Z1833⟩,⟨Z2665,Z7614,Z2665,Z2665⟩⟩,⟨⟨Z289,(R Z4154 u84 84),Z289,Z289⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨(R (R Z2055 u48 48) u56 56),Z6852,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u57 Z2941 57)⟩,⟨⟨Z453,(R Z4779 u76 76),Z453,Z453⟩,⟨Z1384,Z5473,Z1384,Z1384⟩,⟨Z2239,Z7055,Z2239,Z2239⟩,Z3372⟩,⟨⟨Z678,Z4927,Z678,Z678⟩,⟨(R u65 Z1704 65),Z5696,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2431 112),Z7398,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R Z5122 u84 84),Z941,Z941⟩,⟨Z1871,(R Z6762 u116 116),Z1871,Z1871⟩,⟨(R Z2741 u61 61),(R Z7713 u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4470 u38 38),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5263 u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z6879 u116 116),Z2136,Z2136⟩,(R u57 Z3022 57)⟩,⟨⟨Z514,(R Z4830 u76 76),Z514,Z514⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5596,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2270,(R Z7133 u28 28),Z2270,Z2270⟩,Z3425⟩,⟨⟨(R u7 Z714 7),Z4979,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R Z5727 u38 38),Z1754,Z1754⟩,⟨(R u57 Z2512 57),(R Z7452 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z982,(R (R Z5144 u38 38) u84 84),Z982,Z982⟩,⟨Z1923,Z6799,Z1923,Z1923⟩,⟨(R u62 Z2790 62),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4614,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,Z5288,Z1193,Z1193⟩,⟨(R Z2183 u122 122),Z6897,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3092 u64 64)⟩,⟨⟨Z551,(R (R Z4854 u38 38) u76 76),Z551,Z551⟩,⟨Z1584,Z5620,Z1584,Z1584⟩,⟨Z2323,(R Z7200 u116 116),Z2323,Z2323⟩,Z3470⟩,⟨⟨(R u71 Z751 71),(R Z5002 u38 38),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z5764,Z1788,Z1788⟩,⟨Z2581,(R Z7499 u116 116),Z2581,Z2581⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z5034,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1821,Z6029,Z1821,Z1821⟩,⟨Z2651,(R Z7589 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4035 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5209,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6835,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2857 120),(R (R Z7825 u104 104) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4759 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5454 u38 38),Z1341,Z1341⟩,⟨Z2224,Z6988,Z2224,Z2224⟩,Z3321⟩,⟨⟨(R u93 Z641 93),(R Z4904 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1659,Z5667,Z1659,Z1659⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7276 u116 116),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z907 90),(R Z5090 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1837,Z6741,Z1837,Z1837⟩,⟨Z2674,(R Z7632 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z295,Z4206,Z295,Z295⟩,⟨(R Z1123 u94 94),Z5245,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),Z6860,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z473,(R Z4801 u76 76),Z473,Z473⟩,⟨(R Z1389 u89 89),Z5479,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2244,(R Z7072 u28 28),Z2244,Z2244⟩,Z3380⟩,⟨⟨Z685,Z4932,Z685,Z685⟩,⟨(R Z1735 u38 38),(R Z5708 u38 38),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2453 u127 127),Z7412,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R Z5128 u84 84),Z961,Z961⟩,⟨(R Z1895 u38 38),Z6779,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2757,(R Z7733 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),Z4482,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z5269,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,Z6885,Z2159,Z2159⟩,(R u57 Z3032 57)⟩,⟨⟨Z519,(R Z4836 u76 76),Z519,Z519⟩,⟨(R u62 Z1516 62),(R Z5602 u38 38),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2276,Z7148,Z2276,Z2276⟩,Z3434⟩,⟨⟨(R u7 Z722 7),Z4983,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,(R Z5739 u38 38),Z1758,Z1758⟩,⟨(R u121 Z2541 121),(R Z7466 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩⟩,⟨⟨⟨Z162,Z3939,Z162,Z162⟩,⟨(R Z992 u28 28),(R Z5151 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1968,Z6805,Z1968,Z1968⟩,⟨(R u126 Z2807 126),(R Z7777 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4738 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u56 56),Z5301,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2188 u122 122),Z6903,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3107⟩,⟨⟨Z559,(R Z4860 u76 76),Z559,Z559⟩,⟨(R Z1604 u127 127),Z5627,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2336,Z7220,Z2336,Z2336⟩,Z3489⟩,⟨⟨Z779,(R Z5007 u38 38),Z779,Z779⟩,⟨Z1793,Z5777,Z1793,Z1793⟩,⟨Z2586,Z7515,Z2586,Z2586⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3725,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z788 112),Z5015,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1803,Z5792,Z1803,Z1803⟩,⟨(R (R Z2610 u116 116) u122 122),Z7539,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3990 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1046,(R Z5160 u84 84),Z1046,Z1046⟩,⟨(R Z1974 u104 104),Z6811,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2816 126),Z7800,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4743 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z5433,Z1222,Z1222⟩,⟨Z2207,Z6925,Z2207,Z2207⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z571 u28 28),(R Z4868 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5648,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2347 u125 125),(R Z7248 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z5052,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,Z6718,Z1826,Z1826⟩,⟨Z2658,(R Z7594 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z269 u38 38),Z4083,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1101,Z5216,Z1101,Z1101⟩,⟨(R u71 Z2019 71),(R Z6842 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R Z7835 u104 104) u116 116),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4771 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1366 u28 28),(R Z5462 u38 38),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2232,Z7038,Z2232,Z2232⟩,Z3341⟩,⟨⟨Z654,(R Z4915 u84 84),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5676,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2413 63),Z7293,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z5098 u84 84),Z917,Z917⟩,⟨Z1853,Z6749,Z1853,Z1853⟩,⟨Z2682,(R Z7688 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z305 7),Z4322,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,Z5253,Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z6866,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u90 Z486 90),(R Z4807 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u90 Z1424 90),Z5504,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2252,(R Z7097 u28 28),Z2252,Z2252⟩,Z3388⟩,⟨⟨(R Z702 u94 94),(R Z4955 u38 38),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,(R Z5715 u38 38),Z1744,Z1744⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z7442 u116 116),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z5134 u84 84),Z969,Z969⟩,⟨Z1902,Z6786,Z1902,Z1902⟩,⟨(R Z2767 u125 125),(R Z7744 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4530 u38 38),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),Z5277,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z6890,Z2166,Z2166⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z541 u76 76),(R Z4843 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u63 Z1562 63),Z5609,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2292 u76 76),(R Z7168 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3445⟩,⟨⟨(R u71 Z739 71),(R Z4991 u38 38),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,Z5753,Z1763,Z1763⟩,⟨(R u121 Z2550 121),(R Z7484 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 Z800 112),Z5023,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1814,Z5807,Z1814,Z1814⟩,⟨Z2619,(R Z7566 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4014 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1054 93),(R Z5168 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1981 7),(R Z6816 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2839 63),(R (R Z7810 u104 104) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4749 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1229 u84 84),Z5439,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2216,(R Z6944 u116 116),Z2216,Z2216⟩,(R u126 Z3207 126)⟩,⟨⟨Z621,(R Z4874 u76 76),Z621,Z621⟩,⟨Z1640,(R Z5657 u38 38),Z1640,Z1640⟩,⟨(R u62 Z2367 62),(R Z7254 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z5063 u84 84),Z864,Z864⟩,⟨Z1830,Z6731,Z1830,Z1830⟩,⟨(R Z2662 u116 116),(R Z7607 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z285,(R Z4142 u84 84),Z285,Z285⟩,⟨Z1108,(R Z5236 u38 38),Z1108,Z1108⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z6846 u28 28) u116 116),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z4775 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z5468,Z1375,Z1375⟩,⟨Z2236,Z7049,Z2236,Z2236⟩,Z3355⟩,⟨⟨Z667,Z4922,Z667,Z667⟩,⟨(R u65 Z1700 65),Z5685,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2423 u48 48),(R (R Z7360 u28 28) u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,(R Z5118 u84 84),Z935,Z935⟩,⟨(R (R Z1867 u104 104) u116 116),Z6755,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2719,Z7698,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z312 7),Z4356,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),(R Z5259 u38 38),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z6874 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z500,(R (R Z4827 u38 38) u76 76),Z500,Z500⟩,⟨(R u93 Z1487 93),Z5592,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2262,(R Z7116 u116 116),Z2262,Z2262⟩,Z3415⟩,⟨⟨(R u7 Z707 7),Z4960,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,(R Z5721 u38 38),Z1751,Z1751⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),(R Z7449 u28 28),(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z5140 u38 38) u84 84),Z976,Z976⟩,⟨Z1920,Z6793,Z1920,Z1920⟩,⟨Z2772,(R (R Z7752 u28 28) u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z330 71),Z4566,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),Z5283,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2175,Z6894,Z2175,Z2175⟩,(R Z3069 u127 127)⟩,⟨⟨Z547,(R (R Z4850 u38 38) u76 76),Z547,Z547⟩,⟨(R u93 Z1580 93),Z5615,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2316 u61 61),(R Z7192 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3452⟩,⟨⟨(R u71 Z746 71),Z4997,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,Z5759,Z1773,Z1773⟩,⟨Z2572,Z7494,Z2572,Z2572⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5030,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z5824,Z1818,Z1818⟩,⟨Z2634,Z7584,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4030 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1067 93),(R Z5181 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1990 7),Z6828,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2852 120),(R Z7821 u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4756 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5448,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2221,(R Z6969 u116 116),Z2221,Z2221⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u93 Z631 93),(R Z4890 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5663,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2384 126),(R Z7267 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 Z895 90),(R Z5069 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1834,Z6737,Z1834,Z1834⟩,⟨Z2668,(R Z7616 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z291,(R Z4165 u84 84),Z291,Z291⟩,⟨Z1115,Z5241,Z1115,Z1115⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6856,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z461 u26 26),(R Z4780 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1386,Z5475,Z1386,Z1386⟩,⟨Z2240,Z7061,Z2240,Z2240⟩,Z3373⟩,⟨⟨Z679,Z4928,Z679,Z679⟩,⟨Z1712,Z5698,Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z7407,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z942,(R Z5123 u84 84),Z942,Z942⟩,⟨Z1885,Z6764,Z1885,Z1885⟩,⟨(R Z2744 u61 61),Z7714,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4474,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5264 u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2147,(R Z6881 u116 116),Z2147,Z2147⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z515,(R Z4832 u76 76),Z515,Z515⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5598 u38 38),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2271,(R (R Z7135 u28 28) u116 116),Z2271,Z2271⟩,Z3427⟩,⟨⟨(R u7 Z716 7),(R Z4980 u38 38),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5728 u38 38),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z7461,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩⟩,⟨⟨⟨Z156,Z3886,Z156,Z156⟩,⟨Z983,(R (R Z5146 u38 38) u84 84),Z983,Z983⟩,⟨Z1957,Z6802,Z1957,Z1957⟩,⟨(R u126 (R u120 Z2800 120) 126),(R (R Z7764 u28 28) u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z334,(R (R Z4733 u76 76) u84 84),Z334,Z334⟩,⟨Z1194,Z5290,Z1194,Z1194⟩,⟨(R Z2185 u122 122),Z6898,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z553,(R (R Z4855 u38 38) u76 76),Z553,Z553⟩,⟨Z1585,Z5621,Z1585,Z1585⟩,⟨Z2325,Z7202,Z2325,Z2325⟩,Z3471⟩,⟨⟨Z754,(R Z5003 u38 38),Z754,Z754⟩,⟨Z1789,Z5766,Z1789,Z1789⟩,⟨Z2582,Z7500,Z2582,Z2582⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z5042,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,Z6713,Z1822,Z1822⟩,⟨Z2652,(R Z7590 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4036 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,Z5210,Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z6837 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2858 120),(R Z7828 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4762 u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5455 u38 38),Z1358,Z1358⟩,⟨Z2225,(R (R Z6999 u28 28) u116 116),Z2225,Z2225⟩,Z3322⟩,⟨⟨(R u93 Z644 93),(R Z4909 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1663 1),Z5668,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z7277,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z908 90),(R (R Z5091 u38 38) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1838,(R Z6743 u104 104),Z1838,Z1838⟩,⟨Z2675,Z7636,Z2675,Z2675⟩⟩,⟨⟨Z296,(R Z4210 u38 38),Z296,Z296⟩,⟨(R Z1124 u94 94),(R Z5247 u38 38),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),(R Z6861 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u90 Z476 90),(R (R Z4802 u38 38) u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1390 u89 89),Z5482,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2245,Z7075,Z2245,Z2245⟩,Z3382⟩,⟨⟨Z689,Z4933,Z689,Z689⟩,⟨(R Z1738 u38 38),(R Z5709 u38 38),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u112 Z2481 112),(R Z7413 u28 28),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R Z5129 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z6780,Z1897,Z1897⟩,⟨Z2758,(R Z7734 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),Z4490,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5271,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2160,Z6886,Z2160,Z2160⟩,(R u57 Z3033 57)⟩,⟨⟨Z531,(R (R Z4838 u38 38) u76 76),Z531,Z531⟩,⟨(R u62 Z1520 62),(R Z5603 u38 38),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u112 Z2279 112),(R Z7153 u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3437⟩,⟨⟨(R u7 Z723 7),Z4985,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1759,(R Z5741 u38 38),Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R Z7469 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩,⟨⟨⟨Z163,(R Z3974 u76 76),Z163,Z163⟩,⟨(R Z994 u28 28),(R Z5152 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1969,Z6806,Z1969,Z1969⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7792 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4739 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u56 56),Z5303,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2189,Z6906,Z2189,Z2189⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨Z561,(R Z4862 u76 76),Z561,Z561⟩,⟨Z1606,Z5628,Z1606,Z1606⟩,⟨(R Z2342 u125 125),Z7223,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3491⟩,⟨⟨(R Z780 u48 48),(R Z5008 u38 38),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1794,Z5781,Z1794,Z1794⟩,⟨Z2596,Z7518,Z2596,Z2596⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z794 112),Z5017,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1805,Z5802,Z1805,Z1805⟩,⟨(R Z2611 u122 122),(R Z7541 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4002 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1047 u29 29),(R Z5163 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1975,(R Z6813 u104 104),Z1975,Z1975⟩,⟨(R u126 Z2818 126),(R Z7801 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4745 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1223 120),Z5434,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2209,Z6932,Z2209,Z2209⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z572 u28 28),(R Z4870 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5653 u38 38),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2348,(R Z7249 u28 28),Z2348,Z2348⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z5058 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z6721 u28 28),Z1827,Z1827⟩,⟨Z2659,(R (R Z7595 u28 28) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R Z270 u38 38),Z4100,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1102,Z5217,Z1102,Z1102⟩,⟨(R u71 Z2021 71),(R (R Z6843 u28 28) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z7844 u104 104) u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4772 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5464,Z1372,Z1372⟩,⟨Z2233,Z7040,Z2233,Z2233⟩,Z3351⟩,⟨⟨Z657,(R Z4916 u84 84),Z657,Z657⟩,⟨(R u65 Z1694 65),Z5678,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2415 63),Z7294,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,(R Z5115 u84 84),Z924,Z924⟩,⟨Z1859,Z6751,Z1859,Z1859⟩,⟨Z2686,(R Z7690 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z306 7),(R Z4326 u38 38),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5254,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),(R Z6867 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z488 u76 76),(R Z4809 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1427,(R Z5587 u38 38),Z1427,Z1427⟩,⟨Z2256,Z7103,Z2256,Z2256⟩,Z3390⟩,⟨⟨(R Z703 u94 94),Z4956,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R Z5717 u38 38),Z1746,Z1746⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z7444 u28 28),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z5136 u84 84),Z971,Z971⟩,⟨Z1905,Z6789,Z1905,Z1905⟩,⟨(R Z2769 u125 125),(R (R Z7746 u28 28) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4535 u38 38),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z5279,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2167,(R Z6891 u28 28),Z2167,Z2167⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z543 u76 76),(R Z4844 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u63 Z1571 63),Z5611,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2295,(R Z7170 u116 116),Z2295,Z2295⟩,Z3446⟩,⟨⟨(R u71 Z740 71),Z4992,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1764,Z5755,Z1764,Z1764⟩,⟨(R u121 Z2551 121),(R Z7486 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 Z804 112),Z5024,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1815,Z5809,Z1815,Z1815⟩,⟨Z2620,(R Z7568 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4018 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1056,(R Z5170 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1984 7),Z6817,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z2840 63),(R Z7813 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4751 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1328 90),(R Z5443 u38 38),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2217,Z6955,Z2217,Z2217⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R Z625 u29 29),(R Z4877 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1649,(R Z5658 u38 38),Z1649,Z1649⟩,⟨(R u126 (R u112 Z2377 112) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z877,(R Z5065 u84 84),Z877,Z877⟩,⟨Z1831,Z6732,Z1831,Z1831⟩,⟨(R Z2663 u116 116),Z7608,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z286,(R Z4143 u84 84),Z286,Z286⟩,⟨Z1109,Z5237,Z1109,Z1109⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6847 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u57 Z2937 57)⟩,⟨⟨(R Z436 u89 89),(R Z4776 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1376,Z5469,Z1376,Z1376⟩,⟨Z2237,(R Z7051 u116 116),Z2237,Z2237⟩,Z3357⟩,⟨⟨Z673,Z4925,Z673,Z673⟩,⟨(R u65 Z1701 65),Z5693,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 Z2428 112),(R Z7378 u104 104),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z938,(R Z5119 u84 84),Z938,Z938⟩,⟨(R (R Z1869 u104 104) u116 116),Z6757,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2735,Z7705,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),(R Z4426 u38 38),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5260 u38 38),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z6875 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z503,(R Z4828 u76 76),Z503,Z503⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5593,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2264 u48 48),Z7124,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3422⟩,⟨⟨(R u7 Z710 7),Z4962,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,(R Z5723 u38 38),Z1752,Z1752⟩,⟨Z2507,(R Z7450 u28 28),Z2507,Z2507⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R (R Z5142 u38 38) u84 84),Z977,Z977⟩,⟨Z1921,Z6795,Z1921,Z1921⟩,⟨(R u62 Z2777 62),(R Z7753 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4570,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5286,Z1182,Z1182⟩,⟨Z2177,Z6895,Z2177,Z2177⟩,Z3071⟩,⟨⟨Z548,(R (R Z4851 u38 38) u76 76),Z548,Z548⟩,⟨(R u93 Z1581 93),Z5617,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2318 u61 61),Z7193,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3458⟩,⟨⟨(R u71 Z748 71),Z4998,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1782,Z5762,Z1782,Z1782⟩,⟨Z2576,Z7497,Z2576,Z2576⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z5031,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z5855,Z1819,Z1819⟩,⟨Z2635,(R Z7586 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4033 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R Z5185 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R Z6829 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2854 120),(R Z7823 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4757 u38 38) u76 76) u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5449,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2222,Z6976,Z2222,Z2222⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u93 Z635 93),(R Z4894 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5664,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z7268,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3809,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,(R Z5071 u84 84),Z897,Z897⟩,⟨Z1835,(R Z6738 u28 28),Z1835,Z1835⟩,⟨Z2669,(R Z7628 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z293,(R Z4167 u84 84),Z293,Z293⟩,⟨Z1118,Z5242,Z1118,Z1118⟩,⟨Z2083,(R Z6858 u104 104),Z2083,Z2083⟩,(R u57 Z2946 57)⟩,⟨⟨Z462,(R Z4782 u76 76),Z462,Z462⟩,⟨Z1387,Z5476,Z1387,Z1387⟩,⟨Z2241,Z7068,Z2241,Z2241⟩,Z3375⟩,⟨⟨Z680,Z4929,Z680,Z680⟩,⟨Z1726,Z5700,Z1726,Z1726⟩,⟨(R u112 Z2434 112),Z7408,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z5125 u84 84),Z943,Z943⟩,⟨(R Z1893 u38 38),(R Z6769 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2749,(R Z7716 u116 116),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z318 71),Z4477,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5266 u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z6883 u116 116),Z2151,Z2151⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z517,(R Z4833 u76 76),Z517,Z517⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z5599 u38 38),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u112 Z2273 112),(R Z7143 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3428⟩,⟨⟨(R u7 Z719 7),Z4981,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z5730 u38 38),Z1756,Z1756⟩,⟨(R u121 Z2535 121),(R Z7463 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩⟩,⟨⟨⟨Z160,(R Z3895 u76 76),Z160,Z160⟩,⟨Z986,(R Z5148 u84 84),Z986,Z986⟩,⟨Z1959,Z6803,Z1959,Z1959⟩,⟨(R u126 Z2803 126),(R (R Z7766 u28 28) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4734 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,Z5298,Z1203,Z1203⟩,⟨(R Z2186 u122 122),(R Z6899 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z555,(R (R Z4857 u38 38) u76 76),Z555,Z555⟩,⟨(R u93 Z1590 93),Z5623,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2332,Z7211,Z2332,Z2332⟩,Z3472⟩,⟨⟨Z758,(R Z5004 u38 38),Z758,Z758⟩,⟨Z1790,Z5774,Z1790,Z1790⟩,⟨Z2584,Z7508,Z2584,Z2584⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5043,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1823,Z6714,Z1823,Z1823⟩,⟨Z2655,(R Z7591 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5211 u38 38),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z6839 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,(R Z7830 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4763 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),(R Z5456 u38 38),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2226,(R Z7007 u116 116),Z2226,Z2226⟩,Z3326⟩,⟨⟨Z647,(R (R Z4910 u38 38) u84 84),Z647,Z647⟩,⟨(R u1 Z1666 1),Z5670,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),(R Z7281 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R Z5092 u84 84),Z909,Z909⟩,⟨Z1844,Z6744,Z1844,Z1844⟩,⟨Z2676,Z7639,Z2676,Z2676⟩⟩,⟨⟨Z297,(R Z4212 u38 38),Z297,Z297⟩,⟨(R Z1126 u94 94),Z5248,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2112 121),Z6863,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u90 Z483 90),(R Z4803 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1391 u89 89),Z5483,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2246,Z7078,Z2246,Z2246⟩,Z3384⟩,⟨⟨Z691,Z4935,Z691,Z691⟩,⟨Z1740,(R Z5711 u38 38),Z1740,Z1740⟩,⟨(R u112 Z2484 112),(R Z7418 u104 104),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3616⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,⟨(R Z966 u84 84),(R Z5130 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1898,Z6782,Z1898,Z1898⟩,⟨Z2761,(R (R Z7739 u28 28) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),Z4494,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),Z5272,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2161,Z6887,Z2161,Z2161⟩,(R u57 Z3034 57)⟩,⟨⟨Z535,(R Z4839 u76 76),Z535,Z535⟩,⟨Z1553,(R Z5604 u38 38),Z1553,Z1553⟩,⟨(R u112 Z2280 112),Z7154,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3439⟩,⟨⟨(R u7 Z725 7),Z4986,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1760,(R Z5743 u38 38),Z1760,Z1760⟩,⟨(R u121 Z2544 121),(R Z7472 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3665⟩⟩,⟨⟨⟨Z164,(R (R Z3978 u76 76) u84 84),Z164,Z164⟩,⟨(R Z996 u28 28),(R Z5155 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1971 u104 104),Z6807,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7794 u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4740 u38 38) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1210,Z5308,Z1210,Z1210⟩,⟨Z2194,(R Z6915 u116 116),Z2194,Z2194⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z564,(R Z4863 u76 76),Z564,Z564⟩,⟨Z1614,Z5630,Z1614,Z1614⟩,⟨(R Z2344 u125 125),(R Z7225 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3498⟩,⟨⟨(R Z782 u48 48),(R Z5010 u38 38),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1796,Z5784,Z1796,Z1796⟩,⟨Z2605,(R Z7520 u116 116),Z2605,Z2605⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39409 ok39409)
