import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s36120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 8191210140627843104918) (lf 1080987063388209163) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 118210990497987) (lf 8412670160794827784246) (lf 118210990497987) (lf 118210990497987)) (node (lf 1153045214430625952) (lf 7305586270103599759372) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 13490069641) (lf 3514795) (lf 13490069641) (lf 13490069641)) (node (lf 11745468587) (lf 9150539909450900865052) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 963880277192048712) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355929156955920744490) (lf 909828290536620064) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 14026940557) (lf 1008892084880637963) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607919) (lf 15033172044) (lf 132504104607919) (lf 132504104607919)) (node (lf 8043744303020015894674) (lf 1117019159478976588) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577312605488510795824) (lf 1071978769453793374) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 828750302433935496) (lf 981890277923356683) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819292319) (lf 8043681230626878980140) (lf 12819292319) (lf 12819292319)) (node (lf 990912328639266970) (lf 8855473106447699329120) (lf 990912328639266970) (lf 990912328639266970)) (lf 17249018097))) (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 123155772080156) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528773) (lf 9150593966940080570422) (lf 4899528773) (lf 4899528773)) (node (lf 6778560549) (lf 828750302298767380) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 9150666010240467468316) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448519) (lf 8043744296414825070664) (lf 14027448519) (lf 14027448519)) (node (lf 7584194667) (lf 792724799788285990) (lf 7584194667) (lf 7584194667))) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (node (lf 1343636) (lf 125358687682646) (lf 1343636) (lf 1343636)) (node (lf 48934106587207) (lf 8486511196778003169364) (lf 48934106587207) (lf 48934106587207)) (node (lf 974947) (lf 936857580050448454) (lf 974947) (lf 974947))) (node (node (lf 120407194820755) (lf 1117002667811340360) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197695665) (lf 8412670155297269645356) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305045) (lf 855780694075883568) (lf 15101305045) (lf 15101305045)) (lf 3227913))) (node (node (node (lf 1409392645) (lf 3490125) (lf 1409392645) (lf 1409392645)) (node (lf 11208532131) (lf 7379517370382741323804) (lf 11208532131) (lf 11208532131)) (node (lf 5436416009) (lf 1053947873035124800) (lf 5436416009) (lf 5436416009)) (node (lf 131407143526567) (lf 855785094336987158) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 3539321) (lf 647199) (lf 647199)) (node (lf 1062946280693907596) (lf 116560447045686) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 9150611991234194735176) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218402152620) (lf 8781587019075087368230) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295474325) (lf 16107233392) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974287311014) (lf 126459138850916) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999917328870719638) (lf 8855419057754612645974) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121147479)) (node (node (lf 88521223397525) (lf 963886877550231636) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 9150566939844758159404) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195679) (lf 693629115311538184) (lf 123710025195679) (lf 123710025195679)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3342681) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 8412616103305648078876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 8486484164185122619456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584145481) (lf 8191264178321450680342) (lf 7584145481) (lf 7584145481))) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906933904) (lf 1026940568519524428) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192058063) (lf 104465953390654) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14429708439) (lf 1053936880133685292) (lf 14429708439) (lf 14429708439)) (node (lf 12752076954) (lf 8412535047308448284716) (lf 12752076954) (lf 12752076954)) (node (lf 1794139) (lf 8634085152666482901082) (lf 1794139) (lf 1794139)) (lf 140754200477880)) (node (node (lf 2080595991) (lf 1117010364392734806) (lf 2080595991) (lf 2080595991)) (node (lf 125908377215173) (lf 9150449851752004452406) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 101164197281800) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440925)))) (node (node (node (node (lf 548869) (lf 3178801) (lf 548869) (lf 548869)) (node (lf 35736342732817) (lf 1080992560946429963) (lf 35736342732817) (lf 35736342732817)) (node (lf 127008023060679) (lf 8043744286519220420662) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323))) (node (node (lf 221195) (lf 3457381) (lf 221195) (lf 221195)) (node (lf 15772000427) (lf 9150548916650155622428) (lf 15772000427) (lf 15772000427)) (node (lf 1695823) (lf 1035937872303718472) (lf 1695823) (lf 1695823)) (node (lf 131407546245291) (lf 1071957877122252832) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 16107044940) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726248130400632900) (lf 8265105231896812109908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 7674755366246876266558) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101165808402568) (lf 1053947873035026443) (lf 101165808402568) (lf 101165808402568)) (node (lf 35738356162593) (lf 8855337969871575646252) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241869909) (lf 9150621013826612281444) (lf 6241869909) (lf 6241869909)) (lf 17248952513))) (node (node (node (lf 1597575) (lf 3162439) (lf 1597575) (lf 1597575)) (node (lf 106113677893777) (lf 131951865233436) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453641) (lf 9150639002936354357302) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497435301) (lf 7674737328758622568468) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293049477) (lf 3375473) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238057828838834188) (lf 11543347244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966972619) (lf 8855401035659521736776) (lf 14966972619) (lf 14966972619)) (node (lf 7584194661) (lf 891813892429758502) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 15033171975) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 136353804124246) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 8634103163766457532500) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 999910174259609674) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 117653516156939) (lf 1286173) (lf 1286173)) (node (lf 1153027620231053472) (lf 9150539918246993887276) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1826911) (lf 630578720528236552) (lf 1826911) (lf 1826911)) (lf 3178765))) (node (node (node (lf 4630683653) (lf 3260753) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 7379562406379015110684) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 8043735284817523802176) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143297191) (lf 101165136805910) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461164236816) (lf 9150666034429723279432) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 855780692129726512) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537312389) (lf 16643981323) (lf 10537312389) (lf 10537312389)) (node (lf 12953526455) (lf 128658296356966) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 8634085150467459645526) (lf 53332287348821) (lf 53332287348821)) (lf 974903)) (node (node (lf 121506572230805) (lf 1026937269984591883) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 720650713075810312) (lf 122610245099679) (lf 122610245099679)) (lf 3211543))) (node (node (node (lf 581639) (lf 3473755) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 981870486714155036) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982089117834) (lf 8412724209487914467392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121000009) (lf 7305703371390492999706) (lf 8121000009) (lf 8121000009))) (node (node (lf 2214731789) (lf 136348502523915) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1117012562409111628) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317913796814) (lf 909834889216999492) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 118209782210711) (lf 900819990092513334) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 7379562415175108132908) (lf 4094009373) (lf 4094009373)) (node (lf 12765570287955624935450) (lf 8634103167064992415834) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 892989)) (node (node (lf 6375596055) (lf 1026940568519524363) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404162) (lf 8043681236124437119030) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 123710025212113) (lf 7674728314962298044424) (lf 123710025212113) (lf 123710025212113)) (lf 3178785)))) (node (node (node (node (lf 548875) (lf 3424567) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 94568469331996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7896134315035445444742) (lf 8412697182392592056374) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15369789603) (lf 7305703363693911605260) (lf 15369789603) (lf 15369789603))) (node (node (lf 1269899) (lf 3309929) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 8855419025868775440412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 7896161336625625464904) (lf 7449747535) (lf 7449747535)) (node (lf 131407411765419) (lf 7674737335355692335136) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1204243) (lf 12214255627) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 123159530176596) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 117112149942421) (lf 8855401042256591503444) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837104) (lf 7674737355146901635140) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 85232590831888008332066826) (lf 109960223096904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11806208975238779502624) (lf 1008900880974053420) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510321741) (lf 8855491124144743727206) (lf 6510321741) (lf 6510321741)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3293511) (lf 1335443) (lf 1335443)) (node (lf 15100813457) (lf 774704902915325980) (lf 15100813457) (lf 15100813457)) (node (lf 48933703852101) (lf 7896107289032050409536) (lf 48933703852101) (lf 48933703852101)) (node (lf 1062975421309026468) (lf 828750302432985110) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 774704907479523466) (lf 3359091) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 95119232770189) (lf 123156845821996) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 8634058121173113978952) (lf 16040845519) (lf 16040845519)) (node (lf 7315693613) (lf 999900283486847014) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537312403) (lf 15301927012) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503480342) (lf 128657491050586) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122609976631495) (lf 8855473099850629562452) (lf 122609976631495) (lf 122609976631495)) (lf 1859795)) (node (node (lf 33537051025421) (lf 123151745384459) (lf 33537051025421) (lf 33537051025421)) (node (lf 5033730115) (lf 8486466138791496826924) (lf 5033730115) (lf 5033730115)) (node (lf 6510338127) (lf 7231790284410349322248) (lf 6510338127) (lf 6510338127)) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 8265006121918684200988) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 936859236700815496) (lf 8855392024062220468288) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071983720075411622) (lf 7453367393773962166294) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302667) (lf 3506557) (lf 1302667) (lf 1302667)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353737) (lf 1026937269984591948) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449960527) (lf 891809489148756016) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 94567328743468) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 136355146301546) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 8634103164865969160278) (lf 66526963769431) (lf 66526963769431)) (lf 16577781975)) (node (node (lf 990879889489084564) (lf 1117009263874179079) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042086981) (lf 8855464070661142249516) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008928926440472734) (lf 7305658325498614562824) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326231))) (node (node (node (lf 1630343) (lf 3244383) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 1080949679992700956) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 9150593972437638709312) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361843396968520) (lf 999900282681540634) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 3288473609) (lf 819740897712504843) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 125357748158536) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698586323) (lf 1080987063388209228) (lf 14698586323) (lf 14698586323)) (node (lf 1076488969238724782) (lf 1071964475802632260) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416376981) (lf 981884783385329718) (lf 12416376981) (lf 12416376981)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 122610379350171) (lf 9150621008329054142554) (lf 122610379350171) (lf 122610379350171)) (lf 2105565)) (node (node (lf 12819112095) (lf 1080983764853276683) (lf 12819112095) (lf 12819112095)) (node (lf 1026937276495052932) (lf 8855337975369133785142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 141302345490593) (lf 891787498916200456) (lf 141302345490593) (lf 141302345490593)) (lf 3326241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 10469605404) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466157489704943750) (lf 9150566945342316298294) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772442819) (lf 8781541968785162420236) (lf 15772442819) (lf 15772442819))) (node (node (lf 15944059559941) (lf 3441003) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055131661) (lf 9150593952646429409308) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8486457146985404858440) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458493610) (lf 7674737337554715590692) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3422740499) (lf 622599) (lf 3422740499) (lf 3422740499)) (node (lf 12416491669) (lf 131955623329876) (lf 12416491669) (lf 12416491669)) (node (lf 117112082825364) (lf 8634058127770183745620) (lf 117112082825364) (lf 117112082825364)) (node (lf 1153054011597390000) (lf 7674755370644922777670) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10537361555) (lf 1008916274136809479) (lf 10537361555) (lf 10537361555)) (node (lf 141300197744825) (lf 1116987273641558060) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241755165) (lf 792710508083281932) (lf 6241755165) (lf 6241755165)) (lf 3482023))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 8412490002516081475612) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 9150485886046581620800) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 7305703369191469744150) (lf 7449927719) (lf 7449927719))) (node (node (lf 253963) (lf 3408249) (lf 253963) (lf 253963)) (node (lf 130304007577765) (lf 131952938975276) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395977) (lf 8634085142770878251080) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906726061) (lf 891803991590617126) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108525670547) (lf 15435874315) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 126458870415456) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 9150666041026793046100) (lf 122609976533143) (lf 122609976533143)) (lf 958549)) (node (node (lf 85837127663781805736280084) (lf 128649974611979) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161584323) (lf 8412697176895033917484) (lf 14161584323) (lf 14161584323)) (node (lf 6376087583) (lf 8191020976244990836744) (lf 6376087583) (lf 6376087583)) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 900805692481929244) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 8412679173491640680512) (lf 1663051) (lf 1663051)) (node (lf 7584145509) (lf 7674737329858134196246) (lf 7584145509) (lf 7584145509))) (node (node (lf 1433735) (lf 3408255) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 117660629778496) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670280) (lf 1117009263874179148) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 110620845065368920025317422) (lf 1071953475720118320) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671546515) (lf 1008900880973791243) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 7822239236948668891180) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865737) (lf 9150639020528540401750) (lf 66526426865737) (lf 66526426865737)) (lf 2039929)) (node (node (lf 2214846491) (lf 1008923970718318603) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115943860034904068) (lf 9150638997438796218412) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018385) (lf 792708307113869320) (lf 53332690018385) (lf 53332690018385)) (lf 3277083))) (node (node (node (lf 9740205138888510980100) (lf 3375457) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994466657705893576714) (lf 8265096193911231774748) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388872717) (lf 8855491103254022799424) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 7305703374689027883040) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 954848888546885643) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 136352864600136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 1080989262411497548) (lf 14430134467) (lf 14430134467)) (node (lf 7584210993) (lf 1071965575314260038) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805747849) (lf 105558217064459) (lf 10805747849) (lf 10805747849)) (node (lf 12953575583) (lf 9150449846254446313516) (lf 12953575583) (lf 12953575583)) (node (lf 120410684874907) (lf 8486529217773582450784) (lf 120410684874907) (lf 120410684874907)) (lf 210014640652382)) (node (node (lf 14966579355) (lf 1026943867054456843) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 1080963973643862070) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714698912) (lf 999873890375893000) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3309863))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 1117015861950873696) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 8486457137089800208438) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859683) (lf 7453160222693544607756) (lf 1859683) (lf 1859683))) (node (node (lf 900799099506311300) (lf 3375461) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361732267) (lf 8043744272225569259548) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939109294114947084) (lf 981894675969966152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164155175485482) (lf 936849888300892192) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10805715081) (lf 1026906483658555403) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 15301640268) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1080992560946430028) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 7674737351848366751806) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 87970997764232) (lf 1008911876090232843) (lf 87970997764232) (lf 87970997764232)) (node (lf 864796144030826654) (lf 8265042159511796252716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999919527894007962) (lf 9150621011627589025888) (lf 999919527894007962) (lf 999919527894007962)) (lf 17249018081))) (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 125354795368476) (lf 10805813393) (lf 10805813393)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076771388835266596) (lf 828753600833699860) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81000834017453136398098442) (lf 3244399) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926672416781) (lf 100067101294636) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966989007) (lf 8265105225299742343240) (lf 14966989007) (lf 14966989007)) (node (lf 7315742821) (lf 8781442903887011250214) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161207443) (lf 14362001419) (lf 14161207443) (lf 14161207443)) (node (lf 12349374612) (lf 126458199326806) (lf 12349374612) (lf 12349374612)) (node (lf 52232775721031) (lf 8634085149367948017748) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 8781587036667273412678) (lf 974931) (lf 974931))) (node (node (lf 14698143899) (lf 116557292929100) (lf 14698143899) (lf 14698143899)) (node (lf 869299194036617376) (lf 8486457131592242069548) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101304989) (lf 936845487368699952) (lf 15101304989) (lf 15101304989)) (lf 3260681))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 11476967587) (lf 8412535038512355262492) (lf 11476967587) (lf 11476967587)) (node (lf 5973286921) (lf 1080969471202000960) (lf 5973286921) (lf 5973286921)) (node (lf 127008828350631) (lf 882806692101259286) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 1062944631225090188) (lf 117659958689846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 9150620998433449492552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1957999) (lf 999890383050309670) (lf 1957999) (lf 1957999))) (node (node (lf 1220741) (lf 16107044875) (lf 1220741) (lf 1220741)) (node (lf 1107989974287310998) (lf 128658162139236) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1108007568553951382) (lf 9150566962934502342742) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121147447)) (node (node (lf 88521223397517) (lf 981901276059746388) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 8412724198492798189612) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 828750301493461000) (lf 123710025162959) (lf 123710025162959)) (lf 3227925))) (node (node (node (lf 73735) (lf 3359067) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 8855337961075482624028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439491) (lf 8634058116775067467840) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121016393) (lf 936831191771381782) (lf 8121016393) (lf 8121016393))) (node (node (lf 7600842271574581133446) (lf 117656804573195) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 131954281152576) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898621072) (lf 1035947767908483148) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192058031) (lf 999903583229689918) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429905047) (lf 1080958476085461003) (lf 14429905047) (lf 14429905047)) (node (lf 1392794) (lf 8486322023603420708908) (lf 1392794) (lf 1392794)) (node (lf 52232909840411) (lf 8855446081551400173658) (lf 52232909840411) (lf 52232909840411)) (lf 140754200477880)) (node (node (lf 4228112411) (lf 1008926172358901850) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853765) (lf 900819986133090358) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517664) (lf 7305766411889671651336) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473693)))) (node (node (node (node (lf 548871) (lf 3309873) (lf 548871) (lf 548871)) (node (lf 53328528777233) (lf 1117021359509012586) (lf 53328528777233) (lf 53328528777233)) (node (lf 118211393151171) (lf 8412679167994082541622) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504023779) (lf 828750301761896460) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 3506533) (lf 352267) (lf 352267)) (node (lf 11745452195) (lf 8265123215508996046876) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 1053952271081635912) (lf 5436465227) (lf 5436465227)) (node (lf 130307900137643) (lf 7453340377673756033056) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14027071633) (lf 11543085067) (lf 14027071633) (lf 14027071633)) (node (lf 864788446912544912) (lf 16643981388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726248130400632852) (lf 8412679184486756958292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 8191264200311683235902) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101165808386184) (lf 1080969472745799744) (lf 101165808386184) (lf 101165808386184)) (node (lf 35738221944865) (lf 9150485875051465343020) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241869901) (lf 8855491123045232099428) (lf 6241869901) (lf 6241869901)) (lf 17248821441))) (node (node (node (lf 1204363) (lf 3211591) (lf 1204363) (lf 1204363)) (node (lf 123705863938193) (lf 136349911810076) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973286983) (lf 9150666024534118629430) (lf 5973286983) (lf 5973286983)) (node (lf 129757741859012) (lf 891794095985967124) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238059478307602444) (lf 116559775957036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714443) (lf 9150548940839411433544) (lf 16040714443) (lf 16040714443)) (node (lf 7584194637) (lf 909828290939273254) (lf 7584194637) (lf 7584194637))) (node (node (lf 1243008891726479364) (lf 15033491552) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11437260579116744491030) (lf 123159932829786) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232641372183) (lf 8855464092651374805076) (lf 52232641372183) (lf 52232641372183)) (node (lf 13651122103079349665842) (lf 999913472794493008) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143888236565) (lf 119852807847947) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027619828400288) (lf 8043744281021662281772) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332690034775) (lf 5534689829625983565832) (lf 53332690034775) (lf 53332690034775)) (lf 3195149))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 7822284264148849655836) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 8265096213702441074752) (lf 114912455598217) (lf 114912455598217)) (node (lf 135805189808295) (lf 999900282413105174) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 963886874261880908) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856897071) (lf 8191210149419573297200) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670533) (lf 16644137080) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515703) (lf 131956831289446) (lf 1515703) (lf 1515703)) (node (lf 48934106603593) (lf 8855446079352376918102) (lf 48934106603593) (lf 48934106603593)) (lf 16712130791)) (node (node (lf 88521223348365) (lf 1053958870097805396) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412161093) (lf 9150593961442522431532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926708973774) (lf 7305649318299359805448) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3227927))) (node (node (node (lf 1122439) (lf 3490139) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 1008892084881031196) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 8486511185782886891584) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121098313) (lf 855785094605422618) (lf 8121098313) (lf 8121098313))) (node (node (lf 3288473613) (lf 10470088732) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 117661166649416) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1026943867054456908) (lf 6107619411) (lf 6107619411)) (node (lf 1080995317913796782) (lf 936856486981271620) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551422750854) (lf 100060658843659) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 864785691555921964) (lf 1564735) (lf 1564735)) (node (lf 12765561280206010400794) (lf 8855464095949909688410) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 761917)) (node (node (lf 6375858207) (lf 1053962168632688730) (lf 6375858207) (lf 6375858207)) (node (lf 954873085387358340) (lf 8265042165009354391606) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123710025212065) (lf 882780299661443080) (lf 123710025212065) (lf 123710025212065)) (lf 3211553)))) (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 87046201075363972919820304) (lf 100066027552796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486430125394151096454) (lf 8486484158687564480566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772475619) (lf 101164465717260) (lf 15772475619) (lf 15772475619))) (node (node (lf 1400971) (lf 3342697) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 8043735289215570313288) (lf 5302214727) (lf 5302214727)) (node (lf 129207851638955) (lf 891800693055733792) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1543675923) (lf 12886007872) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880016) (lf 125358553464916) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510330671253) (lf 9150548947436481200212) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919390896) (lf 891820484265033796) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10404368998033136959498) (lf 954873081225707592) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1441187619047604256) (lf 1026915279751970860) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510321693) (lf 9150639029324633423974) (lf 6510321693) (lf 6510321693)) (lf 3285391))) (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (node (lf 15101075617) (lf 7822194192156302082076) (lf 15101075617) (lf 15101075617)) (node (lf 5436416069) (lf 8043681241621995257920) (lf 5436416069) (lf 5436416069)) (node (lf 129757741613220) (lf 7305631311597431685142) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 774704907278172292) (lf 3424627) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739125925) (lf 125355869110316) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 8855419050058031251528) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 1071957877524906022) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220755) (lf 15301640203) (lf 1220755) (lf 1220755)) (node (lf 105015777091751) (lf 131956025983066) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 9150621005030519259220) (lf 122609976631447) (lf 122609976631447)) (lf 16510632146)) (node (node (lf 18143888187405) (lf 123154631229516) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 8855401020266358947884) (lf 5033746499) (lf 5033746499)) (node (lf 6510338079) (lf 7305577260705321746440) (lf 6510338079) (lf 6510338079)) (lf 3162383))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 8412580074508629049372) (lf 11611185315) (lf 11611185315)) (node (lf 110514207752328) (lf 9150539929242110165056) (lf 110514207752328) (lf 110514207752328)) (node (lf 1108012517094375590) (lf 7674728322658879438870) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433739) (lf 3539325) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 109964048269376) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1035944469373550668) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449960495) (lf 8781541988576371720240) (lf 7449960495) (lf 7449960495))) (node (node (lf 10256632915856606773254) (lf 954857684640038923) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581241) (lf 136355548954736) (lf 1581241) (lf 1581241)) (node (lf 66526426882121) (lf 8855464093750886432854) (lf 66526426882121) (lf 66526426882121)) (lf 16577781943)) (node (node (lf 990879889489084556) (lf 1117009264881107028) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926090784102505085681668) (lf 9150611975841031946284) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1004422578034032798) (lf 747672310840082440) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162395))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 1116978477548535836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 8634103152771341254720) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621361844068073544) (lf 828753601639006240) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 5435957257) (lf 864776894657298443) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 126457259802696) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 1117015860944044108) (lf 14295916739) (lf 14295916739)) (node (lf 1974385) (lf 936857586492899398) (lf 1974385) (lf 1974385))) (node (node (lf 10805764233) (lf 981884780365135883) (lf 10805764233) (lf 10805764233)) (node (lf 4228309039) (lf 8412580083304722071596) (lf 4228309039) (lf 4228309039)) (node (lf 121510733373595) (lf 8855491117547673960538) (lf 121510733373595) (lf 121510733373595)) (lf 1941725)) (node (node (lf 14966595743) (lf 1117012562409111559) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276696404100) (lf 9150485880549023481910) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 123709890896033) (lf 8191246156226359771144) (lf 123709890896033) (lf 123709890896033)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 116558702215196) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 8412724203990356328502) (lf 1646665) (lf 1646665)) (node (lf 15772442787) (lf 8191264172823892541452) (lf 15772442787) (lf 15772442787))) (node (node (lf 42334217805837) (lf 3457387) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 8634103132980131954716) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 8634031099575349706824) (lf 7449731143) (lf 7449731143)) (node (lf 1062978719843958954) (lf 891802892078989348) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10134659219) (lf 622603) (lf 10134659219) (lf 10134659219)) (node (lf 1507492) (lf 136353669906516) (lf 1507492) (lf 1507492)) (node (lf 990909030104334484) (lf 8855419056655101018196) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974965) (lf 909835982286176326) (lf 974965) (lf 974965))) (node (node (lf 120407060603027) (lf 1008916276754251848) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691323553) (lf 7896161321232462676012) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305051) (lf 101165808132128) (lf 15101305051) (lf 15101305051)) (lf 3514795))) (node (node (node (lf 1409359877) (lf 3375437) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 8633850931400998748188) (lf 2617548835) (lf 2617548835)) (node (lf 4899512329) (lf 954868679756578880) (lf 4899512329) (lf 4899512329)) (node (lf 6912794663) (lf 7453277321781414592534) (lf 6912794663) (lf 6912794663))) (node (node (lf 385035) (lf 3424633) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 136350985551916) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 8855446071655795523656) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177957) (lf 8191246172719034187814) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295408787) (lf 15704342539) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322647) (lf 128657893703776) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068439) (lf 8412697199984778100822) (lf 135804653068439) (lf 135804653068439)) (lf 2023543)) (node (node (lf 85837127663781805736280076) (lf 128652189450316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235326147) (lf 8486484153190006341676) (lf 15235326147) (lf 15235326147)) (node (lf 105784551419033653416149022) (lf 7305586267904576503816) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3178841) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 7822320292945868685340) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 9150548936441364922432) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121016421) (lf 891795195497594902) (lf 8121016421) (lf 8121016421))) (node (node (lf 1695879) (lf 3441023) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 119859653066816) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322158224) (lf 1008923970718318668) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132507192090855) (lf 891817192172601406) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12282159251) (lf 1026915279751708683) (lf 12282159251) (lf 12282159251)) (node (lf 12819194011) (lf 7896026213243641315372) (lf 12819194011) (lf 12819194011)) (node (lf 66526963769417) (lf 9150666042126304673878) (lf 66526963769417) (lf 66526963769417)) (lf 8121147481)) (node (node (lf 2214846487) (lf 1026938371845161046) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 9150666019036560490540) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018337) (lf 882806691161735176) (lf 53332690018337) (lf 53332690018337)) (lf 3326235))) (node (node (node (lf 1188989884648439812) (lf 3408225) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90068884478223274941366282) (lf 8412670146501176623132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132727140365) (lf 9150639008433912496192) (lf 51132727140365) (lf 51132727140365)) (node (lf 13355938164705535475786) (lf 855785095008075808) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 9731940489) (lf 963856091224653852) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 14227767372) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430134419) (lf 1117018059967332428) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 114361558040656) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416458901) (lf 954868679756480523) (lf 12416458901) (lf 12416458901)) (node (lf 106115691372719) (lf 900814488574951468) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253867210) (lf 8855464099248444571744) (lf 999920078253867210) (lf 999920078253867210)) (lf 210014640652350)) (node (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 1116992771199696950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564941984) (lf 5903633720499123699724) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 35736342749213) (lf 1053967664244621323) (lf 35736342749213) (lf 35736342749213)) (node (lf 118211393167559) (lf 8634031089679745056822) (lf 118211393167559) (lf 118211393167559)) (node (lf 6913040483) (lf 7674521151578461880332) (lf 6913040483) (lf 6913040483))) (node (node (lf 1138699) (lf 3391845) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 8265105201110486532124) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939107644646129676) (lf 1008916274136842312) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407546245347) (lf 101165807894560) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 11879456905) (lf 1053928081825431563) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 15435874380) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 1117021358502264908) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363537) (lf 891817185730150462) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101165808402580) (lf 1008911878976176192) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581121) (lf 8412616112101741101100) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 9150639026026098540640) (lf 1810525) (lf 1810525)) (lf 17249018049))) (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 12953329821) (lf 126454307012636) (lf 12953329821) (lf 12953329821)) (node (lf 48933703852103) (lf 9150611981338590085174) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307497681061) (lf 8781442893991406600212) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 90673421238059478307651620) (lf 105564659515436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040730831) (lf 8412679177889687191624) (lf 16040730831) (lf 16040730831)) (node (lf 7315742797) (lf 855785095410728998) (lf 7315742797) (lf 7315742797))) (node (node (lf 14161240211) (lf 14630838362) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 128657222615126) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 8855446078252865290324) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 999907975236354118) (lf 974899) (lf 974899))) (node (node (lf 14698111123) (lf 116553870311435) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119024) (lf 8634031084182186917932) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832803997) (lf 1071953476190060592) (lf 14832803997) (lf 14832803997)) (lf 3293449))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 8855256896282189807644) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614661) (lf 1116998268757835840) (lf 114912455614661) (lf 114912455614661)) (node (lf 135805726941383) (lf 891813891356016662) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 3219847) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693858444) (lf 119858981978166) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901283135817486237712) (lf 8855491107652069310536) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856929895) (lf 8781559999676346351658) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295408773) (lf 16107266160) (lf 14295408773) (lf 14295408773)) (node (lf 1107986675685179542) (lf 131956697071716) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1108003719927611542) (lf 8412724221582542372950) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974951)) (node (node (lf 121506840682651) (lf 981901273039798283) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235375299) (lf 8486511174787770613804) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 7305631303900850290696) (lf 123710025162911) (lf 123710025162911)) (lf 3277077))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 9150485866255372320796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 8855419045659984740416) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098341) (lf 828753601236353050) (lf 8121098341) (lf 8121098341))) (node (node (lf 1187857) (lf 123154362793995) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1053962166686400588) (lf 1728595) (lf 1728595)) (node (lf 131407411994831) (lf 1071961177267748926) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118208171532435) (lf 1116987274648551468) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 8855256905078282829868) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955625001034) (lf 9150593986731289870426) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 16712122552)) (node (node (lf 6375596059) (lf 1008926169741606923) (lf 6375596059) (lf 6375596059)) (node (lf 125907571875973) (lf 7822320307239519846454) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600452128) (lf 855758701897170952) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490077)))) (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 53330676293661) (lf 1117021359777448042) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023044291) (lf 8855401025763917086774) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772459235) (lf 828753600296828940) (lf 15772459235) (lf 15772459235))) (node (node (lf 614411) (lf 3178857) (lf 614411) (lf 614411)) (node (lf 15772016811) (lf 8412697168098940895260) (lf 15772016811) (lf 15772016811)) (node (lf 5436465223) (lf 1080973869248512072) (lf 5436465223) (lf 5436465223)) (node (lf 131407411962059) (lf 7674701306558673305632) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14027202705) (lf 11543863340) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564880044) (lf 117661971955796) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726246480931749908) (lf 8486466160781729382484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419117745) (lf 936853182003937342) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 1080969471201902603) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 954857684640301100) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241869853) (lf 9150639028225121796196) (lf 6241869853) (lf 6241869853)) (lf 1157561459784024256))) (node (node (node (lf 1335435) (lf 3227975) (lf 1335435) (lf 1335435)) (node (lf 123708011454621) (lf 6715389547731715719196) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964745) (lf 900825483691229248) (lf 48933166964745) (lf 48933166964745)) (node (lf 129757741858980) (lf 936830092259754004) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 702640716170477700) (lf 3457393) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 8265123239698251857992) (lf 14966972615) (lf 14966972615)) (node (lf 7584194605) (lf 936849888703545382) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981046450943836164) (lf 15033171979) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 125358956118106) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 9150611997831264501844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 1071971067906162768) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 119856096297036) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 8265105209906579554348) (lf 1597507) (lf 1597507)) (node (lf 6510338139) (lf 5903624711100845686792) (lf 6510338139) (lf 6510338139)) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 1017906985415508131) (lf 7896071240443822080028) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 114362699792580) (lf 8412670166292385923136) (lf 114362699792580) (lf 114362699792580)) (node (lf 1108016365720846534) (lf 1071957876451164182) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 128655075131446) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595529) (lf 981901273039798348) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584210991) (lf 8781532981377116962864) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295474325) (lf 900814492534374444) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 136354877866086) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882133) (lf 9150593984532266614870) (lf 66526426882133) (lf 66526426882133)) (lf 16712130775)) (node (node (lf 121506840682637) (lf 1053958868151468043) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505183301) (lf 8486529189186280128556) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926708973726) (lf 738665111585325064) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277079))) (node (node (node (lf 1237127) (lf 3539291) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 1026906483658948636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173398212746) (lf 8634085138372831739968) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13282196226605658701896) (lf 882806692369694746) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 5435957261) (lf 10469212171) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 1035951066443415628) (lf 5839151123) (lf 5839151123)) (node (lf 1080995317913600174) (lf 107764488273988) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 10805764245) (lf 963870384875814966) (lf 10805764245) (lf 10805764245)) (node (lf 35738356211759) (lf 7822284272944942678060) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765570287405265141786) (lf 9150612001129799385178) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 1711431637323710524)) (node (node (lf 10805829787) (lf 1053962166686400523) (lf 10805829787) (lf 10805829787)) (node (lf 1026930679425286276) (lf 8412616117599299239990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345490641) (lf 7453376393276635529224) (lf 141302345490641) (lf 141302345490641)) (lf 3244321)))) (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 10625756967207516225552) (lf 105563585773596) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486466154191170060422) (lf 8634058111277509328950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15504007363) (lf 1071957875780075532) (lf 15504007363) (lf 15504007363))) (node (node (lf 1663115) (lf 3359083) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 8412724189696705167388) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8265096218100487585864) (lf 6375989323) (lf 6375989323)) (node (lf 1071986469458690250) (lf 936836689329520672) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1812111379) (lf 12885426187) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564863632) (lf 126458065109076) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 120960574963908) (lf 8265123246295321624660) (lf 120960574963908) (lf 120960574963908)) (node (lf 9445818464107209818288) (lf 936856480538820676) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 87421711769747) (lf 963880280480464968) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187618913386528) (lf 1053936877918847020) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6241820749) (lf 9150666050922397696102) (lf 6241820749) (lf 6241820749)) (lf 3318163))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 123708011454609) (lf 7895981168451274506268) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 828753600967917590) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 130303739125901) (lf 126455380754476) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 9150566955237920948296) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177963) (lf 7453376409769309945894) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295408787) (lf 15301959780) (lf 14295408787) (lf 14295408787)) (node (lf 135802505339063) (lf 136354072559706) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 8855491114249139077204) (lf 118211661586583) (lf 118211661586583)) (lf 991349)) (node (node (lf 33537319477261) (lf 125351037075467) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 9150548925446248644652) (lf 13356277955) (lf 13356277955)) (node (lf 6376087639) (lf 7674512142180183867400) (lf 6376087639) (lf 6376087639)) (lf 3211535))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 8855301932278463594524) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362699792520) (lf 8043744292016778559552) (lf 114362699792520) (lf 114362699792520)) (node (lf 1108016365720617126) (lf 882787996242837526) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695883) (lf 3359103) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 12885524544) (lf 7449468967) (lf 7449468967)) (node (lf 132505178546321) (lf 1053958868151468108) (lf 132505178546321) (lf 132505178546321)) (node (lf 7449927759) (lf 8781560002974881234992) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777031044682629126) (lf 981879285827190828) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16711688377) (lf 7379517379178834346028) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332425) (lf 9150611998930776129622) (lf 53332287332425) (lf 53332287332425)) (lf 16577650871)) (node (node (lf 990878240020267148) (lf 981902375571374166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 8855473077860397006892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 7305676339897124077576) (lf 1843297) (lf 1843297)) (lf 3195163))) (node (node (node (lf 1188959098322862084) (lf 3318163) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 7896161312436369653788) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 8855464081656258527296) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621361844068057160) (lf 7674593220167616217120) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 3288604689) (lf 85767007469579) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 128656283091016) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 1035953265466703948) (lf 14295916691) (lf 14295916691)) (node (lf 7584211053) (lf 108863999901766) (lf 7584211053) (lf 7584211053))) (node (node (lf 12416458903) (lf 1008906378532012043) (lf 12416458903) (lf 12416458903)) (node (lf 12953575607) (lf 8633941012189639344172) (lf 12953575607) (lf 12953575607)) (node (lf 122610245066907) (lf 9150639022727563657306) (lf 122610245066907) (lf 122610245066907)) (lf 17181802716)) (node (node (lf 10671579287) (lf 1117012563415990362) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 981884780365316150) (lf 1630279) (lf 1630279)) (node (lf 141302345375905) (lf 936823495189987336) (lf 141302345375905) (lf 141302345375905)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 117658213859356) (lf 12953329823) (lf 12953329823)) (node (lf 44535120453701) (lf 8486511180285328752694) (lf 44535120453701) (lf 44535120453701)) (node (lf 8634112179769926238370) (lf 936825694213242892) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 80999653353768227677749252) (lf 3506539) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124898317) (lf 8855464061865049227292) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449862223) (lf 8855392028460266979400) (lf 7449862223) (lf 7449862223)) (node (lf 1071985919098699946) (lf 828755801064947750) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (node (lf 1507476) (lf 119861129461846) (lf 1507476) (lf 1507476)) (node (lf 120960574849172) (lf 9150566961834990714964) (lf 120960574849172) (lf 120960574849172)) (node (lf 958563) (lf 8191264204709729747014) (lf 958563) (lf 958563))) (node (node (lf 14698127515) (lf 1008916274136809483) (lf 14698127515) (lf 14698127515)) (node (lf 141300197744801) (lf 8043735273822407524396) (lf 141300197744801) (lf 141300197744801)) (node (lf 14832853205) (lf 101166210785318) (lf 14832853205) (lf 14832853205)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 8855211860285916020764) (lf 2885984291) (lf 2885984291)) (node (lf 5973352521) (lf 981890277923455040) (lf 5973352521) (lf 5973352521)) (node (lf 61029808136231) (lf 792716003695263766) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 3449251) (lf 647179) (lf 647179)) (node (lf 130303739076749) (lf 109963377180726) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 9150593976835685220424) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 8781559997477323096102) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537312389) (lf 15704612970) (lf 10537312389) (lf 10537312389)) (node (lf 135801968320663) (lf 131956428636256) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 8486484176279750525014) (lf 135804116066455) (lf 135804116066455)) (lf 991351)) (node (node (lf 85837127663780156267462668) (lf 131948912148491) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624729795) (lf 8634058105779951190060) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195735) (lf 675614716802023432) (lf 123710025195735) (lf 123710025195735)) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3227993) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 8043681221830785957916) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 8265123235300205346880) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 6913040457) (lf 8191246163922941165590) (lf 6913040457) (lf 6913040457))) (node (node (lf 1433759) (lf 3473791) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 123158187999296) (lf 12819243183) (lf 12819243183)) (node (lf 1080978823360086160) (lf 1117010363385823308) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507192090831) (lf 909831590682116158) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14429642899) (lf 1026915282369413164) (lf 14429642899) (lf 14429642899)) (node (lf 1556650) (lf 8043600165833586163756) (lf 1556650) (lf 1556650)) (node (lf 12691792317210438565960) (lf 8412724223781565628506) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1693419988264583256)) (node (node (lf 4228128799) (lf 1053959967663112203) (lf 4228128799) (lf 4228128799)) (node (lf 125907571876035) (lf 8412580088802280210486) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 891813890416492552) (lf 53332689952801) (lf 53332689952801)) (lf 3375389))) (node (node (node (lf 1188989885118226438) (lf 3440993) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 10994736874783114616842) (lf 8486457122796149047324) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 59928820162573) (lf 9150666030031676768320) (lf 59928820162573) (lf 59928820162573)) (node (lf 13355938164705535475754) (lf 882806692772347936) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 10805715085) (lf 963856087935844363) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 14362001484) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 1053968763756265548) (lf 14698569923) (lf 14698569923)) (node (lf 7584194609) (lf 122058139484248) (lf 7584194609) (lf 7584194609))) (node (node (lf 12416360585) (lf 963875879145439243) (lf 12416360585) (lf 12416360585)) (node (lf 106115691372703) (lf 7822320301741961707564) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920078253867162) (lf 9150612004428334268512) (lf 999920078253867162) (lf 999920078253867162)) (lf 210014640521278)) (node (node (lf 14966579351) (lf 1053965467167572064) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768226848774) (lf 8043735279319965663286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9445746397716005126304) (lf 6493929530858903093260) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162411))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 286725) (lf 286725)) (node (lf 53328528793629) (lf 1080989262411497483) (lf 53328528793629) (lf 53328528793629)) (node (lf 127007486189767) (lf 9150539923744552026166) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181475939) (lf 8191029985643268849676) (lf 7181475939) (lf 7181475939))) (node (node (lf 106507) (lf 3424613) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 8412679153700431380508) (lf 129204227498147) (lf 129204227498147)) (node (lf 100344827939109294114897932) (lf 1026930672914759752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407546245323) (lf 999900283084193824) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14026940553) (lf 1080949679992307723) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 15704342604) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 1117024657037197388) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363505) (lf 8191246185913173721150) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101165137297544) (lf 1026926274868150283) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738356260897) (lf 8633977040986658373676) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510321755) (lf 9150666047623862812768) (lf 6510321755) (lf 6510321755)) (lf 17248952545))) (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 15100813469) (lf 128653330300956) (lf 15100813469) (lf 15100813469)) (node (lf 5436416071) (lf 9150620988537844842550) (lf 5436416071) (lf 5436416071)) (node (lf 125909316706469) (lf 101165002588180) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 95118293082253) (lf 3309935) (lf 95118293082253) (lf 95118293082253)) (node (lf 90673421238059478307651596) (lf 109962706092076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198023) (lf 8634040106774604464200) (lf 13893198023) (lf 13893198023)) (node (lf 7315742765) (lf 882806693175001126) (lf 7315742765) (lf 7315742765))) (node (node (lf 945840594210685075) (lf 14630469643) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 34638307680279) (lf 131955757547606) (lf 34638307680279) (lf 34638307680279)) (node (lf 65426915254343) (lf 9150593983432754987092) (lf 65426915254343) (lf 65426915254343)) (node (lf 811091) (lf 8191291228506517274698) (lf 811091) (lf 811091))) (node (node (lf 8043492070650799079562) (lf 117656804573260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231119008) (lf 8855392013067104190508) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1008927827197329564) (lf 7305541231908302716936) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326217))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 7896161332227578953792) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805726941351) (lf 909828289865531414) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 3375485) (lf 1187979) (lf 1187979)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 9150639012831959007304) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211051) (lf 101166881636400) (lf 7584211051) (lf 7584211051))) (node (node (lf 1745045) (lf 16644104312) (lf 1745045) (lf 1745045)) (node (lf 1107989974220062870) (lf 136354743648356) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108007568553853078) (lf 8486511197877514797142) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 974935)) (node (node (lf 86322065875085) (lf 1008922873824018516) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 8634085127377715462188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 7674566185375712411656) (lf 122610245099727) (lf 122610245099727)) (lf 3162391))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 954848888547278876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314768067) (lf 9150566950839874437184) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584129097) (lf 828759098794573850) (lf 7584129097) (lf 7584129097))) (node (node (lf 1140957193) (lf 131950455947275) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 13422395464) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1080983764853276748) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994799) (lf 891820490707484740) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118209782145171) (lf 864791188308672523) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 9150404810258172526636) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955625000986) (lf 8486529214475047567450) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 17181909176)) (node (node (lf 4228112407) (lf 1008926172627337306) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182341) (lf 7896107283534492270646) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944727638820388896) (lf 7305793433487435923464) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522845)))) (node (node (node (node (lf 286731) (lf 3408183) (lf 286731) (lf 286731)) (node (lf 10625612834976808796176) (lf 1117024658312331376) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127008023109831) (lf 9150548930943806783542) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369789635) (lf 8781397853597086302220) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155211) (lf 3228009) (lf 1155211) (lf 1155211)) (node (lf 15771984035) (lf 8634058096983858167836) (lf 15771984035) (lf 15771984035)) (node (lf 6376005711) (lf 1117002666804346952) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962027) (lf 8191210140623480274976) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7674638256168252833928) (lf 12214919222) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080961229026328720) (lf 119860995244116) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 102762974726248130400518164) (lf 8634040113371674230868) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837136) (lf 8191291221909447508030) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10404098780955983101962) (lf 1116998269764829248) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1441187619047702560) (lf 981879282807177260) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510321749) (lf 9150666049822886068324) (lf 6510321749) (lf 6510321749)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3260743) (lf 1597579) (lf 1597579)) (node (lf 12953329809) (lf 7379472334386467536924) (lf 12953329809) (lf 12953329809)) (node (lf 4899528713) (lf 7822320312737077985344) (lf 4899528713) (lf 4899528713)) (node (lf 125909249589412) (lf 828747003898052630) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 774698310208405636) (lf 3482023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 8412697192288196706376) (lf 16040714439) (lf 16040714439)) (node (lf 7315693645) (lf 101166210547750) (lf 7315693645) (lf 7315693645))) (node (node (lf 1243039678052057092) (lf 15301640199) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11437512784544503578646) (lf 126458467762266) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151126) (lf 8634112170965712289876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023635)) (node (node (lf 15944730714125) (lf 123154362794060) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 8412679162496524402732) (lf 4765294659) (lf 4765294659)) (node (lf 6510338135) (lf 6124985639985762959368) (lf 6510338135) (lf 6510338135)) (lf 3260685))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 8043645193033766928412) (lf 1351717) (lf 1351717)) (node (lf 936859236700815496) (lf 8634031095177303195712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1108016365720846502) (lf 7305793441184017317910) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 3473789) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 131953610063926) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353743) (lf 1008922871206674508) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449960551) (lf 7674737344151785357360) (lf 7449960551) (lf 7449960551))) (node (node (lf 14295408773) (lf 94563100622859) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 131957099724906) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 8486529212276024311894) (lf 53332287348809) (lf 53332287348809)) (lf 16712130743)) (node (node (lf 720662262378037388) (lf 1080980466318344203) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 8634103141776224976940) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 828753600028393480) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293463))) (node (node (node (lf 1368199) (lf 3162463) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 1035913683047907356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 8855446067257749012544) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1621357445350457416) (lf 101165405241370) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 2214731785) (lf 10470121500) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 123158724870216) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 1053965465221333068) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317645164718) (lf 999906881764573252) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659209) (lf 981884780365135879) (lf 10134659209) (lf 10134659209)) (node (lf 4362592311) (lf 8043645201829859950636) (lf 4362592311) (lf 4362592311)) (node (lf 122610379350219) (lf 8855473103149164445786) (lf 122610379350219) (lf 122610379350219)) (lf 2105581)) (node (node (lf 10805829783) (lf 1080983766396960858) (lf 10805829783) (lf 10805829783)) (node (lf 8412670170696942895236) (lf 8633977046484216512566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025113761) (lf 7674737322161552801800) (lf 123710025113761) (lf 123710025113761)) (lf 3277089)))) (node (node (node (node (lf 548899) (lf 3408193) (lf 548899) (lf 548899)) (node (lf 10805829789) (lf 109961632350236) (lf 10805829789) (lf 10805829789)) (node (lf 8486466157489772093574) (lf 8855419040162426601526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15504007331) (lf 8191210129628363997196) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 33538393350187) (lf 8855446047466539712540) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731147) (lf 8412670170690432434248) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458690218) (lf 828753601907441700) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 128657088397396) (lf 3691405331) (lf 3691405331)) (node (lf 120960574963860) (lf 8412697198885266473044) (lf 120960574963860) (lf 120960574963860)) (node (lf 1153054011731607728) (lf 999906875724726340) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10671595675) (lf 981894678989979720) (lf 10671595675) (lf 10671595675)) (node (lf 106115691389105) (lf 1080958476085723180) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820701) (lf 9150666053121420951658) (lf 6241820701) (lf 6241820701)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8265006124671624773776) (lf 8264916049926136627228) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973286981) (lf 8412616123096857378880) (lf 5973286981) (lf 5973286981)) (node (lf 7449927751) (lf 7231916392896497319958) (lf 7449927751) (lf 7449927751))) (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (node (lf 97318390243469) (lf 128654404042796) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 8412724213885960978504) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726117) (lf 7674737338654227218470) (lf 15906726117) (lf 15906726117))) (node (node (lf 10537312403) (lf 15436144742) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 125359358771296) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 9150639019429028773972) (lf 135804653068487) (lf 135804653068487)) (lf 958565)) (node (node (lf 85835946946058649289785356) (lf 125353654517836) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13624713411) (lf 8265123224305089069100) (lf 13624713411) (lf 13624713411)) (node (lf 6376087631) (lf 666607517547266056) (lf 6376087631) (lf 6376087631)) (lf 3244303))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 15369281699) (lf 9150449837458353291292) (lf 15369281699) (lf 15369281699)) (node (lf 114362699776136) (lf 8265105220901695832128) (lf 114362699776136) (lf 114362699776136)) (node (lf 9076870067985174806694) (lf 7453376400973216923670) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 116561118134336) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 1080980466318344268) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449927727) (lf 936845485422542896) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777044239291965446) (lf 981879282806915083) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2039993) (lf 819749695282135084) (lf 2039993) (lf 2039993)) (node (lf 66526963769429) (lf 9150621006130030886998) (lf 66526963769429) (lf 66526963769429)) (lf 1117028512710705334)) (node (node (lf 990879889489035404) (lf 1008923973335646294) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 97926681115941660810297348) (lf 8855491092258906521644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690051105) (lf 7305703361494888349704) (lf 53332690051105) (lf 53332690051105)) (lf 3244315))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 8043735265026314502172) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 9150611986836148224064) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 828759099197227040) (lf 1925227) (lf 1925227))) (node (node (lf 5436088337) (lf 954848891969896476) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 131954818023496) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698602707) (lf 1053967664244621388) (lf 14698602707) (lf 14698602707)) (node (lf 7584211025) (lf 999907981276201030) (lf 7584211025) (lf 7584211025))) (node (node (lf 12416376969) (lf 900825487650652224) (lf 12416376969) (lf 12416376969)) (node (lf 12953575599) (lf 8855301941074556616748) (lf 12953575599) (lf 12953575599)) (node (lf 122610245001371) (lf 9150666044325327929434) (lf 122610245001371) (lf 122610245001371)) (lf 7449862207)) (node (node (lf 12819095707) (lf 1026943869403299936) (lf 12819095707) (lf 12819095707)) (node (lf 98530627489893313900199942) (lf 1026920777310109750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564942032) (lf 8191291192222633558024) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 119857237147676) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964805) (lf 8855446061760190873654) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 999876089399148556) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3539307) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 9150611967044938924060) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 9150539933640156676168) (lf 14027448523) (lf 14027448523)) (node (lf 1941613) (lf 828759099599880230) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 14227767307) (lf 14161191059) (lf 14161191059)) (node (lf 12349374612) (lf 123159664394326) (lf 12349374612) (lf 12349374612)) (node (lf 1761367) (lf 8412724220483030745172) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 8781560015069509140550) (lf 958547) (lf 958547))) (node (node (lf 10671579283) (lf 1053952273028038728) (lf 10671579283) (lf 10671579283)) (node (lf 106115288670369) (lf 8265096202707324796972) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853149) (lf 101166881873968) (lf 14832853149) (lf 14832853149)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 9150359765465805717532) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 1008911876090331200) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526599) (lf 8191147084731138834454) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 1062946280693907620) (lf 12214435894) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750395921) (lf 8634103157169387765832) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676909) (lf 936839987864404006) (lf 15906676909) (lf 15906676909))) (node (node (lf 1286293) (lf 16107044871) (lf 1286293) (lf 1286293)) (node (lf 855785096552431766) (lf 136354475212896) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1108007568553951430) (lf 8634058128869695373398) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121147495)) (node (node (lf 85837127663781805736230924) (lf 136348502523980) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161600707) (lf 8855419034664868462636) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 7305604282303086018568) (lf 123710025195727) (lf 123710025195727)) (lf 3178773))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 15369281669) (lf 8265042150715703230492) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 8412697187890150195264) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121098343) (lf 7674755344256643710998) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695903) (lf 3506559) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 125357211287616) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670224) (lf 1008926169741606988) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192090799) (lf 936853188446388286) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282224791) (lf 1053936877918584843) (lf 12282224791) (lf 12282224791)) (node (lf 1556634) (lf 8264961094718503436332) (lf 1556634) (lf 1556634)) (node (lf 12691900407449987498056) (lf 8486511200076538052698) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 17181909238)) (node (node (lf 6375612447) (lf 1080981567373705302) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182403) (lf 8855301946572114755638) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332287299617) (lf 936849886690279432) (lf 53332287299617) (lf 53332287299617)) (lf 3391773))) (node (node (node (lf 13490004101) (lf 3490145) (lf 13490004101) (lf 13490004101)) (node (lf 10994736874783047434250) (lf 8855392004271011168284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59928551661581) (lf 954873077803089992) (lf 59928551661581) (lf 59928551661581)) (node (lf 13355938164705535279146) (lf 891813892027105312) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11879456909) (lf 981870486713761803) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849709) (lf 14630469708) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 1080990361923141708) (lf 14698569875) (lf 14698569875)) (node (lf 7583965233) (lf 130854232637528) (lf 7583965233) (lf 7583965233))) (node (node (lf 12416458889) (lf 981890280943468608) (lf 12416458889) (lf 12416458889)) (node (lf 12819292335) (lf 7896107278036934131756) (lf 12819292335) (lf 12819292335)) (node (lf 999920078253801626) (lf 8634112177562782056544) (lf 999920078253801626) (lf 999920078253801626)) (lf 210014103650366)) (node (node (lf 14966841503) (lf 1053965465221333003) (lf 14966841503) (lf 14966841503)) (node (lf 113812943986883) (lf 8265096208204882935862) (lf 113812943986883) (lf 113812943986883)) (node (lf 1153045214564843680) (lf 7231799293808627335180) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p36120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a062c7b9018942860bb8346a13f043425080e2a13b043425180e28f8b22943e2509b90521e723c7c063011a1e3c83f446d812a11b284cc82b106f231441b509781260b640715027860e038a416c063212d1ede062902702a91ece06287b30f6e230c45a879d105a425e03b800907ed42565a586cf169d424e03782db01c5424621a84c2a11f40f410a4897912e232c846c8d90ef1422e0848600a113128c2e9508786521fe2842c0cf062511b624f846ca10700e4050507f8916018c1d9907ea103018c83fc42907f11ef63de80c4a0fb018c0aa4f878bba3e1a83dc7a1108d41e63d980c4a0ef018c01e8074a0eb03bc16587f8a0e70d2c1a1502b80c600fc21d807685fb0e2417e50178bba131a3fcc063205621d43fc82630026001c80b502b80c61e943e7902a8faf1f2c3eb480190ea2002838c2df0de1209645a88249067204c41947b58f6a03127c3c0c5098e3e1c3d9506f85be1c3a836c0ff061541ae1ee8f68a0430904810506980c6039c04e807720cf1e843d650658b0e13ac2d58566915b01bc4564279811609e2831c34b063941863e587eca0bf212c40987b0a063023c07f82b7206141761198600a0b722ec40c5059849e0c8282bc2db04d941563b688b911962322829c35306391e6e3cd8854915b0b6c45644e389c6178a828c3530635413e46c88659196219245dc8bd11751eee3dd80c4a09b04a418e504b90b2220446f484f9196213a824c13f0639411e1a983a6a08b08b41d450438e8e16bc3be500781fa401a46ac8d711aa3ffa3e0c7c1118a1e7a820c4a501c540fe25885ce8ffb230c3fe47f7916a1fda81ec7ed0f4322d43d0503980ce40e281dc09508d940e601d80748f5723143d5480990120bea81bcf630ef940d639a8fff1ec71db47b188d4a0673d34441503180ae02aa3fac22d07551e5e062809f0f66230c3d44795809a013c0ea478f906603143cb87bc80f31fd43fc878f0f2a1e744188078a04b1edc0624079a04a01e2817c0c507f21edc816c8b5105940ae03a800502a540a604a849f01c51e4e3c980c48f9722d43e550278f9622d43db47938f261ee2405c7951015409600483f8a00f023c0e590068f8f230c3e3502380ca00f4077900980ea0314804879ca0430b9c037833304d91f6645287d8a03f11141f647cd90521fa23c9c7930f9a054a809d0130fe9407646187f48fab23143ea4829918620a280dc7e904214066065830aa02f054c03a90158f8e404e461879ca02323143e0500f8f2a1fe2806c8d92017232c44b4809818a2024804c8c30f65401e02a80aaa00b01bc17388ad848209b23ccc79911593dde0298f76a00712b42e9424984921cca3cdc79b117d40060b183449fff1cf43be4ffd8446075a7a4c74f1e913fee3c0875e9ff3058c2a24ff79f4200da7fac5e30e72139c43e88510a153fce121805704c13fc63a4877c9fdf04fc7f3480d902a235c4064fed81c217427f5c1ff07053fa60948fe786ae0c727f2c5e1109e232c43d4fe3828207427f0c4ef1fbf16947eec1410a2d3f6e1a98fd9828e0c723aec7350eb93f5e3a6878506aa1d8a459c8b30e55214645e88509fab042c1d54fd380b609827e8c84d10c7235c4314fcf82120c2a42bc8d710ad3f36184830101c5187601880330c393f2e12582e505213f2617082909f8f1e0c3af4fc591aa235c4544fc38bc2138e45d88bd10f9136626c80cf09c53f0631587730a293efe39c854b09ce14227dec01f00660faa7ddc24306c53ee61af83630126090c17182909f030ef47c04fb79f6e19643328d009f6f341c32d8cfe9d233a4474984271d293a4621e842b1d213ece7d98df5084e37c27dac7830ecd3ece21e842b1bdd3ec606580cf0b9d3ebe03884130ea210427d6c009000a000424684250a520fdc0aa8fab905e3ea645287cc9f4f07cc2e74fa581aa036c01b4fa38eda221c45e88cc9f43091439945418ea2150403884a708253e7e03884a708213e76387871905be3e6e25880e29f331cb439885429f2f1e143b34f958e961d927c9c3b907761cca7c8c5ad0bc921be461886e9f1f032406b82369f1b128c2704f8b81ba08da7c4c06b020a020a7c3c8c310853e160998253006d3e0e16f86ee9f03025425384688a8f151c39785408beb17d42f987749eff17b47bec5e90ee93dee06585ce9ef3150c2a087510b993dce04a83b71ee517362508071088a0ed420945cb8b9a037c2e54f6f89423dba7bbc06b020e112c0414f758946173a7b9c49f08d13dc6250844908213dbe22484e09edb13e427d8f6906353dae3b6838d1192232c40b4f6984be095c01b4f678b16116c35285651ecb1db44318f6391ae231a7b0c6a508b619fa442c8cb11093d7e1528f5d8eda201445788ce9eb71cbc0fa81f706853d662c5845b0ad53d5e2c385669eab047c09281d09ea7132c26980e29ea31dec7a7c8b71e9b235c46a4f4b8f063d261a887629e8f04940d34f458e621cbc329864d05d209b27a1cf431a4a15346a54f438aa2155c6884f418e6a1d0c3ae4b7798a20d945d34a5586ce0da45bb4a3d94aa0d9451e4f3f89e613d401b4f3d9e7a1a9c5a74f3d84b62ae279dc24705c209d279cc5870b5613ac2b24f378d5616442404f359e6a15442a98c349e6b30c42ad8c569e67316c638854f18713cc617a86ad05493cbe25d84c119e5) (ReplayFast.packedGroup 6 0xe9a8d0c8931075467e42785af10f617828cec75502c6150a7e0c3e11f81466e2d68568a3331cf48cbc855117e1d728cac8510a15464e39e819d0eba1cf445b8f4d0efa46461b5835ea31f1cf43ae518d8b3e462e0ce857ca3131e243ba487d90f621f442791879176142c391875ca30b12f48c1c6ab09054606308860f006d45962c99164a2ff224c463517d89e215ea813c2ff204d45462c49150a0b7416c1c7517b8456086c0715179829a0c828bbc2f5054d45d61448696a2e70c1438c51718fce1db28b7c60d0c5945b6144835ca2d7090c1485167811a021c8b35169811a022c8aa5167897a120a8b2c089010e458e1b39161841a06ea8afd06522bb4564433515b84060e9a8acc8bb0eb9455e25184d701c545563038680a2a71e2c3ba515189d215aa8a7c83f0fc5453604780fd01c5452e02c80aca29344fc1fc5147807e03c421d8076a28b184c34a514381d611d402280a0a283168c0eb513fa13601da89ec5c709ee15ea89dc5751e8d17fe2ff87710bf143ae04e90eb042144e67cb8fb5046d44de0f3832902a544d627b859b0b7a15ea86cc3b50a724362899c0ed008a11e405050df8d6e437a898c30f01c2137285ec1ff0ba13c7630d90bc9e333c7424784991e313c76793848d1e3944be019811f083244b631f86450e6544ae2b085d2a253023c0ea51278b4a1dd2892c3c1077e1cca841c0552105448e7c983eaa243038426f511f8942104a15dc2bb015d44762928154914322844338564a0ef0b74084839b061509fe07f827ea02708ec83b901300cd446e1878789074d44662568418a22f123c440511580da07ec071511380ee4446833809ea21f015405750b182ee42c2886c60d0c55442e16f830aa15301b48545109809a02b2883c70d0e161dd2882c0e109b543fe08484db09ba1c2c2fa427f80ae43fa0c7c4911101004e16887d30ffa063c009827ea2070154056418f83c6063a880c37901c5427616e81ff213943fe15b80aea1fb07fc7cd50fb8dde1bb487cc6130d3543de2ef84c2a1eb0ebc1fb50f38dba038a878c11b02d543be02f83eaa1db084404f90eb8f561faa874cf9307dd439e132801707f1439625890c8a1c70cec39950e1859618e437c86d89f370bac7cd50df8c1a1a6a86ec6b50d35436e21f85df00fa40f410850d9895a104286bc117031d435623c809e80eb00e403a50d389421042868c5df0421433e25084daa19b0ed41f550618bb61494108906102a9432e0aa87c70f7d406e440901a84a3188412850c985d61bba3ebc1550fae0642863c3b50831427e3d08076a12312bc1da8412a107072c07e80ac9e6703c421f8f32a1030ebc1fc507d903e1db283cc4d10e3141d6354889aa0d3210c2614fa39f46098a811c0fd015d405e08080ae9f0b1db440f838e9e6f015c15e80ae9e671bec24884c49e630bac1c14a558f021d9a51ec8cd10fe178246bc10b09b51e3e249878e80f301a403c48d383b6408a2a0c5410a8523460a18f84919f03cc84848cb891e405a17ec2cd05f923260439068918b3cd479948c380e2427a45ec1db20f922d60ed9074916712348404623810e420a03ac06300e901ee031807a80ef018c03b407d80c601f2131c7370c45063e044818e80cf019c13140a1810e028213dc08b04f506460448190832702240c943fb80d20fea1fcc06907f10276043809c88bf023422f43f780d20fda1fec06907f9099e033826684cb019c132415580ca05520abc06502ad054e032815288bb023422e409f810e027a051c087014522be25e8f368a1f1ce4287450d8e721432285c7390a1509fe045827e88c3023423045098e72142213ec08b04f9229e52a8a3c914b0d9479848a1917a22ca408c8bd1021221e45e88869137232c464483d919620f2401c8cb10051f7e46587de911f22d4447485d916a21723f9c8b50fe51f0e45a87c29103230c83c483591862282410c8c31069207e410881e900f208440347e790421f9a43fc88110fd21ae440886a90b3220442c485591022152420c88110811f9644087e4912b22bc44d483f915e20fa444c8af11111cae46b872a9127235c44a48139026224a43bc81310ed218640988609097204c425487590ea229a448c875112121ce452887290bf229442f47ef914a1fba00cc8c50031208e46288228edb234c3b648cd91a21db2464c8c90ed9231e463876c9163233c3b64791919a1db2395c8b10e5500663c88018a17f076485f505780de415a862c74d0ec53f2e0498fca9f93024c7e44f7180e23dc27b7c1071edd11a604a84688167023c05940af811e02ba136c06f04d911ae04a846a88df0254237427580de09d2138c06f04e109be037826e84e701bc139429181260a42209c071082505ae036816a815b023c05640ab811e02aa058c08f0161020e03580829e8f02447a341a78122069a20ac0710829105e0388416882301c420850c38e963fea7cfc3bd1f3d3e260288f889e7701bc79d50c18fda083a85fc089022a06ac0c750bd8c3200da402c8af100940e60789038a1771d343af50078526401a20cc071083142e60f985d2a16f173c2e890b589ee1602859c6b9058142c60b7831c9073204c41c47d391861f4a857c08701d60a7c021809ca15b00cc1f850ab823a00da854c1ef01c5429e1208260a14b10242a250a385ca1bc23dcc06b00a2)) (q (ReplayFast.packedGroup 6 0x4cb4991c07100d63eca32ad323085e110c20d80db019201c426d8f208ca319543968650a65f110c2178ef4a65b106c97c532b88823772994c57b034d4c9e3a892e4a64b1cf43bc5323888212e497d93230ab626fa991c42700d601c46f853218a3e174298fc5770b9d4c76014801b0d760fb298dd09908b94c661d9845ca4ab078492a53178052006c1f553158b3a1dd2989c6b508d54c46427887b2293163c2f14007802e001c8a4530f84060602986c6bb0c554c2e01f807726130f54411879ea60f0c141d553058b0e40da981c79d10520fda980c4e70a114ba63a7834d25d14bfe038806f00d6109421f8dd0a5fb4bf42a4855513294bf64cd854b13ad4bee1ab92fb00da01c42a38efd1dee392c2948920a5f7036c06b807100da17442e7874d09ee151297cc0db0192136a97bcef70c7a3c0297ac36f1fe24bce1c692f1903e2382977c59f033a0742976c2ad06154bae2cf8774a5d301bc0368344a5cf1afc31952e580e201bc971c60b0ca54b86010826c905b1e8c4178429105901e603c8264a5bf0ebc20f83f6a5bb0b5413252db8986427e84f8846a5b312bc20952d7819e033437852d5876e11a2969c2cf01d64092968c24904d91eee03281e90f754b3e27c92cd878a1cca38bc5771f011c4e389876f0e2d4b2e07d8082a5174a2c36c52c98e661a36255868d078a11aa963c8b1112a19ea962c89510d14b0e3598480a58313bc95fc7550e654af627983eca5771dbc82252b983e2489295bc6a10b5a4adc3938723112f225c33d52b78b5a1a8418a92a88a0b1c9c2828262a3fb163c8fe52b186d24ac2887c77303a6443c0e852b58c1618aa959c62d0c56017c8ea52b18d66026c957c8b1107e121a956c7550a7d4aae09d8320a553161c2d68564a54f1b14304867aa54b0f741f28036a15b007c85652a386de48fa950c059016543e604a809321f119e674e8eab0cf23aca3b0c74b0f0a1d82729c7350ab6164c9444e05812a02442cf857e9bff394c70284711bfd394e23984751ca54a7e3a58760a53b48a42f1529b84660eaa94cc233074d4a5e2ca9288a52b1aec3ba52938d361a7435a86ee936f1acc4db49618d861dea4aec6db0e2125464a8809501261abc352895d21be258293bc08f01261afc93b52918ee60b02947c08f012216940a681d4a50b023c0489284a14b1d44852528d8b4246ca945c8750f754a268ac8790a50f035406880950122419c2e8857ea50b168c11681d2a30f163c39a8557119a1e4442a9186936f025404986a70d6226da941c45b0ac94a06274850aa4fb0254048859d24f949fe22d8680a4fb13c42c0527b8d7a0b0293cc8950cf949de12d82c2a4eb45fc33e5273a1f61a624ddcf630ef51e6645887990e0126de4dd90df136d49c67c483aaa4df215445f8f40a16b16b42b35067812a024485a4623807201dc8338622a4db04fc0e751d381a6031c1875195a32a1e42737d1d30a11384e7138e6f035e384a935c2e1048e09ba82bc10924d2090482b875305b60c2c1cd831d02da0d0a934c2db24b5499e02c80aea4cb2c4c57d83cd15d1498e35386cf1136236492552618e66092c1b1525f9e7215442d5886510f6178a92ec08b05921eea92dc24104dd496608684dea4af04241cf830aa4ab045c3db5253811a12544404df78bb6177c6fb525182860c8a927c055249b03fc15780aea4971d143bd52498212491e0f880e2a48b0424921c1f301c54906257841691ab235445b523f86ca0e3a198c06d0661462e27b918a9fbb168c2778fdca47b181c131523ba44a038c0488362a4731cd491bcf4106ca415291ac36505ea3daa89fd13f07ed218682785668e4b157c43087a6866301c42a3432b86561c941985233807211cc04f52318ac61172917c67908bd435e0f090d6a45b0b741c1522ba0f61312914c87f1199489e2f784daa44b024c17180e28f8310e428380770f8204b23dbc0650f6d488e02f8036a44308f414d8278a43f185490ec7530e65486e06780cd0dd90a56164823d052a09ea90cc49b0c6e0fe290bc1f5024205aa8f0c4a723c148562cc83690136121c8a781bca42719f4908c36b241f09dc1ae431590d6237c43488950d8e19ec3908778861b0c54066830ca41b0dd41ae5205a40a0eaa905c5491dc1482623885e0a40f1dac90185af109a3d343bc515b8ed616bc8fe8ff506d6456a902d09d0c013fd63b585491fe9480e27385490a1547f627391fca403178c8ffc87f11bd47f62a490430a16214446d51fb8b421dd28fcc5a122a547de2d08514a3eb1d3c3c08760a3e713dc2be51f18d8e1dea8f7c86d0fce47b67f481bca3d71f7c43d51e98a2a1cc431551e785c60e0a8f2c4f10a29478e35a8774a3c30ef420951df8d7e1dd28eed1d30a1d476e35d8718a3b31e043ba43f3a34212121f4c3e900460fca8ebc05923ab0edc1f551d390aa23328e8c5ad0b0e178a8e7c59d09e2145a8b4c6a322d1473614491cb833a0d8a2b6c5b50ad946a635091a8a39313c428d51c784b60c828e2c19d03a9470e12d862ca3831d541a151bf87c246f62778518a3770f8428e51b98f0e1344300432f86de0cba8dbc8b1112a1a028dac7310c5a18ac02f83b907d546ce2778516a36322e48c751af8eaa058c1a151ad84b60c6a8d5c28906c546a6363867ea34f183434a51a5833a0d7a8d1c78b045a) (q (ReplayFast.packedGroup 6 0x32400d80ad00d601c40368dbb022607840aa87c920221f5405a8da70252036c0d4812d032201240238de71b964b546f685631be6060c0648f3701b6035c0e687750be2173a05ac06b00e201b46dd8113016a36fc0f090cb116902d6020806b00e201b46dd811300de374406c80d7004a069c0d4812d0f7e1f0c3e387ad226e05546f180b503b60d6c04e8dc51baa0a4c14c92571bad1956038806d239e27042a385a90b7a4bec4e3855b13a517b6033806b00e201b46dd841b0a3e17b46f78df10a4a10c46f986551bcd22d602081af0259195609480db01ae36ac98b45ed8bda019c09486548ff311d404f46558caa1eee035806d03051956035807100da36ec2f78df30a4a37c22f6c06b00e201b46dd8df10a4a153c2a992fb14050e86038806f0ea2194a11dc29f0141019e20d80db019200a400d806704760e842f6865507d6168426d465580e201ac2fcc5f91bba10e477345f9885a107c6ed45ed8742019c20d807100d6389c6f08ef5266e108c77643a180ce16142f685a906620e842cd85a10bf20d5c1a586550f7616d44e147bb8bda16a419880670b0a0e842cd85a10bf20d5c1a5865509ce142c42a88bf128e1e6e3a0875c8cab27044ea89e112da269c2748f4107961e6c28445f986ae239c4e0855913c10e86996823b80ce17b42d4833100e222d46d6823b02f60e8432a85f91e423a4c2ee892a8bf3106c038806d25fa10e421f8f111cb2144c29289c0874316a411d817b0662106c03583a125fa10b42128523083e27042898de8874316a4198806d11d227da11dc17b0bfd019e2f685a9066201bc036806b07421fe445a8dad11a6239424c85f91bb237d46de8dd301f20b2c29588e306321eec6e6900f0476019c19283291bca36bc74a85f69b5f05ec4fb45f991ca16a4198806b084a148c2fc89d702f6371a472c07100d616a4198806d1bde37c46dd85d90a4a17e44eb48d3916a16a4198807100da38ac469843f1b5e3962469c0711c5216a40368f211da2396c24782cb063236e42fc817b1d26177447288d28bf305ec2fc4e2b8b520cc4036842d11d310a47168e628ff323a421788e900e201bc3fc84431d711fe6474807100da1fe46dbc4431cb51fe61d088e900e21fe46d8c4431da11fe616588e901e217b40f48db7265a16a419887f9210e0c946d780711c563c146d88e9581b2035c3c583829b6f23a403885ed0b520cc40368db71dea3924716c52b124136de03885ed0b520cc4036842d1c8a36be292892091d301c403588e91bba10ac6f048e9a65a17b44748dae9b6710ac21b8de691d316a447487871b6305ec2fd4daf80e201ac6d843a180e201ac1d08daf1b6336cc2158db69b5f0e8421780711b5d36b60388dad1b6210b42148e2c9b5b01c40358dad1b65371e2ed8dc68743106c06d80c900e201b403583a1116a3a6c6ee8de1083e441c6ed8e9509c13a6e038932e9d2b262c2fa8188916b01c499388b5085a10a477d48b59dea10fc77943a180e201ac1d08dc91b6a3eca1d0c5ed116a0e8406c80c9220e0c4a6fbc43b08863c4a45ac5a9083601c40bd85fb25f222d46e4c42f264527de2d4833100da01ac6e48df51b7a177429589d6916b36d432ac5a9066201c4036806b1b8a37c46fb8dbb0a4a275a2f6ceb7085e27dc32a8eb70bda106c03888b51d2a10e421f8f11267a3bca74ac07108363bd47908435267a3c4a45ac9f70caa3adc45a85ed083601c42f48e9b08763a547894e9b88863ada74ac7751317036c064931d09b923a620d80db01921372473c5530a96274a45ac07111d117b6038878b0f0e22d421788e70bda23a62218f2491cf01c497f8ecf087e3b4245ac7870836036c064806f11ce10a421688e9116a137479548b58f16036406b806d0be217b474a8e63116a0c9419483831e1923a676185ed1d7d239e038806f11d2239c75d85ed1c5123a677a8ef7087e17b477948e791ce01c422183191d35239e1658f0701e21e0c3c3878b01b2035c038898b11ce4d0c21f9013064a0ca41c18f0291cf0b2c46988e90cd6239a783c07100da396c72e843f0bda39624c5c2cb01e21e0c3c3878b01821104783933f131619ac4c74f078f16036406b80712682421c78353439e4a17c4749534180e201b471985f11cb94cfe16580f10f16036406b807107123c1e7818383064a404a781cf030bda3c1a75bc07100d63adc7d9533da66e05ec300532780e201ac6ee8de1084a377a75bc655264e106c06d80c900e201ac26e8eb7085610dc6f3931d1efd3ade064841b01b613742f485ed00d601c46f8841b0eea4c7475b533b8d7a1dd299cc1db04294cde014801b0a260faa993c06b00e237cc2158df8a5ff03640648312a50316249404eb7884237aa74cc755068d195632a892a9c5301c40378eb925fe3ada6dcce9b087e3a626dac44108863c826d8c4411c5127de4fb806b00e236cc6d7c4431c5527de21789f69b57473c2e949f780d636ac4fb92fb1b6e107c99b8db093ef36ac035806f1b5e36e432a8db5140618ec33489fb264e27da6dac06d00d636d40c15337883600a400d928d07d536d62f78dad9b6e10946da4dab80d636e40368dab0caa4cdc6d68db7084a14a46da85ef13ad4cde035806d0406060a99ac82f205a3ea4812800d02a919562ea8654a667182c31653318e621cb42a246558caa) (ReplayFast.packedGroup 6 0x1a8c67d538d820202b29c5c8550a1d2396472850ea713127c2558714a70f13fc0d2857c8a0b14142845385893e11aa996c6a526594c462d793111dcd4e0e6be85491aa94e063a8864ca6ff16bc94e537d878611aa9bdc3bd094e11aa9bcc1a706c52a162a68a84a6ef0e041ae537586ba07dc0d352c78c0e1a8c963537382da151a9b8c663168135866b085511a7d4dbe2da8564a6db221c782536b8e8e16d481b5369a3fe17829b3c0df070542ae04a85150a2e0edc85553658b5e34ea9b1c6650cce331a9b0c73d22b14d7e01289a092ef00944bb535d841a416e1b7905aa6b700944cf50db8e82436a9acc10701054d5e3678d66a6ab06340e953538e6219329a8c4f9006d45563519154a69f058c2a3534d8e920dbc3bd4217842e038a8dbc8551115395672a871d0e3e1a04962856a9cab231c8db88631ca94d2e1e283b70c55092e12582430c59457639e855722ba4c729a4c4fb006d4d1e2ab855919714d162ab855919754d0e398872d0a7d4d061a1933f83ea04840d3533d8a9a4a2299bc4ab0dd93d967b28d74a65f06341af4f659eca4c72996c609236d34d63a286c90ef134be6978d34a64f1d3429f532387020d0a697c6c91a5d4c7e36386cf1b0134c636386cf1a6132462a8855b19214c7627492a8a62f00dc97ec4fb0e653f4627491511fa214226a3c5b51a8d4bee3b8871890f3218c43c52dd8f0e17f296dd1970a1d4b4e2ab850ea59737940c448d591aa1d72341c6090d9e1a0a95bc2430c61452682191ff22914ac62aa8549194d4a9e44a88dd0ef5416e82d8f40a4bb1b24925524983da038a4fbc30513ed48f6354876ca4531a846c752278aaa155c66052158aaa155c663517fa3521a848bf5207909e402c28487270d01480e1728712932700944c951a78e6e44ba8cdc20d0371462e2a78d0ea2df0b9438851678aaa155c2a48caaa27707b411b512f8d4644ba89bc893235144be30391b6a2131cf494450ff9b2e1aa46c650eb85ca1bb286dc5512511435607992daa1971664958508781d243aa830c1df20c141e607990da93c312ac4f047bf81ea1efa416c0f3105940e604392d2a02703bc10850118e8e481a807c6b324293766257912e8f1f03cc3c7439f82120e7a6dbc6a31bb123ee0478db684771ae447d4043808608ea6fbc42f1bed400e36392b6862b1a8418a4fcb81da43527e4c2dd249115b6275856c9f67161c8cd4f9b8d56459a7c8c78720f1232e07b88ca85fb03d417e48c98072232278dc5871f21389e2ce8e2688bb122c22e49c183f22702786c1f910010cc69468330816b010405a4f078f124c1a782c6a324793c0e35092a69def0dbc7f84ee78b1e480a767c59f23153b0e35d916e8577040415d4ebf8d6e469a75dc78321893ae609f90629d6f01349654e9b83f244ea74ac68f1f9539667168e59015d3a4e81d846b09e20edc28d4e598042008c14880e108d5001e31e80069cab1c9c2b54e2d819a033c148803508d538ae25e85e092bf38ac4ad86b712bd38ae35f86b9140938a6044808d09ca13c42b589e49c4f06746d64df3848209b23d9c7b30006004489f439f873e08da138c24104e137b630686b70c593796878818a80f304040584007800e01e26f1c4b103fe173a6eac5891ba937661e8923c9baf375c6ec86ab0d5233da6eccdd71b161abc6814dd78d421a943518cf89bab165c2ca8a689ba7168428b4dd1821a04242ff4dbd8cce36f26e6c7550ea610526e5c7530c1619326e4caf90cbe2bca6dacdb51f65371e08283129b8b0d8c1568fb89b6b10bc6da4dc18eaa14e41a24dbf95e236f63358b469b770f441e78ae69b7314c48014db780d603ec7cd4db181f644226d7c24304c136b6278857c9b571ccc7c98da98c2e00da6d3c3b521a527de3c4871488bb0ec4238845c93c31a4423549d7848e3f224e0c4a9263d269e18586bd0625262e2d1896d8f0e4cea375c1fb07051ba637480e10dd523ee14482be81b70b6c137406780ce271c2a889c080cf155c2a689d6808f18f496e402581b60324036841b008e009447d842d0852398c26d8025008e019c036806b0252060c20d88fb085a01b42148e63084639544c585f491f701b4035842b1b791efe0d987be91d305543e49011025d239e2c484e90a112396427887b0bcd238e3bc8f4f0eb9234e91485e6916b1b6c32848018aee069a32ac35b075109e613c880124b90e764278508804b0e74012433180da01c42a380db01ae473c2e74025804a10ac023402580ce04a4036806b0306011c6e4841b01b60324033804709b6044c06b80c900d6009400d85d50bde0cc46fc81e9093214ac03087d1044e21dc47d85bb0ac2069c6e081af015a36a21cec42f008d07361ce8774825b01b40c3406183d214ac0aa4047825a011c03881cd1b6219540968067008e22d4094841b00e236d4471844301e2036c064807100de018475c8f1b059640e43ce922711a63c92471c02900363dcc8e783ea91a707a492948b580e201b46db47bf853e027232ac04700e237da2f6c2f506ca0e520e6c0710836036c87f8db4825b019c09487ba808f01c403580671bba17b40238df0816b06cc074809e808f01ac038841b0052006c02385030a0e0fac6f3404780d601c4036812901ae009432a80b51b4e011c6df81a70386060a023c06b00e204a432a80b51b4e)))) (q (q (ReplayFast.packedGroup 6 0x530635d9498a9371d44a4d424ba7460dd4125920ca97f0ba41365209881211527b2d3e3119a21fc6c28d051eca16b490454bd96de484c6304ce3971e484c67154bb848651caa5cc60b0c5d52de2049380a67b1d0499e54b5a90e10243a8865313ae0d8aa59c6bb2665484e93186cf0c12484aa58c6bb0c65526e2048652a7b34f64a4d54af89d2116c2aa83cb09721424240883f10a552b63a194a8a9570f2c9f154a9a32e239a7e1cfc30eb9529ea5386b30d4a2e92a53ccd50d4e2e32a52c4e91ead408e0e8902303a93a660b18e98a947116c7e854a189d23d6295bd2b70522527e010803507d5092e12581c528e60ea2a4dd49b293b16442c38ccca937333c2c58d14a933521c7dc862ca92f182c90e549588b64572a2dd45b0d4a1a9c5c750b589d242d2a49d4930d4a1a9c5c8549399de1acc5e35491962a198c57454778c22183ca3b548f99ca0f2c658548d86ca4f8a601c7430e7e300aa45cc210aaa2fcaa44c16d1ef1521e3089426a5a7312c2ad8c2e97ff2ffc2ac8bea992312a42e8499f89ce39ba4cbc99f22ce32444cb525f8b1e4b4a7e8c5891fa1267ea43925f133d51eea3d9476a90f342469385531929497e2a6855919453a3e2088650934302440169426933f32f42a58d4c932f344c2a78c9e93233fbca2e948707ce0f841ef85a5029a44a419082571d1e51dc10180251322267c4cd89a1132e16448d9845b24be2652a43c5a509e2389c0ce8581290b12a4a3654838c121b1433e54818e6a4a2243cc5870bc221e42b4547f8ede18aa793c45b1e4d51f622d9454a8f7036414854798122024c1b05477806e3c3e0cc94269d1f44a40eb81d124ce066406480369d1b3a3478785df1d1d3a362ed85d91d1944a60489128a8eb088c0eb80fb030551ce16c8290a8e30d7474a8732a8df231c4318f58a8db0edc235546b8d8e4c92a34c6110e65519e22d90029fc706341018fe2a887510c35286a70d422e5aa32c4bd097232caa31c4bd09723312a30c6090d9e484c9255447a88e1a9c3508bdaa8bf517c35286a71731517e5ec86b31a094da62d7855126d24c92793c4b91e4d51762d281410a39516e5de86b319c94bce22d93f09ec34bcc3bd47278d8e116c7b087210cf609dc1b5872706c206347ac517f88b6162c8bf88b1118e09dc44a8f4d06ba0dac39054598ca6193ca2bc4af08214fd60ff835e97ab16b48018b9727ea2f52a2ac587118e218c45888950b5a3ecc954818d0e4e1c8c3409037283f09dca0f54538b6a1de2a28c2e90dd94dbe275936ea89f1d1c3bd47218d8e19ec390877aa89b080c0e853118a924c42a25c2f50e0151261e2862aa88f365c3568bd8a88b163c2c38d18a887510c68186b317ad510e35586ad17295106a2086650cd632faa20cd8b0cd233125e7d4410d5a1aa45e754419b161ac45eb40ab80aa02aaa1fc5ad206d50f63618710a337164c8cd4a3b95361ac451d53658b5a4d92a1dc5910b0e3382a1cc36f208550de041818885b70b6c3885435a86a162c2c38cf2a86b35942c88ce8a86730641b78c66a86316b477b542f8ea6185c399542d9ada161c6be542b8b6a16b46a6542993ae0d72a10c7310e5e50829ead3d5023a0d8aa13c36306be0b8c14854259836161c60854238cd22b4aa10c2690cad507e1b58360a83b10f421b842b1e21506e271875ca8330f2428d54178b3a13c428a91cf076e01741f654158d764ad2a09c7510e65504635186a714714f4e35193d2a81f0dfc1ae540da81a29cc2c88a98a81b16642c98cf2a8174eb46c15409871e4bc47f845d786de3d0482d88b70bae3d347f85405a80a16442c98a6ca80f1664510540599d6166454a54038b3a13c402f805b0a3550062d6886711b63ecc9ffcfff27fb06348c853fb86de3daa9fcc36f24c54fde36793ad201a492a95bd2b7052127de35e89f6a7eb1a949f849a78e1e269c38953f387060d729a9d3530a7d4fc69d6900d27c94fbe358889aa7db168c9bc487586ca416a418c87510614fae1368656a56f184495b53b98ef24ee42f053e98d5e4f461e88e6ea77b1b3c3a293d111b24ef43bd53e791b24f929e8c865201645449e88682a7cb1b3c3a28778a7c713a473753e18aae4f7e39e93dd86ca4a229edc36511994f662c485950b1e337a967c755259d06be0d78484a7a309dc9e853d78aae306a9eac36326ee069a9e9c6a716e54f460c68362a79f134438953cd84ee45529c5c4d10bfd222e9c5888aa79716bc3bc53c98b2a22c2837d06f0e3141c68388718a78f16bc81b51498b5e45229e2c5790e6539be39c8e6ea7870ddc91d53c189ee46729dfd2110ef54ef61b5835ca7771d44204853ea77312cc361870ea76f1b0c9a653b587a21a9439c88cd0f2244bc4208887090a0a6c6db53b389ce142a966c3c325994ec6458889527594ebe99986510e26372c4564d458a9a155c6a253a18d464e829d6c6090d9e19ea9d5c10d06154ea6268870ea74f080c96e53a5910e36da9d1c37506bd33de67b86b10d5e2e5267bcbcf0d6633da9d0c6a70d4a2e4a9cfcf5d05514e7604d88cd10821212533d39b273a299c2c88a78a73b164c2cc8ccea73716542c7859714d54e6602b80aca72f2a042cc8cd8a72b08347c2539386de0e3a9c8c49f0bed45863f3881f041a0d9c1b1835d031a0dac8b08391012e0bb4160538f8d4a) (ReplayFast.packedGroup 6 0x30ec1b2889a93a72ddc66b48a99152274c7f78d8493a722a41258fef141621e44548fef141a282c9dc9477132234dca22824b13a6259463d49d39a0a365c25e87391aea2f64a2f83650f323d9436186c90a92364ca5b8d58915322a44e98fef1ac9274e454824b13224f64a2d8fef19d22f0468e89f513a621e46bb49d38e721b1c25e879912ca319a4dfc7510e66139427d84f90a163da409483208f330bd41b28798932721ec46c8f96931f0bd456d48a99152092ca498fef19e6280c43c89911a4e1ce45e58d8722fe0d944b28c70915322a44b2c353209122a612589911fde22a466c89d308b6400c43c8d3891533fbc2d6824b0e7213a44c988a910f226fc4c794d312c9264e39c8fef28be16b42c3900308b62e02454c4e90e7231f45ed94d31a0d21e64d093b928ee1aeca60930d0c5a0664835424b84962cc443c824b13222cec5c88b1690f3092c7f789911a6e331c6ba8d850b1e16b45d5424b93de092c454899115da21e43358b329153092c393cfef16690a5e27c873284973fbc4f7829713224f641258b1129261cf49dc89a1132213a4577855922b2219c44c88db28c21c9c35d92b7031a0664a50856719da16d460b8cda8e4f2c043938b3c84971cf49dc89a1132216b45c894a70496156c3358b190d764adc0c689930eba51dc45c88b7117621948058f4d2802159c832946108b61394665941319a5092e4c88b91294e16b49dc89a118fe326422d90032802327445d87890d7650543ba824b1f7a2f9460b89971e8113060949052852f27bc7f7899127b2517c2608cf3179632f469383cb0e720a5c6c388798f121aec3ba8bfd256d0a5e22d84bb0d8e45fc45492c30e0220ec14b91368983517c9dc89a11322130466c8c9f289606340cc88788983517ca25818d216a219443d84c10f121aec3ba8bfd8392414a260c5ad17fa1554a5785e10982341a5fecc8f28ce33225eaceb918092f1e75c8c14976f4ff485a4b918b5a163c39e855722b2219c46d93ff216927be7f793b9134226449ec89ef29262e446938b9f1a4634546258ccf0e6a0d9422d917f118e349443188930d76484c95b8d21031a066460b856d1a112e464f7949313224f647f78bb7172236146368cef19722f1c9a383cb29192ede39c8cad176e31746048d64972326447f793d913de2f5439c949327722684a25818d03322ff46798c3f1722302639e855927b92ff622d83cb29423f444348559132e225460b940a97ab1ce4a498c35190a2e0c65d83650d76231c95b8863031a52825d5cfe51a092e065cc8c4506ca231c7a68ef71d722fea4f7c99127b23fbc9dc89a1289606340cc89ef294e2eac5c085ad19aa2e9464d8c4f1a6e12e41b287350ab628f25d5cd1d1892324c5ce87350ab648dc75c8bfc97032e0443c8c3b19b22e3439a855b27bd21e62d6845b09724fc443c89970ab6305c6994b81985e31fc5be8c9f08b60d9439a945493df26447f7944b033206349ec93b913421ce44f786bb236a2e0490a8bab1aea516c6728c631962523c5de89eb09723efc91b94771a7e4afc60a4bab89d22eac426886321692eae9dc89a10a120f24315935b28ed2e065ea945b13223fbc39c93d9170215545d58c3d19d24f7c5c74bab9fde26449ec8bd528b62e042aa93b9289606644f786bb236a1ce44d083cb09723efc6168c17292e350c62a8bab246e3022616cc2d18ce198c6304c339e9a5182616cc2d118e3d344499461177635c491b8eb9182530b61b28bbb0cc62f025c0c739196a2e049f08c3297ab26447f793b9289606644f7818d134213a435d93d90b5a42d4433886b10ca22ec42888df10f64f94a5e91b517aa323c64485571e82525c5f14bd58b5a116c5ea860b182e4acc8b385cb1e512f568ae8cc293df512c0c693d913de2f546ba8cb10cd635ca5ead2150b5a42d4432887b0bc2518c6828c8b0cd6340a4f7d3d92896063461694430e7251944f78ce90cd6339a4f7d3d90e72510ca25818d185a51942aa89a1079612e47df8bd513de305c3358d42982f182c3a883a10e6613e4a6849ef8c1635dc4f78c65177e3504a68923709f2487c60b4bd5a7b2510ca328ce317aa19ac3308d7097ab2f541b28c64a8cb320c5c08c3319665194a6bc36529ad30b627494430e7216b485a886710d6219442888cd10f630b4a5ec5550a1210cc2f04c2da97a116c616836516f552f6801915d199132eea218cb9186a32145c18cbb25e70d948bf4b7796ee52f264ccc9b18fe4bcc64c54d9869a0c72a6bc6c705ea1e62a6ac8630acd534e1b28f66a9a30fac7b4862ea99f268401b947b01b24fca9dcc149233f097c1904fbf8aaa467c7df4fe5879612e42aa8fe511cd3e5e3a385af27710d661ac8f9697ab2efc22d8bd4a97b51f468d548780b20752a25d487284e3ee4010803507d618ba6b7c6c72699338ea2193d9118e224c44d88ab299e338ca5e946529a235bc5dd86c7289553469098bbf0cc22e02a67d443119a21ac44d88d928aa16b485a845b27ca334aa18c9d706660d72602cd19189e50c460251e786c6479c1af543783e250da9d6c3e50c5d36066b18cf11b02116c9d654cd85b20d72454c8ab1152402c7a691a924221c82a65c6c70e921de2846c89b21195326254846aa56f0d8c1af82e3256d531e1e58fbea98b16a476754c38c1652daa26c18d2899)) (q (ReplayFast.packedGroup 6 0x1cd486d4c25973a24945f0cc5906ca2eba2d8c7271fde019c2d8814d06423ee40ce942d1ada06345e986a717c20d9483e8eb9184941f62d687491dee0dbc46c903710ca1c7c7ab506b8f123f341d5504b8aa2175a749c5a51d253fee2c5946e9f7f1d443998da98c2a36a265dc4eb119a4dac435836b265e159a393c72719762cea7cbd42f006d3d96278819d17562e9265dc965197605343518321049e3ee40ce85a50e4e1cdc28e83c91e0a2b74558888906ca336c4584cbb8e4e2cec4b28f650ac21c9c56e8b1115620d942c48cba9ecb1c9c09f83211f7206745954f5193ae19426a0c73d033a167c1af836306d609dc6a04bab9f720d7c60b8bab066a0c6a787c05f07da00d41304d89a09614ba6bbc4e9117222dc4328f4d27fe159a46ac73d11a93586821936111b535063ae88b9116e402c7a691551ffe11642d4857e982b15442ab8b9a9757067476785c923cd2e962788c088e4f1c9c2d88ba512ca35da393c14d063a0d4c393814d06423ee40c68bab124a16b42c3824f0b4a05347f08aad164a1ac46c48ad897571c9c0a683211f72067439b8eb91fc22eac5de8c63182a358435883650bae48da492c55112492eae7f086a315fe16445578d410aa22c72393c14d063a0d4c39348839e0a116c44188630ad11c9e3938fef029a0c845a88fef1f7206342c387371fc22eac55d4d898e6e0d944df879110d6221c2b38f0509ca5062393c14d06423ee40ce87269b03319c1b28bc097572b945d58b289aef163c2ab8cb5172236045de86b11aed3606351858f0aae32d45c88aaf1aef163c2ab8cb517221cd49ef8ada9a831cd456d9237158932d639e819d06be3ee41b5832102521d7445c88b7109e3d342858d771ffd2e964b289a3174a16c475c8ad715820dbc5558365293a31de39e8735287e2c3a5dbc38305d60b9c32845b18b623fbc0338d7d176e2f864b28c76976f34b439c8d8d17a61a9c2c783651136231c46c889328c236245db8d6d28fa33ea5dbc19d06be0dac8218d5509ee1d4460b49f3881211322d8cfef167e25942d849af8b5a163c7a68863176e3fc24d0c4f90c2a504a445c3d1111636da2d8cfef0b663ae42d8479789f2487a2d9c6b10d462f622d8cd411fde26bc2d88bc116f22d9c1b785b3138516c67f78d41135e163c39b85b117c230a460c89bf10d642d42d9c18d134116c65a889af0b1e1cdc0d48cb506be0d740c682770e9236041b2836f11361db4458912f206e26444e188d9100e222404685b30b62093c4f9934d05520a947828db70da61e5a6c0c58f18ce42d4434889522aa116c622479781d601143cb4cb5935e163c39b836b1322093c7dc818d032e0e0c17582e70e92270c63383651162498c81b88891ae216bc78286511a860f3c2048cb49387163c2d690b5209e3fc24d7c58f033a167c1af83631f72479c1b5827706424fd40948ecf0afe11644d789c316a20d948d34d4192ca3fbc6a08d269aef16a4272918c9a832ea46298365174a1cdc4d18d1d0b0e16b444d88d91dee3ae46034d33a0be130a65dcb2b19762c0213cc3d114063264287423f847e0b2413c4d258cb62ce2501c73714052e9635886a3174927ae4f58f049a4346dc6db4d1986d6342268ac0c510e616ea684c74709d616d4430877c99df162c1b7936a99c700c47874cdb9602162c5954cd5a4021df2667cc2d201a1dfa65dc45b276932c63c08f48993304a482c4c8986ca41f49514c6d8e9a3fea630c24f06352f3e5e786a10d4e1a8c5e84c5d910a3c1262ac5ad0b5e35023dac7b5106e1172627d2a7185b181c33e4c17a4c2509a604c59f033a46342c093f5192130166858747278d2ff62c785871a2d2f561e793e2978f22c430392789757419443589be973b317c1b28bb897030d947b54b77a2a22836962867a8a0300d4280448188b61202501d3a50f2127f622d83d111ce3f44429818d112a4f341b1499f87a2267a4fdc3d127c527be9d08cf693d7218c44149e3a24a10624e9c5430a8a12b42e749cb87924c324e3c0cf0ba1270e8fe8bb4937f1a9c9ed49afa3fa316a033c067134706744d0cfb9132304fc19049719ea21d72492c74122bd22a606f84da90f313e47b4424b85ea2b5a033c92511524ee44d0824b132225c435d88792932009c01489c7135e278c4fe818d28f61cf422d94a1277a219c4fd91590c160e840334971924a2cac4928b3b124a26445888965124a524c4c888a9049625c4558873515ba4bcc58049718e7a524c9ec873519e22f246378365118e1e44431889322b252846c08f43031a52d24aac4f908020f1a492c8a9049626449ec892512aa21e44e58b9113d52556a2189551a322ef42ab897112ca318a4b8c735246e2f1a4aad4430e6a2e445d28965189e0d9444d88d917a924964c893d911524ee44d0824b124a1aec43c9499004e00a40c6947b06ba0dac4d1945b13861cf42ab89550f12462490681c912e20c747a08397116e1c444bfcf4d12c125564aa873527be25fa4d1c5ad17223ffc4d188d908b621947d9492593224f64454944313a627bc39a86c7124a2e7466684bd0f3225946244925924a12f457f49258aae1cf432f9369277226844928b1d165e51dc8cb89be93df346c5df855713de259463249ef8e6a4f7a4e9d44313224f644548b9112ca16b439a89d3200651ac22d88d9171a) (q (ReplayFast.packedGroup 6 0x1c64837906ca42b04dc18e5213966a239c58d5201884e4caa8dbc62d0c1e1844190917f826e00da5becb830aae2df2884c7352211459e02c901697172e2c5e585551751457e0fe818897832f2c2d68bc0a26f129426d512f8946136a880c6f10e25412e8258b2915d6198c591504b8b6a16bc595503391c62cd4594943510c1400601289169fcb0ba413749718e7a25c2471c73d11c5350e2d78d42832b06540e74fdd8eaa4bf26c1cac50b5a2b1a6b8c5a51e7e00dc09c85169a1f4f646878c7098a72b843318ad28eff1dfc9258d710b5a360a61cc7552001301ea458c06986b30d461c8c530aaa31c261ad2d30ab2155c61a4ec7844e17fa613c745184d343e6338d0e9b933b8476383891d091ece03487b298cf319c2d68c70983330645fd8c0717e63f946104d81823e1cca607c73d181d088e0f985d0842f088c10b4d7395f22c6c2a58b289aa33f9458d4d419b922bda68dc59f0af5343e6228c6718a63f9461c4ce38972338a681c0a703a5340627f857c99ef17042ff4ce58e6a153494b4c798512472c63c4ce38796155478a4cb5a09e15a263cc60d0d720a2434b869b095611a41db825b0c6131961b1835d032e3cc2628c3772201310e2d191528607029c18182c08ef340cc3bc4c41988215642a68ca69883326c2a98d0e985f30bc2a98c4697fb3d349a64be18ea2193a5ecd21703052f5e8b5835c929b00944a64bd5833a16025e7c72f0a292ef60bc844e93d727ac7ac4ba7819a032c1c14b95876a1052505c4cf09ae48ea4fec6070cf509e64b282789347162c68445b18cd2199457b427984f23ae40a683211f7206740cb8ce300ce3f742d18dd30a3a268c279805f0b61268e0a683211f72019c7ee92170b46147411381831eee17fa2d8c5d3299e038412193f284f325942d88279162e33dc4d18b950e7a0f442ca8cb529522ef24d1c9a30e6e0d944fe873d14160d946728595221127f665a8595160d268e620873d07a2165465a94a918c509e62d889a3174e350413c8aaf13fa2aa213cc6a30e6e0d9413c858922112efe26889f284f30d9457f86a30e6e165413c4ba79a822b6c4fe8ad49347268c2d886070d46019c2d18ad71a822c3c5d38b8d0e7a116c3ae88b9116e23048058f4d103e19a48aa867b16fa09dc36184d106ba1c4c1b582ed1ffe2ff41c94ba7974e162c57d4ba786ca1a8c39b91089417162494449fb8ea6193a4d1cbcf0b62268c50589fb0b1216543328ce693f72e9c3328bbf1a062f5c4fd8d72977f1cdc5df89fd27be2e5a5dfc73719ce2efc4df836520952e9e5d3866518f227f46214a0b9416199468d858b19ad2ebe1b7838c974f19946324a0b941619945d34a0b8e6e4f7c3328c5093eb0f445f045b180ce168c2d889ef225e44dc8b389f517b2282c6ba84e9175e1e2c8af8d811aa12ebe89b8c05175d27d68b385b1225e27d44fe8b0a93eb459c2d8912f00ce44dc6028bd50f16168c4fa8d0122be360626b84cf0f1608b42d18775220e443c95d8197278534062d8912f00ce44dc8b38c051a3a2f56033913713de1cdc5ea8d01096613446c089fd17323114a6b8d0697ab019c89b89ef1b0227f45cc8c4517aa323a680c7371b0227f45cc8c4506ca226c46393e311b2224c1e4946113e634026c0c7371b0233a413cc79110a209e28b3c5b1225e2c6a8afc6c10ee944de2de8ecea25f019c3c190ba9ecb089c3004d5180ce34763c5822d0b4618024cfc36f1aa116c64f78fef12ca16c44d18c05133e1c9c39b8d1d13fa2ebc5ec4d1d9732337462283651ec9267e6c0899e8b631cdc6898ba918a60d944d18c050b6234724fdc36513f5317662e8816a097215413c4fc7a9aa231a7b2c5890b613a4e0338d298f0e34a26a8c6c705ea3d82607c7470e92303a694c5a30ee932ee41b884498f71d2c7e34bd586ca2f52430c7470b6a13ac430877898ef033c2e94c2586de3d8c92e4c05980a16242c58cd8980b34742ca8ce897fb16a49d34be1879e323a5d7cd3718f634141b293d0933f350c4cf8ce88e4f13a42758d128b6316d465d40678e4e019c2d88b3697574b147ac45b18e4e3fbc03385b11b1a2f845d585870b1e35a45d78d2897c3155c2a88be11a512eae39380670b622eac5d78d691fde36340a683211f7206344928be19fc235425d7c5a509e206747138581095205347494bab80ce3fbc39385b11b1a34a45d580671fde1c9c2d88d8d196a34a25d5cb911ad12e7644d93e68b6325945d785b11fc21c9c0338bab17f916c62d88fe1175d16c65d785b10e4e019c5d58c250d4e3ae45ce8c0517c244ba612cba117222ee25f0c7430e6a4a242ab836f18ed2eae0ce84f717552ebe75c8bae973b30145ce836517222e825d7c5b10e4e019c5f08f65175e1daca12858718be412c69d4baf97c23d942d8872700ce05341908fb9031a309489b93d30d4e2d845d78bb906de342289bd0db1a76316483e8c0a97c316c43938067226e2f843b5858f189a175c6004be180ce1c9c2d8913717c21a9c5d08b91196a2ee25f0c0670e4e16c489b873517c2301489787430eba4a2491b88b7173a26bc5d051379a8a342e2a88d0aa25f30045c88c10980b31345c88c5e97c316c43938067033a3ee41af832106d604a46028be1225e154465a8ba0980b1cd48c38c04a25f1c9c0338be106ca154465a8c4ca1b7) (ReplayFast.packedGroup 6 0x2f52616c6a3185923ee0ff88fa808703ac0214f9b8b223e6a5fac59f17e9346e35f8d1aa3cb16748f24f4b8e9e3d2a3c9c0650f254cd60329334a27f10d401f8076917b20b42148fa9117a0054002913ea4ab022492a53a580a23fda9d0c73727dd4da62ca94c6a6c301741f55041821641029afc2df24894d6e10685930bc541c6838870ea68f4d1c6cb86ab1a094d1e35086a51a0d4cae2d68ff0a5fb016402e81cea5cb037406f86ec9d1b37dc7468deaa587059c1a252c182b60d1295dc40f0dc24e02956c72f024d266e01b8131033213ec4cd528981f602ba925c60f07be18aa894c6330c5a183c1f5507d8b124f8a836c72d068530c62cf8c30a0cf191c3995033845a450280cc4e90a1935962d485fa980f1d4c3294be597ca301a0e2d04b0389350e2c890da9a37184412a862c9a1f50ac6a18d649863419c68d8036984f18449694bff806e06641af4a3d89f20f1a4cdc15d024d0a5e3aa8296932b16bc51e497786be07c48f3494d848230e20e2c1c50d7625dca0a933300be253412b814d0a2e44a439792e51e7d25364bb894d1a1e265c3a886bb2666095ca0a805f0c160fac8da840d2702194c371921f04d925de4a681c50d762ffc0a691b31a5225dc9af8025133615444ca4bff929a07144b28bff0d7630c46948c35171604fc75c81d7180e080c1b792a3102a3d34613934d0b521b0c80c906d23c23afc033501982ea0c72618c6bb1a5225bc4a64c2f985e15342ac8c309ffb05048e7494d929a343e35d8d28929b343c4b281c517fe05340eb894d12ef1aec0e2814d225225dc4b48ffc92ef146c39889769ffb0f9c8bc82571ae125de4b4851b0c6213d47b4496987be13cc28d494d840625dc4a6935f004a0d9482d8eb912d13dee36d86969d1f1d4497e4d0f80ce3a3c4b281c527721aec3068d0f0c553546048809306c5343e7bd83eb076e0ee45ea8d0f20662be45858b350b5a35427e8c6bb22193dee7bd8d270b2233627bdc58f0b2a33ca469c6b3097216444694f0ba5ae1c4a784c13f03ad3a3e74780669d97025495d4e8f838a2ffc35d860d0c5618b412f8e8f21be3afc04982e50d861b744b8836b07d60d7c014819701c63b0e09f8ffc9d1f18349594e8b833204dc0ea4e1789461742680c58f0bcd3196235860f256530663288be11f3d2fd60cd8d0097e713dc95f4bc197c23a3a4d7c0e12585257616c82df0d2d07ae9598ebe838b07ac0e2896518c922a606588a885474b5c89b41eb9d721dc40f585850b46019c3bf85a50b3e25945ff813f039e06340cb82a28eff1aec4ae42a3a582173c30686bb23b6136c5d387110c561b0c1e4877f186a25bc60c8b8b180e2cfc1518b3492df52442ab855915dd1dfe4b789af18322f043bf49afa31e524445c88b7109e3d34473934d158925be687924b11c50a8e1b285ad20fa3b2c1518e169073037480c4371a5ae442a0f5c96503d60b74944830a83d725942cf85850b46019c76185a506ba024c12182d906160324067932b1d720d7c0cc80371ef60eb4761835d05b20c2c08680e51f12183433b82ed0d764d1c75f86c30db646d4315873307920ed439d81eb186a36d45f941eb92de07ac6878c1915760d947b041eb811a52443ae88e3117222dc78c884f1e9a239c3bd8461249607ac41c836f06e125be1af818d12de30649568f091e161774745496f8e6a52443ae88e31fa222dc7a6877b135e2fd4925437186e225bc3de53478c1a1aec9594bf586de4f7c3598bf4a657183435d92f380be18aa969c6bb0c594b0e067830a9f9701147e552c18d761b749c48ebea55b349c6b292ad1fa14aee1db8036a56f0554006888097ff25945ff52ad9a4e33cc1e58cbc9e33125478c52a78e22133c9095297878611a2819cbcb06ca4a9a632d29706bd2ffe632903297cb2ffc2ad8be490f321e495f50338d7634a431590330c1a019a953d3d919e632f46938d650d6652aa60ccd0f27b250cc1b78c210b5a306294bc1f11d72479a43ccfdd10f14a2675c8ba6a06731e405480a70d7634a4a0a808f0c5618cc307861105620adc1b181992065309e3be8ff1184d49e60fe818298ef032c63b5261827e061a8e0c1631872470491bc2e704dd484e17586f0a3af12b420951c38a564952836c547132d412e12d8990a0673e9401b84db01b24402746c4211be1346e2cf8d1a8eef3b8477e87771dfd346e27f819b1a3653242c04d1b8b3e346c2be846b03363e92632cc6507be1aec6948059011e3a3403392670c1a032406580cf206611a434d828f1ae140ce2d2819d09e215f48f392c10ba13a36632825b22f1319635d8d2923ae3a349998c650562019c36d8ebe98cb1aec99991d71a52016486f8067014e095415b83eb236a48dc90f8c649d1b475c35d8d292386019c3068ebf0dba1a6c316906d0ee2412402c831907d6475c0338ebf0d86459c02c83c91d6e0ed41dc926720462f5406580fd031a0d6c2e78db52066412c61a8bf397ca0dbc7468aee97cb2f945f5855717e5412e5e08abd269a2b4a819d2ad132e412c8194bc191b2236c42788bb231e484a4d7cbc1231e22dc930836f16e22db44d78b6ea4c32d7c5ac8b9116b9470e02c83eb0d76183c8e151378e3244dc388420182be0802925cadd0b5a2b6a836d16720d9485690a8f68a46f1c4c26d80e1094219446e5826ca0db))))) (q (q (q (ReplayFast.packedGroup 6 0x575430055db883a43d2aecc70909c1575e80a807cabab1dcc38c55d38fa220cc1fe55d19f56055aae7c52b07f95736156830e82d707ec0b550a9821242a2ae5c3b108bd57263098732ab8f02040874f87891e3e1a95bc84710861f2c95b55c580d6041407155c383ba0b344404f71877a3dc2911cf932445570625886ecab7f033406786eeab7b03cc03b55bb81f21bfc26355b985ca12ac34886f0ab6f111cac155b58c7a126c81687f707f2005c02355b3856e459aad8d5b11bd610a478a55b1883a108c6fa55af8a6214dc124416982d21d542a155ad875e4862ad5c1db0a52055aad4c48d0bbe109426355a782261e4aad2c0210159568e02f83f08c47039c31154ab88e252aaad0c557166d567e574855715dd427e079843f213e131aacec159024d566e0d1835eab331b6ca3d55978f6e4cd4acac01507ed564e1b181f706b9564610f85feab1f163c2c98a1aa50f173c94380e2ab1b1acc154558b8d6a257436f8710ab134fd42e84a2f86ca0d9c517558783f20d7aac2c1052b07014c041558188663c82abfd2b307d115be2b794e2aafb095c6f6557b8b2e16646694ffb8d4a3feaabcc4ef282555de2d18227237155d61a5831eaae711143264ce58e823392ab8c09501264372a7dc4e70a9a142a8ddc6bb141b1e1c8fd493d927a555449a49e787c253ea4d9c5a1237526b64f389b30b0e26b24f3c58b0b22279a2b2c45b0d4a28342b2556f86ae52a2ab6c08f01261dbc161556b8b361dd2a27cf4d289d4b1e39b92c68ceb00e433a872110261e9a91ac6ad246955a604d84869da7023c049927a8acf13ac2b34ea39d4618ec769556786ae1d9a949c0d501a602540499292a6370ecc249842108ea4c6c1fc5565835a0842ab1c4f70b05548e3059522a3b31af48ec5561826a05740c3555f8d4a166444d42af855e0b741b181f701c55576540858f1531556eaac828506b9556601b81a506bd195632a82c0aaaf1834019828922ea437c1b184ab034a11a2aaac093012a437aaa9c28904765546161954f81fe02b2aa6c6a12901552e18d831d00b654aaaa4c3690b26226aaa3c5f70ee61c3aaa2c5bd0bed550e2028544aa83424c327553f85020d72418c83107f9426e84d9418aa7b127c26e553b845a17eaa97c4532a5e452a89fc0f3227d489e69692271af954de2ac9536aa7332dc9138c96aa6f156c68f5535895e1152a99c4d50e3154c63718710aa5f040407d845487a701241e9552d8c261a5aa95c289051e0982a94c11d1e19549e30a8732aa4b401418d5523848e195a968c2e725a154866c08036aa3f0a141b1551d86ca0e32a8dc6bf2a33096c99955178d7e18b2a8acfdd006d4d7e258935ea7eb07e49fa529789ee4a5aa89c06301e20b24062551189de3fe63aa8ff8aa1f16b49924d898e8e36243be550d89ce1d1c82185af0a923622944c59b0b46069a026c04d2511542e02b9016aa1313bc8ce54ad8aae52b2a83d28d0b42541602e8514aa0713ac94155018d8e19f29e2d3c506c553fe25894ec9ef7184c7bd54fd8b4a146aa7dc4ef0a29451636d9144800f126c0035309807e0ec423a93090e43039c03b471b8d421c6c44a867b0e421c747b1471b91ba22c438d877aa9f3128420b54f7a69a4bc495154f58bee042c2fd4f1f8e72165c44d4eb59e3e3ad431b8ebc9e3f18ec31c8f1ea9e753c45a38b530cb22d32a78d4f1168a197c5a054f18cb619945a554ef807a01daa76c2eb0dd953ae01c809c9107162c44154e9822e0552a73c11703215396254857725a9538e25492d4a9c315840d343bb87760fb2a6fc5290ab9369e2228da6a9bb0ecc24983f8a9b700e403b54d78e861d045f34123824605aaa36c49f28d9535600f803307d9434635f862a9eeb07f47ba42e181ee4342123c24705c209b2a69c4a7077a1062a68d0a7299f0d2402d831ca98f112404150f7884a43daa60c3c50b0215f4a42862e906320c436c53e78d6e4f9a9c8c5bf272215eaa5ecc5106ba425c1d254b58b2e5202a57c163031152ae24584c4a9531d343b24d618aa23582a47d48f006d52762d084d10f0e17daa4cc615081a194a4a6c34b129a4702a47c133063952360a38518878b1cc42be8581078a5322a45c4a908d14e4e1b39392a8fb04fca3a547b8c26193a9c4d3890dba1a52a3bc21d06fa0e8aa37c4670af551ae27d8544a8cb0d2418e546386920c6aa2fc3050f120ea2a2dc05f1d9547061a591c0978f1cdc5e354558a9a4ed69da918ea8971aac58354458d421a94584543f9b1a50d63578d04a8670a341408066a85b3ed43b3878109c14b7e24c92dea84b123429492dea837024c17080e2a833124c1d983f6a817111486c53ff822a07640c85113887211d488953fd8bb6077c80953f382423c323e0c03b0f810f4e1d7841f0a0e0f4a9f7c69121d54f9e30686969b5b16746d653e59d5e0ca477053e38d0e11aa9f0c0f100ed4f7e3099174a3d747ac2f144ed822613b429753dd9dca18f476d53db88b21a5247bc58f0b2623da715c5911c554f6699d8066a7a31b0c47149d5925616bc2d689d4a79b0f8498653c78b1e155ca0d53c386d645b29dec6bd0f120c1438853b59172213c98051758d7245d29d3c6bb07c24ad28cdc6491fc91efe1b3919a808301043df482d891a20b278cc5a91e313dee35a8f7a93fb1a8c4fe4bd58b3e) (ReplayFast.packedGroup 6 0xb4e3e18ef685a30b4c1688e9c84eb3cec13a82e927cd387e2e693309bf33ca47958e1f1bf211cc3114145826a051401b556583b25592923c10b248d40f601f903cab9f1264ae7508181ee4202ad4c0f72b514f2e3a393caaa031a84a8055038b16540aa89c08b2a2503c6078807ca723166c9c853898d6a4e2213cc61f04f1458e2c99162a633124c98c55d9821a5762a9dc78b2a75584e269961286a30d44b1355db891a576aaefc7512c393fce1588ff2a9330254aef4311821a0c42390c0390e414ffe3a89498a7df12ac9f752df8a464b7a0d5c1ab27fd506e037941aa8ef0d3ca3b517d8b3a45f2b1bc1c12c6d443635b910ca28b1ad48a2550789de541a9f6c10122954e9603593a4a67b1ce499e4c4f8d46313a667c6a3199d280e3578a028f331ab43cc45d78ed6175a445c59511154ebe2cd93eca30b16448c250b58b1242d29b8c6bb275d32b63349370994332842d78cac9dbf176476f568d81fa452a7fbc05b1fed55960749564a9d30784a74568b892a11c42ee845d1976233aa75c29929d556c6036809103ea3d4a2b8c1f7244907260fc811d039215c2ad6c2e50d2245aa788c4212b5937be39783449bcf133435d86e1080e4eba21ac4352b6210b4212841f1bd110d621a8de7087210c46f74de79e2210fc6f34435886a3c4aa99c14b027236a29ecd1392595407e1da901e9397051c8d9450989ca1cc44e585089c4f16a4713480d901a43128ffc59f27b1449e35e9126a18316bc97847c3a3fe4d6a2f0c78906121aeca9944e389c61e6a095c4e70e82155c2c7875d278e22e445b88bf109e215c43f94fb260214bc27685e10092076c09580f70f864302087c081014e043ab44c457218e1152978c20d25e15a1e0a283e30a315a16935835cab83182c971864d05d25702b41c2690499465639c9194a40b1e2c2d1920523455a061ed8514a6a71d4420493529f8b1dec7e28700aa77168ca9d567f86d21ab43c85247894a491aa44d48923ed59f61b48790acf712c483852f19dee4bc49c94f218b2a51526f8c09b037510d621a8f209b2b1e246f84d939b2636543678d969b271b1c3648d92abb31294aec56798d461ac45ba56778696523c0a1831c9ebb0da404d85991eba0aaab3ac59f033a408ab39c6b32a9159c634d869505ca1bba2a0c4f1251a16f489a83b728da15040b685feac1b162cb0654898bee52242fd566f8c16504ab36c19d284d09261a1834505ce0922b35c24706ba0d8c17381f7070559a61a6831aaccf0d5418d4bab88b62eac33d480d89de46cc28a805d07da0ed40b88544865b203419655eb8d6e57aab32c24f20a1598e4a69462acc305b41d1565f848e40141ae44c5891a13128a4c54922915976470877cacb715443cd55f78a9257dab2ccf1d21b9595e2ca9036aca71e248f14f09aca63c2245ec48d117959560ed8210aca7167c2d18de2aca30da41b38b70a3bb1ce48ee522f892e48ba728cdff1ca15926b2492651605593e8928410a4cb4994b2483cb15e159360a481371b51592e02e90e8ac9336ec93256478d8e30b2b22c10520a64bb2b21c49f08d140f621c87c1a7fa40f4af04115822a1f02918c49524614c0eacb848d260559060e9805503a158fe02d805703a94d4608f9350ac7b170c2ff84a10a8d4c1e3c3835304664c1ab1dd0a324260d727cbd21f1f2d43468c090d0ac7304740d35637823a07b40d35635a24a1052b19c4ff09fa3da2b18c78723c558be34d962d89564b52b15c19d25de493c0e956298062007c13053578d720a241614bc78d462f1a6b4d3571ad1589e3a78764a647057c99151738f121af48b950f38dbe43ca9d6c60b2759533ea679462a4a30d2c928562584b2588e0a48320a35f0d2c8d756218b321db2b0dc163187209a4b0f961b09f210342a2561f86960c6ab0dc34b2c365862b0ec615081a1932b0dc05b00a2061ab0cc0370266418a61cc34b1871585e1348fdd2445585620492e2a0af518c1a483a5074e415c1a05613846217fab08c59714b9490e04a84a92485357e3b783a49a7b34f42d78d5e9ac731546b1560f9fca1a5a6f8c305074910d6ad884351be1583622d83150ad10eee35a8ebf07761a52873c06f21cd582e2898320ac1304dc8e3539d86d21acc9ce539f86d21acc04d8599273d520e3509482ac0f0f8428c873126195816396872f1f8134661b1835d031a3462a60cded2981580e0cc83630562073a404c0f510111f5e08b87d6ac031cbc60455ff8a9a57daafec2891ef557ee2d28516abf302bc0e755f789ce0f442ca850899234fd464855f5803e04dc81154038d720a2434d414f829e500c19055f384b2053c190555daaba165c2c98d26a48f0bac923431185be1c24188511781ee445a917c3b1245d57c637486ef09561a6aaf7c0cd04d9311e2a88557188d15c62b881a6ab9b0b64ae652ed85b24bb2af6c247115a0b0aacbc4292b790926124826ea1cf090491142cb85961234213863b2b76211c81687f721cd420624681db084a14a484080112b2d42062129080abbf12ac16f95c4a103076c29495dea03b123420e9080808f40744148047002e4862af5c60d0c6157a60ef9252abcf12a42bb8468a38712648e155e58e62049a321c6430c961cca833c64120cd3e1e0ef8f86a8435084a1755e38a6e1ccaaf0c0ef00ed577e99a83f6abbb)) (q (ReplayFast.packedGroup 6 0x8bc1d54e6395f22d1c32e8b4c825b01ac0964e6187c21d7c3b7877123d139762d2851c9c9f51a498b45119b0214447fb4c158c2209043164bad982a2eb42a68b9e9c8f013c0414e458dee1bfc76c4e33a88236349b18d969c3702449244dffa4a2020a6dfc0db063536f60be83208b6336f42d88dbf168936f65a98dbd15f137ee25392971f3d036e028824101b6020caf780cd24b637ec3a980c700d64494b3b4dfb8482014406d95ef0106033492d87530c6a0c9408380e50196031c7c4969b1d6e01ac72786411c8e0d2c75c96cd052e1ccc7a38e3318ee59dc1b196ad1c020eb472d921b284e1bcc1498e5d1dea17fc70d8f19194239142d68e631bfe37ea70dcf2b1c363c5a72eceed08431084ac04e5ba21a54aa72bcf25084e3caa723c0db00a2020c72780cd24b6190412095ef2d361d4c08380c700d60d2cb6682970e663e547234e4f8482014406d95ef0106033492d80c700d65b52723cf3f1c86265a719c05101b6090471995ee9c8b07a429595d12b9d3826043808d1c11191e0488f5b2d9a58e224ad5d302a9036e768864702fa036c06e8df30ea64c8a06dc051092a429c06d86bd0c8e0904734813f026602040358d51006e100c22684cd2836424c6d882c081b7036c0a882411cd2597c836875300a212548538647026601ac6a88da91c8a3804a014e459b5200dc201844d0c9a1294a7644959cd2125495a90050d6e096ca14471b8d8e1c6a24ace690482191c0bc808101b60544836849523363544a904495a56a1dcc3b786b7282a11346e584a50929390e63b85fe9c374074415902d0f56211c89994ab1c35192624d83fc8c8f192418e902101b605443234d8b9b1635ac69594a119f138fe39b87391a5938ee24584730986417c0504e3985ea284271bc6bd1f21381e3328ae29bfb168428e4297852e54526bec08923851c366be8d8f1b1a400c6b640dba162036c7684649a0c609c206dc0db0c8f41b4727446180d2126c81740db81b60904028806b2042401423084031aa2523a230cd512da9036e73480db01020144035864905d2191c2268df3094a0d2c839831d02f2118495a910d0ede1dcc24ac4df29fe17ea230c64720e6192422684a505d2090485384612b9a0ae470090fa88c30a4c1a5844d094a18d420d8d5121fa586407183ad03ee1bb433b86b91c0243ec7f9849508c238ba24ac70d1cae125472e470d8932124c730446188c238e471b8dfd1c7e38ec2b1931a88c35b5c721882b1c8e1eac41b914308c2158c70340db9cd20904028806b1c8a112406d9331261a429c386894d04e11c369a493810e123b4a06dce690102391422484cd09a20904028806b01b6505485386bd1cb60b9c8109005067242f418e9049028e49ec384870d2daa19343ba8e0101221cc42c185a6a4f73b4c99180e29cb7090406d906d115a09b41748e5aa0db1d4c8394e5b9cd2036ca0a8e4508920144853806b1da65b54727c24706b9036e734824100a2036c138926b246e0d2c75c906d1b624c3493d90a69c8b39a4120805100d611348cd871324d222b42018d512c3138ce0b790628093141c02483d69c23148c7224e01812a396cb3b4dfb9c0203b407b8dfa9c0338cc2618847109240b43f783f91c22393c70091431cad5b5e1fc8e44ad9b1cccb0ec4ff2c394d2685284f926915b2611385a303a1587627e80369cbf155c58c4e5b8786487a728cf910ee64b72701c7312c3937fe6ff8e511c0611e472f4e338f5a1ec4816884b07f2130c72d85df1c6539a673481792d993b461208e79a46e5a12734c24100d63544b6b827106a23ddc7f280db0e2653cc95290b102665b22708ced11cf239a470885df2ac95b662a68557163d5b5e03584471aa2597cb6a86410ea609041a596acadab1d4c120864d0c2a59dab69c35307455b461b783671f095b3e5a98abb05ea2b92b66d0632cbd5b2e24886fb098d5b261a58184aa431d4c6e5860b224a54820bac59b0f0613dc75d874d0b7a05d42a156c78c0207cc2fb56c58b1618243628564977b46e42688bbcad87500c2559174a80f1644a0356c19af616bc6a955d7abae0552859c28921653ca67948a710b2633c2b5fc1a52d7b13fc09356bb8a4a53a27a7cf411e9e4d32b5cca2b0cb62892b49d6931f312e0e2ac8557170557beaf78082aa4301ac0279520a3e706842e491f2ad6f16642ca8a5aad6b154c2ac8b9aad6713dc2a15397a72e165c2ca8a72ad6305e40bf831c9e5b1194b584ed79e5a1be476b56b18b3616fc2bf511b81ba032c0fd81ef223620e2b57c0fd27315ab6399831d023e488ab55c08b05924092b54cac715a2155c5604f658ee61dbc7b25099a6324264a0c56918d7e5a4468d92a4ad4f0a249f351718f7e164c8b856a5ad4a33ec3598bd2ad4b1ac43578b988b6716cc5e986a71b195a8e35886af15515a8635588c6865b0cb41c7569f89de1454a889509076a475ab4ec4ef236654440a283b50a29138625284e0ad37040c3dc5699895611a2b4bc2031f0905a62e28168ad235a44315569582ce049aa11d42315bd5a4e8eb933082eb05d42fd5691a3020974319568fad1e1fb2a04c36f28115a3e3e594e880eb039c03a562789de47da6b2c2031ac94e562c99394ac3b049c6d44f298b22166454b487b841a4e4a3e1cf1f10f61ce41e584b90aaa47742f381b3255d) (q (ReplayFast.packedGroup 6 0x523e2d7855111c533e63598cf8a913418c1a5948791a20c6aa37c6a1168551a67ad8a58a7534ea45204ca586de50e4995820d194a32bc7678a60a42b0d9c78f4c83a42a504a63fc4f91f7d297690891f094b3320c52c8a5c93eb27d463f53a1954e4e8450b545b897a432aa20cc5106b950eeb1291ab03322da2a0bc19d234a23940ff91e69acb3e146b29036a7cb16a427785a129124a329ecc59b22a54e861b493a099471e1c39a889b1ed640d446c82ed0b524d342fd86c30ee61c42650cca10b5a16d465153058b5a4c129d4c59917c54d8e1238c18a08b1e2c822529b8f164a6a63fd6b718fd48162ca8c8699270d4c52dc22d250a4814a9d4947928e324c52d535f85ea2eba649c5970b1a324a9a8c6e50dce038a9a4c0cd09b5449e085906a844b449c2d28224a6373c647dc53178aa216aa660c34b1fb1321661b8cc1194a2e143a083652901320e2c68599190529662c58a5894bf297c2cc85931909297e52f859114b14bfe28d832109ea13cc12c8253006d3e2e0668f8aa5f3405c30052bd829a45e472e8dd300be4af28bed41722f94ba615f82c301fe0c4a95cd12d25b13c660d396392c520c8200dc01b1e31144600d85109c37006c70d46478036191a952c01b2d994a6600d961c9c07006c701429780360a5a700c01b1c014a5e00d93489c9f006c727528780365a727fbc01b1fed49ee00d96ac828b006c0a2526f80365a42930c01b2a65491e00d92468ae3006c2b85249803659da902c01b2409491600d9658a487006cb0d523b803658ca868c01b21a1489600d9242a447006cb0b521580364d426d4c01b1b513efe00d8fbea3d3006cb264f9780363e5a879c01b21e540a600d9028a393006c91151c38036516a157c01b055d46de00d955aa337006caac5181803646028bfc01b250d45ee00d9316a083006c8205175803652f28acc01b291d455e00d935e9863006c6184bff80362ffa4cdc01b1335085e00d8216a29b006c8db4ecb80363b2a8a4c01b242921e600d887898a3006c6284d71803635c2505c01b141541ae00d906aa157006c8554dab803636aa87ec01b254943ee00d92b8a12f006c84b509d80364912817c01b2449409e00d923a9f93006c7e450018036409a7e6c01b22993e7600d917a9f1f006c8ab4f6d803643f27b4c01b21393d4e00d8fcc9e8b006c7ce48d18036234279fc01b1ed13c7600d8f6c81c7006c0714ec980363d4a01bc01b006d3a8600d8f3e9c7b006c7a24c9fa46a2a9a5b4c8f722e916ae2d584e294931d042a69158945f28bc524836916d127ee35786a3191527d62cb859514b1277e73787232901276e3a1948093ab1ac43518b86928f1624b0849418cb62bca280c0310a0124de147835c92630574b5f492b8166248602a8057064124760a691cd2ce9245e12783289227327c4fa8cc09213006cb0e946f006d0f160d283c491ef006c78e48eb85ea2a9a472d6250036472c8c682852c3905261b3858d1f8d04b600d814922fd01c63c393a880db09a44fd4029821a424a00dc01b00520d54817802880d7139c8ca4029928e006c1a98fdb005224ac0358071123a155c036891725f236d2036c01b1fb60d4c0968029125623dc038806b08aa12cc03647f586a61e2c94c406d80e201b40358453030e06241e48129040623922f3c8b9109e413477343a19dea3abc31e8efe87331e2c3fa43318b263f0a112d1e300cd06061cc8774825b006c036806b044a060206cc59b2c61035e3678c4e819316748e4406f8f0e4a52013c56108d1009635c8774803704b41a58025122e04b406c85e700360c6448e83e1121223aa00dc12d06ae251c00d80270bce0984096831901b20e8448e86bd01ae032447591cf06622834101892b046e3f7c397873113aa01bc4ed943b121f1544271406f80e201bc32d8653126d0e861d08940921351746fe8f8e91d701b403590008f7705ec19045e781b22474194c14706410366194899101b10ca606c83292aee036409f890f23d21d0c036806b1256163c2ab875d117e21fc0c182030bce12cc8cd4329a3d20ca44a0891305ea242412d83a18cca24c2194d0fb01b2243c194894687270dbc8a4432992261d0c1948203044e24ac2ab875d1182207c1b78392865304fc3dd40d9a38647a406c807100da2504490865f26620e8449b40d9a3d2243c2a688eb23864bfc06c80d700de01b47508e3d06520e0c76448eba3d2470c487812d122601b403588eb06ce165c4ef82030712060c09483192492153493794faa4932484038806d0a8e4cc42d483a1206a53c434f862c93bf243c8f48913238623ac1b3807100da49242a69261071e20547a6934d1fe21be42d4854713bd49861b78912a493244c1b3905aa3d343ec4a35015a02a53a28e1c90f025a0d5c038806d00d6466c268892b1f1e060c09484530792251c2ab926f24bd466e038806b08a943ee1ab812ca003051c0c1412da1f600a6035806d200206240968029063504b60a3812ca1f741247c790fa805301c403580290036115422985f50c520fc287dc06d00d606220c0c13f030142c60ef82109c934f94724506da09208da82fc59728a940be97494a901ae0324036806b24c24f62810d52b06b940763848454a00716842fb4f5b828e473a795c5a123713c961148d029e33587478bc28f06c53b4602e94869cd3) (ReplayFast.packedGroup 6 0x2cdcae9890f1641449e75c821f224e53446928d5f0cb62b840a487590e6a3544b5c950506ce3e14a3b889b22120dac40b95471d320e54a8495112b5e0bb47f295cd250d58462d485ad2d662cb2ae9d5d3166e16bc59055d39a4a16bc4d355878aae2c4a9acd3592a8f196c692952f8aae2c52a8ac03500460982a82c7590cb65ae41068ae0a9a3196c3578b049abf05241ba8d5e99a31664668508b80e21dcc26885f72d8e170c84554bd846646e2a3bd3d116422cdca0290daa7a3196c69289a71a862c129acc65b1a4a4d067e18b2e9abf0d3c3c48d951abd449e32d8d250b222c126afc34928c651941d394d1195b05b419f49a78cb62c8a4a0ccad128232b4578437b8f12357c388421f934e052410f834f1aa20dec25287090dc651dc820906a86f7087c0a493bd069e269c9a0837b06fa449c32894d128c54d3e0c28189009e4d62893cd510942449c07153418292087c9de87532681269e0a4821f069e4d3c1bd837d1cd21b848b994cf28c6429c4d34e698f1235447a98e6901c54d3e3a9821f029245cc9a0c34928c653441a0532386121c6294ec7310af542ae2c4859515fd42862c785951601271e06589c68c9b1b8432650738d6a1b6c387421f9982087a7d5c06726f137e63c390028bcf3a8490e421f843e05242f38df91f5607fc6a890730dc242aa839cfab03fe41cc20390a1235d41ce6a8906704d6269a7d5c34b0ea63544839834103fa09ac7d590670dc24282855c6e320cf17442e980e30f0e08c437a4df98292087c2f38df920ce0dac8558149043e179c6fc906706d652f44d350ab9f5652f4850c2690ea64d3c326506786961d4c6a890730682057c1358e011f56115406d816f2ae93eae134840327a1380626684d501c5054e2c785af0e6a231c4669037253a3d3442b885503ba054c9e54dbf82fa54ba087c21701c6400408744ed8f0e36fa0a9d4fb09ce4c04276852d0a5e054c7d58f109bf3301c3c384d11b7f191c37095469a3f42841a04c07adb2301a685cd0b1a3d301e58685511621191e6a8878709a2584caa395912681179e3a9840902c654542f3464186fe0e04071461586820d141bf9114843f330410f4337aa0a42aa10fc21f2ba61d4c0a486150dc20cdc85e85d103fa41ca19bd5d3043e18540a486e30ea61b84b278c0720ce1904134834b1d721d4cb27961b1aa24c8c18e831b2492380407181432c96191c06d90a709fa3a341af83630526587419b8ff31bf2042c0c44c079aa2301c30b8dbe8c2b1d4c4d3826927a21854892864ca7a3354492449a78ea63544328864f224a185c924421faba6087c9e889a702921b846a896332b0e59329e8c21f0b52574cb0d93d1134f05243c395d30ea6584413589a72c2e593c326567f8f0e1dcc2f4870ea1171e1c6a88f8f01c6422c3895429a67650a2b3bc9f50cd2596658185951625585e134934f9aa236fe30a9248843f05243a98d5129ea4d3c37086e301c60d2c0af821f068a36fc0c4534f82921e1cae987532c2209ac1a5934f2c2d577630b965893f757744fd8cbea4c3169439892610a2d59d6ac18182acb31cc430a81450a2d269e3c380cf099e269aac3d06709e231dc2e98f6d2b0d59363a99459180e13cc1da91f6ac67168439886152a0a0fb48fb561d994219a49b2d365166d4b76071928909ae4b72b0dd5cf2c332bac2a68ae8ac2f1e1c6a894f52a8e133c071821f030a391c0c4534f9aa24d3c0af84d7099e038ab08c6510c9e1854b2790d301c2033c4d355ef825a075aaeec9fb0d4a321aae9c7531aa2490aa82d5050a2d567eae7959eaba31e1c1c7838d04060bb4aee54f58f0e374426b95d529e9573e334855916253f0e39e85870b5a3f0aae6c7730ee21c42ac0cff70a354d3e3c39546a6831b8c07151af8dc2101c32841498eb20524a794de387b600da0a4cde302921d64ac04de382921d642d884090eaa058c2f3d0a5269e4cc427b864d1bc646ba0a4c5e7243e05243328ae3164e0d2c9a093c19fb22c629a0c4e70cca3ae451485970a9a0d9c9f48b08a62f161c98b45e7a78205243328b3d164e179c6608b189c0f0dd49a093a28bcf0524ae68e07069e179aae6c20d0696413498845e78aa21d042f3875ca78305243328eb9145104ae2d7812a82931d64a79875927820524ac0c5b12a2b058c6a890a508121cc49a78c070b8a170c13580e31d920204904542f8d663d720a4c1491aa63ae46608a9d1a5615342cb918f1172213ca7d92c18252418a0a4d4f102924f0490fc78b069e08cc430c375074d1bd62cd86010bf61704764414996421d642d88eb915be288c1b38735243e2cb42c68149031a464439a936b246a4b04a3741498b6a13ac2c688610dea0522960d1ab1565487e5118d51285e2c4c9608269249213f490f52c18696165c3a987351aa24b0418d8a492a2a59fc559542f89e2473c8f2942f2ab70f6c0a255598b2e1624546553384d2301aa90c18d033a24946b553c19d724f02a8ac25904a652aa09cc139006d52f63618970a7832cdc6a894bd29e20d2c18d831d2a4231d40948a9d0b263f64695855710fa4f049ad54bd94460d2ca788d5106360c74a9094bd2a29548602d875306ea4e8c9068343023a090c99f8da92549545656f8367063a04a47ec9187162552f63558b02a9574a647cb53c18b5216b4b6093c11ad5)))) (q (q (ReplayFast.packedGroup 6 0x101ca768d1e80db0524305862f00da09ac6a884510806491a135c1492a360524305875302b6354413786b72c3e315c13580e101be45ac12b825f248e4a940198faa84d71d4cb27826a98af0524893961e84d7372c971826b0dd909be0a4860b0ea63544999862b1f26491a036c1491896182c0ad8d5109b209bc35b84df2436372c03684032491312e25084a51b95138692c8fd509bd09be26c860b1aa24ccc31583dd248d05a690d84e082b705246a8816902b649bc019948882b7052435d81691896056c0388f910f0e1344837826f06164b5c6f68c47988e4432625c1490d76312c0b44c4787ba311a137c1490d7605a4a67946528c6095c099919c82d3052435d8d5104de492c0b48a859a3605148e34797828a374a2f3c4b1200505a60ad878702921aec0b4906f0e323544137924b0b4258cc7e786008a8b17042fe44cf803e0f9c267961082d3056c3ac8149038a12cc35d826f249616846a881690a8a0f2431587310c22051428d45458e6a0e5c50b8ae721962a9a267d24b1aa218ac398872d2b0105a626784d70d76492c6a88753282a52cc305805f150a038c2f384ef02d10eee4fa86632af50dee44d955f0d4e2aa2137c26f0292096c13781490d760cc6319912900ba471a137c759029207140ad87870d761cd41988df104de008c3079129261a4acc12783c906f60eecac586dd21be09dcb18921f0a8a476c25983972c9515162cd88390616174ca7a437b82921aec0ad87871be20dec8ed8711099e58ea1bdc14904de008c35d912902b61e1c6f8837b0fea26bc83884d725da0d721cbc7350cc62ad451290cb16090dee0a4815b1be21aec3c382dd06ea1512137c14906f609bc9b086272ae909be0a4815b1be20dec1378d5126b652c21a3c4d7099e4452137c6bb0f0e1844137860d0e5a422c1a38397254e476a1cbc787072e0b742a2c30b135e135c838433182c6052419887550a890cc63cb860b06f5056e62b814902b60cc291bd26b2c1d480e14882d9240546766a8919c82b71aec6a8834b246e097c12b815b261a0f748ac5237869618b4928815aa33b43f4877d1810c553f961f0945c85b71b7496a426f84de3f9416d4f0b8d7635443198c2721f93a668a580ff1e150f161f286bb1aa218b46f687312302387c8388e990ee20f144e950e382be0e0419f4e9981ba20e4880415b9aa254440ad918098af052419886bb18974ad41ee94b3188f35449234a858ea61b8c135864e94f3311c62b854d189525bea498557294d1dde5428a78873b463c88488b9073a529a2a2c6bb236a4c3c2a2930d076a0dee35d930d21de18b2198ce990eb205240e286bb06f61ddc925896f21c61cf43ae88bf10fe0cc491b8ad292df13bc8ce91d71ff10cc6198896f0b3a5a7a91bca1715d648dc57750e39b922bac2a88aee9b93156c94343318e7a198c943961d164628942d783308eef0d2c3bb4c53a7320b024b7d61d26811dde0a48d512a0a056c3bb918104be49423bbc31d02921aec3168e9906f646d4a82825b02be058c4b7816f02da438c3bb8dc918a51dde35d862d049e4c345ca92b312de26bc2e887770eb2071439a870906e236d486f82772c972a9c50b939f15cd54163ac81491d320dec35d896f038a1cf4a88930d0c5a527c02f83eb129a0ed4b25833f06d659347c48f770e261b0ca82564d86d606240f88237021636d45758aef043e2ba2b25c26f01b63e2c0c45633a8c6519409d8f3eac3b198c94384b916094d063319341250d50f63c4836b072e50f44b8437b9d3205241bd8fdb02b61aec1a787891aa246d4a679465230205b487183a686f70d3ca31825706f6585e1ba833eac233544319862d07ce4602ad7c11b0641556ea2a8a1caa231cb484555099e7e183c43c55058eb2265c4b8535b82b63cfa934cd951e0d491e12b92489b2b35449de9173248e3652845c34521160d0a91bc5af26b50dee91b8fe524d20dea9d8c61102894c3e3079692a50f198c59c508b982a48da74cc1490d765054a59908b00be182c3a98d511d3246d4a4b5223819e037c11b508b8ea605243059415296635440b1922309de54245f989d303fe422a911cdf10291449e3058d5110f1422e0b1875324460d1a74cd24b0bcf516413485e69be35054a59805f0d7635448da8fbd1f2d36262d087870282089c72e86012676459c0eb4d5f86ca0d9c51c4cd589ce4fa2537c59514dd334e1e586b31cdd2e76352845b27612d062c7859119a5243e8e7955b23c9087e27385af0b1e36248fe8cd5025205449874149921e052410f8941250e08c41018df1160655dc6af8adf09a21e1c39a8b4114460d9c2cc8e9921162c842a68b130b42400c50691e30b521a7c5ce8b42a11755dc511859906ce35443c3912706d60dfc3208f8521161b749e3c6a516854a1e6a884d10f0e46e42ff87732cfe4fd47a284b120de419c040834b295d3a6610f8df10292243c4a08b032aee288c2cc8d5f15be0d9c268918f2212230435286b3103e2d0c55993c32ba137c66af865b043e2b840a48941121e13443c387590e6a55dcb5c836729a22c142cc889b0eda205c45c87e7231e57441b5835d06be49ac0c68e99134e153458a85a11e564cec1018df11569449eb428e98921f3ae410f9127166e357c56f873d1446164c106890f0eaa058cb0893c7162613bc1a58248921f) (q (ReplayFast.packedGroup 6 0x1cf43ae88b916fe1cd458b955f15f521d65f382a500da1d645768b25188230bc4cb85590a9a21d2592c2a517ce2bb4a0a83c90eb20714592876b16fe556a592c06d054a2f9c57694b304ae505435d8b250f0e31346428cff0dc619148b58cb695db52cc12b8d5115d92c966a882a50eb252cc12b9415079207149cd8b2515db52cca0a805f0c161d445764b258e7a465c4ef9301155a1a9c5924cb786ba3ee40fb8bb696ff0da41b38aa490eb2dfc3538874990b1c444568c8497cf0a94a5994151aa21aec036878904ae31345f38c850dc232961a992511ec5325e1a99158990b1c3c6d38650990303741bc8bd6989b22b4a98826c97cf1d4402f860b1aa2095c576cf9322f5202680293fe854b1d642d882a52c362022530c6bd057e0b044c5939890eb1cd42a68be716fe4a9c6404809854a202443a92e30d7a4d04a118b2106de23546b085b5166e2cb44fac7872ad521d65768809854a1cf43ac880910ea325c5c28cbf0d4e27d45308965240a32124fac369296921d640482a50e7a2c4c590875d1172213c9b48b0290130a9433489d504f21cd45538ae915d6285c2cb8a492cf90a96152880900da1d6439a8ca526b6573c2d895390d7a34a44fd89f514c24c1c43a8c4c994b01b43ac86690b621af439a959f157a34a498389fb2cee285ca11887586ce5b441b7887490130a9403687591aa22bb440485b117da1af49718c37231e0dbc7a788b7118223543618f4d103e16a4aef8ca506ce48545304ca59e9e1b0c82d8baf194a0bb465b87870e2120263ac85b10cd60a9457682931aa24b8c9a0892f12662d0ca11836f1e9e235436186d32bbe20241b38a23242b04fcb12832104a6266a404cf411182207c7a7849d20b62ebc0ef880895db01b43ac8d510cd216c4971942315d22af457a836f1e821a8c46a88b9116e48542d48f4d142e23944c58aed26562bba626cc4d0ab230da9adcbed0ab230029a0c06d15914b8e35e8d51277a45cc93483050f121b8ca1e83a9043a4102953c36f06ca1654b4b8ca2a4b308b403348758406328a152c8750549251e6d4864e90eb1d642d8806d128e58a480293ff081e21d4acf878708d63ee489a81f725123c643ba813f044e3d946c8901703ad21d63ac85b100da251c802840f27fe58a41b587511aa221d49288fb9284607dc8c78971070622e436182dd0c9e573430b8da900ae4a9c92c487586d61d642d88d510cd242544978b13168624cc55986a724a2508c7a78f4106ca21d491c88d50da21b4c45c88c11e3e077c2eb901b103e0bcc5d7525186a60de4628822f20d5251e1b5873d0ea201b46a8905128460c84099813f028636a47df84f7128e193c36189710ef6573c92c88d8928f091c1b181f726f10a964a3824f0eb216c40368d5124a2508c1ae835f04ee091c7f9916b04864ffc20780dd058e1b8c16c95cd254e3c64152959f08d644d2152d18f054a496445c52a780ce089caf7525995e22ba450b89d524290a968c788c1103e22dc7a688b9100619a484a892f16262d0c4998ab31e9e3bdc95183650d4e48e415482a50da2077c78f85d701d6406a928cd510f120d4c7b183a5115a103a4a3c9470641103e370840f0ca13d8e3c48f630749251e3a8806d1aa204cc09f81431b524144a11835d1f7e091c27b864f0d8642549a68f4f11b2573c4a393a115e142560368abd0cd22b227b1c3a7043a3d4a6c8c05700b6075a67fc60b25c60ed4a2c426f84de197ca228b4e84df09bc6c886a519fd3c862c88f63279533f61ba83a298974a642bd426f8d421aac67e406d998201b20adcea10f2d05265938f21161101b60ad806d0292587c1a5894d04de1adc374921b043e3bfa137c06d0292587c12f825702b609ac6a8919d00664922036c1490ea601b40ad8d510696587c12b825f04de1dbc3b986b7292e45641df8dcb25c6570417486ed189617da64ecc9d19523c84646421f843e1b1c84a5247962a197c58c521fa3e242543bd521ba37e197c58a854d164546fe58c854d164d449e1d385fb1ed21802845d135272211aa837cafb0b32286a5a5c5951431059e56a8ad719ca2b620a9d3330ee61dbca5c8ded0c0217ec22295c080db056c0a48d5100da09ac845834b063a05240ad806d2c3e054c06d8167025205bc19f836b1696197c59c8b1523fa2c8a0a9c15b00da09ac0a48d5102a644841f0960508ae114c2508fd520de278a890ce5f0cbe54bc59c4e5f9cbe2cf20a9c15b00da09ac0a48d5102a6422e1f08fd504ae097c750948c9f573eac571506fa37e04eca844fd59aa218bc190860f2761311e06e80cb061d054e0a4961f02b601b41358c4702a52d2e7ea8b1882cf35443aa834502ce54220a9c15b00da087cb0f814904be095c12d826b064a35441a5894d1d721cf418e9159025204cc1ee919d0d3e2d2c1b5837502a6229c32f86c716722c548088b2296970d748b58b4b08ad3f5659e91fd164d3eae32f8ae0843f3f545a7415396821cd444d815311b2197c7d58b39043e2c8a0a9cb3d1632054c5934fd58cbe2d227d5cb1120862c326f8cb49160a2cbc59c94951629347e6a88f3e9683347c32f8b411671347e59e858f16312d2e066912084d709ac3ac8d4084d719ac3318b4a80db0524135806d07ba315e6a892472c3d01b6135815b029201b4305862f221a1d4c06d92e30c9e) (ReplayFast.packedGroup 6 0x2bca506c89328c10e5e05987c3072e1d643cb47c39aa225041ddc25b1a36545ca58860f238e01740998036872f198c0598397144a166458243978776198c059806d072e3f6c55a8b0515962b8435992388777198c05987c3077629bc53e47c38f86198c059873529222ad45128b05072e27ec1e586b3273a41f47378459165e139c89a8b228f87198c0599491250e2ad45128b0513f61acc3e149fb956a27561b48a24872f10f421b8396914f1cd43ae837b117120260ae930e8f2f07144a042a598a60afa0a4c58f290102ce6a880b3029257cc152917904a6133e7508fde854b052405982a50eb2546c2d886bd141a42547ed942313f6229c1b38a16829f03f4160414981661d646a8814f0b6205242d2814d22f225a412f8f3f0332408a0a4c0b3029e05246a887590b62051c2d08dd312d2133c190440d8b42272a0a4c149054a28bc0a78759016601b45f3873514be23343f28841081a1d0ca408797118a051c8e7836f194240d23cbc759029e16c430595790165103652f8bef16aa2fc45208be3081a2faa3adc5a50e0705344b491790a2e133e27a8f3e881b026c1b484bd230a432c22c845b07922fa406484f10b3a1604094818d0379053e15280b300da1d646a8814f0d760714a0a94b324960f9c1f682571d4205245178aed081a2af43cb841129ae1d640e2873514be2024a4088c70d862ff479a43ed87da2dec3528b8687db1a9c3598c8a829f02cc4ea92bd13aa02cc548875b02921e1c2d082a5099e01b439a8a2f141a4254a118a9514b2053c8f2917d07da16a42e083b528122edc10194290c021c0c3284a9586de3592548c2a50292133c03680b3152209e45c28bed186e321c91c836f0b1623547138cae95230a940a484cf00da02cc5178a910e8651a4a404a91a7524422522cae7142e557c57a49d5854a133c0338149145e229c84a48d3918e3d3477b836f0bb63e12453c73528460dbc5779395142d133e4ea8b850d4e32fa152c2a52a362a52152c8a7054a19ac33480b31aa2133c2a98bc8899f229c0598d51152a2a5c469860b0b4235445228fdf24964ccc267872f1ae20904a2c4a7197ba29c42c58a9097bb16642c68ce697932d1454b8b2696cb2c2455c90cb14512a5e305875109de541cb1383df1c9d29160a08c4d1cb9234e15294430cd62c246428a290b324422453ca952a3602cc152866b0e6a229c21b8553087a156c6a58bc919e23f8454b48a7854a0524a21866b00da229c5e4806718de307c7949238914f0a940a4866b00da019c7949443114e1cd444d88b91e822d945ef8bf9148a08344694a97a1962a5a54ac2a50cd619a45a242a581660a9454a8b898b4225b254ac2a52a362a5254dc6bd06ba0b0417f8382952b0a9433480b31aa2052454a825904a63a849a09423166e0dbc2ad8d6111aa2c842d485ad1f7e2cb42ce9386952b0ca40594a63a402377c2178ef293b704748f342a58166276c8dd82a493b7052415280b30d76492c30594b300da55e412b840d0822276c65b86e322d5290e0cf959c93b710443058bc126e2275c4548875976e0d72404c60b17824dc49a4826c881b038437089af04da1c4c2508650854b02cc1528d8900ce0a960a480b3081a0a922ebca8d0b1629b2206c6690b421cd47ad89cb2682508c5118b0316422cb45bf89ef19dd0a960a486690e6a0a9421b843d0ab62a545e190cb19d50a960368669081a0a9451c8a9b14a62a54a0885d724710a9633482a51abe143e1b48b72881b1cd45b08bdd1486306c6af855b041a234c5fb43998b1a3382152c66915664d045a18a23166e1a9c3a18e5282933f6c059c2a52a3602cc57480b310ea19ac58c40b390ea0a946a88149016620244ed806714c615345c4839915ce1654287439999521d4427c840d07312e262d182571e7e04b411381d703a23adc090818294c72b4c5f3806d154e2af457385952471276e4c8880990ea05240598af7142e165c287c06d0e6a2b4c55e836f193d0e66ae0853e816721d4059806706a6168c8d1839905ba0c3c07f8ec2816721d40a48be70e6a0d4c828824f154e285c0598ae71eba0bb494d40b38292143c1529051142e2a9c12f887515de155c57380b309b2026c25e8e1c8a1f21d40a482a50a1e2e245f388091926019a404c06d17e2097c12b87431aa2298c592836929024cf49a28ca906a61fd440491588a1f21d40a482a5191a52e4a4f83c917122f9c3058d510a1e298c0338c2f00460c846418c9c8a1f1654662873506d24e744ef845908b615349a28cb3226a32a20a4c875054a01b4335855919960524287825715c62ae456792390b2e1624a138a29033a2cca287c149054a21d43358ccb0ab252e41e4949f13b6143c2ca85892cda339a287c3210252466428749db914e2c944ef414993b615643358875054a33fc0a48257169e509c584818d033a0f2ca518b32829319ac6a894b907923ef4617802307723efc0a44cff80ce276e43a866b164a0a9443a866b13b6332e34f8f3d2665276e335887513b6321651483691571276e2ac866b10ea01b44ed8ace989b089c7b29167228130be1f5936100b240ca5f3cbe7198a1a9c5c44be78d421ab45c34b258b2e16545384875854a546c152941507921d640e28875164a2bb4b0c87350aa65ad421e8a752196332a592c2a517ce21d43ac81c51436))) (q (ReplayFast.packedGroup 6 0x115422b840307e1238e11880b311c629066a88b5491c701b411886bd0166238c5a580df01c213348b983831aa22904527878700e23d1425785f7089a166c85681a706bd290611880b311c601b45a584cd22e6037c070838314820d741af92ed050a0c8418d817d023a2cec7d283ff08a9290626691730d7a1cf43ae88b71e9a2a0c71b87190e2629343b886c30956523c7a789a7227a29025a5c4cd01c21af437091af0e2609b4ad295ec94fb4004156959291c708c40598d5116aa01b411886bd0166238c71b8b7b1599238e1188b751696301c4718a83134e2934ae98d612b1e138c1b7820d14f9238e5a58231016601b46a88b850d861b8c0718c07170e2c7c4b888e306d616d4acd8b2a970f25c4471948f06d616b4acd8b1c970b2dec59d86bd1aa202b416082c5048e0a14140865101c6100c01b88d102b2067c70192ad0c9d2dee59d8b751aa24004ac9828525da0c6c190813302fa00dc201901d15c12dd61a9926896ab49bc12d813306412d2e05982310d7a35445a5900101c60a041524b4b9aa22a54ac98401050a2cec01b813315d92cee12c814306412c5ea43831c960f1cc471e865304a6091c190831b1b7e0b0a576c4fb02ca067c0934ae18ca2091cac94acd89a22ade3c39070952f102454ac16127ea151a52fc9a7149a4f446a18b0294a7135411783092b8d269e4d38b20948b1354991496fac723ee21bdc37b12dd27be6a28d0a8e7f01b4a4087230e861cfc6018a4527d2308a453cd3d0b5a351a326d0fd26190f162749282872f01b44534231846202ccabb806686e34deca368452846302cc32683c50f0e134411891db0d7601c4529837084630f14059823109a21e1c2d096c71e5637e47ad81471ba60c740bf8db908a908c650683c50166297c3268a83046227bc268806d0e6a226c463881711b2224cae8836f072e51845654a5f8c9a0f140598a538f0e1344a5e82330ee617fcb3d807092df334453d48a7983a196c60d450f9abe143c52943c5878a193405988a712de3f6c5418a5f04632dfc1184a5f9fb62a0c0a389ef073a293439a879128ee234c44391bd0792416452f4a8395be29be32d8ae094bf01b41cb8f05159127ee35d93cd24964ec4b0348a7878a02cc453896fa79a0f84398948c914f193439e88a70eba22e445b900b1e9a297c4fd48a7873a1cf445343c594de2a0c32680b3180e293c35d8a67078a25bc548cb7f046228524b7c96f0e6a231c7a688931522518459d8557162d2a4652780b3152237c21e2d4b125a63c2c398872d02ba550c1e24a8394de1e2432680b3149e1aec94a85a715062a4612f82571f7206948ce4a83984e3c2c53cc1a5284d29be39e875d116e3d3445c900b14ce229c3b48a6f14f251845134a798ed20da4a308ab694bf196c3b48a5e94df193439e8a6713f6229e8848a6f114e2c1c3598ab694df28643528a2694bf51845a14a51a6360c6a527d5472b0e29366928b368c9b00a43269577016528de0968320946b04b418e4a2d83fe07ec2a3464d80ce00a20cac2571e7e04b40ca46478e2622b432845458c2e194a014c02901661514326839c8a8b2834014439da80e2c042c98a1886f7165c2ca8a6c835f08842a24029816600a435d93a71bce5054a5983c907ca095c8ce839d15da0dec7dc81a5033e174c323806d145a29e40d791b0945b0d9c1b28a2d146e28d4525c36f1ac106be432884f107a1da4059806d14960da4b288aa916da06bc92f4a4b94a22934525437b80522bb4059941507ca1aeca598257233a0f246f393a7149e3ee40d285d306f6191c6034a4f816650541f286bb2966095c8ce819f1f710e7601480b3296650541f283dd06a6293a1bdc73522120e748c794a709d2139c45c8d3f06f62a0a527c2571aa24562526cb91149e28ec0958a4c94771d4420484f7182e068c5db835d28e23d423cbcbd7063513b61e890ca8053297c39a8029147629f450a836f046244247c288d30406328c510423186ca2842014c0b31aa200a427684d10f0e3e4438987730dc21b8c8dc96c70462038a276c02901661e5c19481471eb63ee42768f190dc607dc5eb479794be2dfc4f7873d016601b439a889b22122364603875108121e5c361877b264a0dac2d4835f28e2151c27b933e8f2f1d44328938113ae1cc4968835c89db3544ae687130a2e1474aee872f2ae500a652f8b7f00da02cc6a889af1072479c78c8f5b005213442768a9120ce0b74a664029907226bc17680b30e7a00a43cb8a91180e44248c788c1103e2ebcb3c93d318e519360a3864c805302cc6a88709005227bc5374a919aa2102490481052b8a424c37186508f2f01b43ac83970f2e1a9cb5494809477504451d4a7d80da284a52fc0b300da297c1a98a7c94bf297c8284a7d8f120c6c1d2900506f20ddc8d78e6894bf0c046a888ad22d646bc52f8f5294df19442048c072901297e1bc835c94b3155c8844a4580da2afa520c06d1b064c92326d1cf09a21e1c7958df90b425b1c6e9928d217236e439787310c9906be5b88b7516de116c0d78fb2945f38043894a0da0de165c5a547c38ea258523cbc06d15450fb66a884ef2d0e42940ae8fbe872f01b456640b3816609ac05987590f2e02cc1cb8a170f8628bc553836915ce166457a83ed0e6a291446c8735141a231a153c36b241e0a9a517c0b3072e) (q (ReplayFast.packedGroup 6 0x2cf472f8149163114662a2874300fe35440bb875b0a3201fc087864796824484a4045458e8601fc08780b30e6a15143238bdf1eb629c46eb889b11721d741f68a5e8c8f269c2a2c07f054e05c439a8177021e175c03f8b3d0b26226c45c874322421d7203fc07f021e29fa206cae10ea21024ae08ec680ff01fc206807f021e02cc3ac86471476089c2d18a6729e6132e3a88409099626446c88261214e1512533c10f1476089c03f85a300da191c059815305d205dc9238fab06de089c09f91410b461cf46a887351612165481b8d650b521dbc763914d04b6405a51dc647021e1cf43ac816729e6059c0878177248e3eac2eb85970e6a2d3c4638f4d021e0dbc90f4647821e1d643c5823306a6296c1d5816729e60bb40878735235a05dc58485d7157231847ae407f816601b46a88a67027e089c2d1914103a2485ca3e818300fe2644323945d1fbe3a8412992668c8f191c0878b2714762c62533c647159a043c3ac873515c628a4a798167028e3d6c2d08dd71bfa374c5ee84e516ca16a453382032da1299e3978759021e53cc059806d0bf617fc3b7844b1b4e2c1c5334b65821e2c245a787351ece2cca566cfdb1599191e036873d1aa205dc5b2813f044e168c3ad81d122820ba490b94750c8e546c0574647821e2c9c323924696cb043c39a8177054e059c90d85d7248e1d742cb9054959b043c3ac835314b6059ca794a95833a479a528ca0922d2281a51dc10f1bae191e6728b088a33546c0334125824a3cfc1cbc035077e38f2174cd912c450a9e059826f87c23f5412b825f1aa209b6750824b87c214647e0860f028905de087826f2a36510a0b3c10f016601b439a817102ee546ca21879b02a609b4506876d100e059c1748a1b15f62aac04d824b054e48d2174c7350eda201c99e8a1d155a2bf417a923501360a9a136c06d0166043c0b8817702a6546c39e83972886191a0a9c75129861f0c174826d04820c6c190817b02a505de03680b3021e05c43cd81770cca2d0c5898a23159251bc56f8597267a138e5908a3b1566132e27184ca94771d0c4cf417780da02cc08781710f360e5c0bb479b9aa20d4c11987f525360b743cd818902d6058476492088f371fd41a9929b05ba08cc6a8831d20a2036c3cd808108062344187479b8ca20e1ea7f83870bfd05ae0c485e702d505de0b880b300da1e6c0bb84cb08122a5451d8a50899702cc6a884cb06360c7403f825302de4a5a0bbc0b308121d4408784e314ce05fc0bb93312c7a4e04a28865294cf043c059873508aa114c25983c916c9138e0598d51099601fc0bb817d252e134e1298320899701b40598409021e115426984cb09c51e6e087873d179e191e8df948082e3043c059806d0e6a35445338acd2a36510c5f181710c8e1d44a6187c30d860ba4136803104ae4144a5c83c91b560c6c19084e5025205f490484b30f22226c42888ab0a1a1c041258aaa8c8f043c5668c072a36510c53387350f2201b445d879b1e822b0a0b8c0b3159a546c5f1806d1aa2191c3a8840929861f0c4eb82e904da00c412b94b91b560c8418d81710a8e3a6c1b14be384be4eb2323c06d021e191c7a18acd2a36510c5339480959b299c0368bdf0cca2cdc5a18b131592155c5664bdf94ce043c53f87431cbe2f5e5e79480969f043c5a74bcf821e375a2ebca290cbe28921ccc5d70b320e625e4c78b20b92c962c38a6a872f2c941cb4bb78466062a570d4c30f860ba41c34acd8e86553254dc6a1289529fe0368ace94fb2c842a88b3694bf2cf42a88b26949b1994ad08b12934f043ca7848e39a5615346a946478e821d0c60645e78316046c0c444e389c64b9457044e39aa22edca9f80e2872f335c2cc8a7e870f1294376410f81663544118810f070e16940a692ff07c62f241904387872e043c11886bd0166238c1c3878700e2179c566438780da02cc118810f072e1af447191731482191c5418d51070e13bca4689cb1d321dc438c84e306510e1e52f876b070d138e1568a7d01be2a6a1c3ca4d134e297cae985511ac20e1c27144f587c252c21cbc23109ea3544059810f179e1b841948a7d021e08c405984f5065209646a882531d421af438c8771072d2f3e35e8d510e1e1dc4af983291793094c5c3cea1072d2dee0fb8f3089eb043c11880b31aa2238c2d29261029a4bfcafd84450e5e13d419090e70ca5238e11880b3021e57cc26684d50d7a3544194825314fa0a941408e011fb23a8419483191486378ca4644078ca2193c6d38bce872f145cb408144821f238c11880b3021e101c1cb473f949e1cfa1cbca410d7a34a4527806d22e6264435e8d291506354439e94170eba22dc7a683970d861c4c17f82ad16ab0d74ac98382872f3d3c1cb440784622dd42034647a9a24f1c5814407816608c452084cd09aa1344259810f11c635445aa836b149a293c0368d51282e4d644b88fc31ad1043e47180b300da043c26686e1080e191c4c8410f84622e1c8b988e30d7a02cc6a88d2916f60334065810e970f238c4b280b309aa134411888e316f701b46a896251322094c5aa8b7b176e479c2018b85833200da5bdc1972b2607c4158926c96ab0d7c1ae81972866038a1cbc06d072e543c609865b1821238e05988e309aa08c418380cf019a1c4c3788a410d7a02940408b4a814b096405282c49697) (ReplayFast.packedGroup 6 0x142c6aa884d0d8e513a5f6c4e710c3199c6aa45fd8cce34b2296ca0f0f160d4c94d87f50e8e34e427382dd046602cc4308bed07ea14b418d8fb9190216a494488c30bf92fb61a9831b2cbe19425f5c3cf2cca3c125f3c35325363d2c18d8f8917b905a61a98359132e2f9c0b48cab197a1b1c2d78eff1dfa4b9425885d082d32f9c4cb86c71dfe05a47978efa97d31b1c77f4be7932e33246c38d5b0b5e3bf44e38f8d1df612e625c8d0697c7352c2da8d6297bf371418d4a859b262a125eccbd9194e326c2a48cb897bb0d4c119816b0fe92f665ec92b10a9635225ecd18b1a45108e6f084231de92f5e273915b23292f3e6ef843b1dd52ef693390171c852a2e2c8858b0b322a2a519ca330b322e3228ec5a10a3a47dc3c384d1293a2ef4b638db88a831504b134bab9f3a59025cfca1f0b12286a53dd5591a2e163453d4a6b8b1a162c5354b8ba7ae30025c1c5571a012df63a894152966182c7c9805f04ae45ea566c227027e074490b8acc969f089c2d1813f22822d3c0e84b65a8722e6a5a7c04d17b126b693e89ac964b05046a88b2502892d26b0986f518ed2d0622d8484964b0a14583c3632b2658e2566c13f0b46089c0eb8183238e0132560c59b12d92a7602d8dae953728048b28906950b1ba477f4a7d8d4e5522534cb2514d129d693b86bf24962a123bbc0e70eed06be2cd81ae94e3182c9874a678eb216c252fcd512875239670288e49283250473140f981f25b2a526c0e729d5138e07b84e2917b03bc45e490fa4fa243a524c59f238928ee0448e0894071cd471f49b3ac5e1a5a4d3c7512485267e03190089337164c8b0480d8e9a2032445c59f2c5521d62cc939c90cf019495b42af811e0aba3cdcd5122e91dde02291128ed71a945d5475b88524c0a323c0f52b85175e0ef91168acb162c2b245aba8f2466a2a2c6b92aa5001e16a800689c7123487b440d881a2e2a270c5951405133ea3c91b68997452418d440d96fa2e0c2ad8b9e843f1ddc2ab855114e9059e02e83f082a747dc092c3e307b6056a087c5150a3a13cc0a2407f82ce054c03f80b386a646b203fc15300fe043c05984cb06d225942eb40b380da02cc0b38be30c16054c0878d510f3625941a99051063a095c7dc8c810266467487e8037024a58e43b78403078e118c2709175010211420a9c16700fe043c05981530d7e3544a8d825b1f5618cc1b383e5043e175a0a9c16700fe043c059806d152210340a98fab06ca132e55c865f1569103603f806715210e5e7228ed682e31dac96d41678eb2043ca79816702e201b43cd80b282ef3144822417180da059c08781710e7a01fc0598d510eb253cc57183671452168c09f822703a206340bb8b27242e060c4c880db072e2c642a68a490eba219c45c884f25de362caff8b08872f3f7ca2e92610e5e111c3294177821e05c403f875915c60d9c5148167044e168ca7984cb016505c60bb81670166043c036875929e605c43cd96250eb253cc0368d511322094c09f96c9044e580c8a08197006e0ac4201887482e319940368759021e53cc0b3807f01662acc1b2817082ef19940b3807f021e02cc036875929e6288c1b381718f362b7a0b3c10f02ce29fc0b88167821e1d64a79816702ee0e5c3a1810f1aa2019c5a796251322093c12984cf1cbe2c643ae88b9110a36dc584439780fe043c1538fdb06a62d3c72f8b1906360c74127812911162c22153cae306ce28a20bbc167021e35ec03f876b016601b46a882a7153a04fc03396250642094c26781771cbe2c9ca9083631fe607540e7859f040616ac6b542a78ed601b46a8836906ce2f4463a8b3b1fb60d4c72f8b19063a2c5c7a0812902660e5c45c8fbf109e53ec59341678cca01fc059806d1aa22cdc5a18167027e259456f80672c4a0c84129817714fa15120bbc4090ea2266c71e952682cf19940368d5114460da41b38ab315be2cec7ed8353063a2c4c58b812902660e5c3638fbf20222c820a4d28123a242fc85a407f80da01fc32f8149159601b40a484e301660a9c087807f02ee2a6c0b3840d15822afc6728ac289c70a9c03f865f02ee05240368acb2a36019c0b342a7854e05de0a4807f02e319949a04149829205dc3a1807f0cca043c6eb817109c652020b8c1710292191c0bb807f0cca29f2323c10f01661d641f694f289c72cdc2c88b0284db1b1c9e5417782e2052403f86650e6a16847ad89cb16862c8459684eb160616d47b34171829201fc0b88a4d02ed05c60bb8171029201fc332810f016601b45898b430f3615342718ade82ef052403f826d02ed15163638f4e84db1994b2c417782921d0c5eb4171934e05260a480b302ee0f84a5c8d5117c6095c1364149829205c428cd0a11622164457d417180da02cc0bb807f153605243a18735113622e40b8813f0642095c3ae8c0705d31f0ca5f94c282ef02cc137807f021e2a6c0a487430c8d05260bb80b3029204ee6a883e1136647dc7ea813b09e63cfa0a4c74300fe197c08780b300da35440a485a3044e2594174815316923eac10f899f1569087e68d960921fa43420a9c5a3044e04fc0e8914105d2054ca8d80af242e51f20a4c74300fe197c08781670bae491c78f88d902923eac10f934c82932d243fa836b23e101fe0878a7f0a32151403f810f1bae2cf43a181491fc22c9c6a18b088293)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25421e5c3cb079e33ea4fbc3cd079e3362444cf2f111125be3b8876292d3166c9c3470b86d20d9452b469d8d523092211c6ab0d5233ea0a9cea102a5103e39892931d41102e700870e87471e0c3b1439b8b26337a1cbc1a723cd0d1e0f48e70864732b41d143098c321e5c7d286ee86030f4469c42b985721ab435586a917250ae615c8cf917a10ae635786b1172d08c61bc835e843b1ab43588d8e80530d4c01441eb81b630e2014c029043a07aa014c1eb00520ae45e7831b00a21ee412b80c722b200cc63f82311a810ae60f58bcf0b6107ae4b281eb06a64a6c0f5823305723544184830103d61e2c1a98029074e06241a391150b8617fa15cc1eb06a64a6c0f59051072e0ab415c91530b360c8c1a98189267e0d8a1cbc1eb06a64a6c0f58353176e41446a881eb06a600a402d840b05ba0e6c187810d081e3c7409981891ba214ec1cb440f9b5e58a43c58beb06c5102e3fa81ea875743e455041eb80523f5c1a981eb063908c6135842283d707ac7ed8231028613645ec8d4084633f6c0f584d906a600a409981431aa23efc78e8bd90dd908be79f924b0ee625a20f5c0291fae1e241a98029045e0c140f5875520ae0e6ca5741eb8462037c1178029060a35441a9831b063a016c0f584a7095e102c09991591e7e3eec78c869d227907ae1a9822f060a3f6c18d824f03d60bb45318bfc846308bc1848d5106a631447b141eb845e0c241a98029219e44bc0f59373063907ae117830909b6127caec912f0e162fb42598029060a35443c48353074e549418d831d081e016c0948fdb0266169c0f584f72ac60e5c0c6872d07560f244b78c0104622aec8078b0a92df285c573900f154d0eae9868940845f0d4c3c483ab045e0e940f880291aa2494418e831b02da300c4b784af0e2525be3c48547266212c42e3938913ee25ba601d0cf225e151a600ca250cc628aa5f8d36106412fb688384d897d718042ff85c525112f8e2e285c31ea52f7e2968b5097bb0ed47d74bd99b6a4334219c433088610dc21e8de895eb3a346fb8db28847108c5a94aa18c2623a2484c6b50e3123a67478c7f006d044e08988e88ddb299c57c402992ca00a221dc5af15dd10ce3768433087637d2444ccc9191e12f465e46e5838a0fa2014cfdb00511a763b987892b9a1c3c18088a9118517f636d914526c63dea2fcc4f3028a0c82214c4291b9d0e1e2fc8386805b00b431c863b1df100b675486371d6500a60168029043b1e241a98bd8805300b4014835306362bd41a98aa100a21ee43b8878b018e041c4e389970b62443412b915900660ed44848bed1cae17f43358d0e805b414434e90530266050c1a980290d6a1b94117821d1b2a07ac879802d2aaa0982372c69d20a604cc0a183530f1200a435a8f07074e07ac36e88890dca0254928488981264942372d0dd21be186c13041eb8f2e024c6d788f703d51a7634e905088533aa42148eac8d3b1a746a8802906a608bc10e831d00b604cc0b688f706b2222412b910d24f62f7c5f18ebf051a038c372925b2c2e1d5a444c3590b611a766a8802906a60c7402d813311ee222434e910d076a3cfa34ecf9f2a961a745ee924091132fac176824f17e2096c4448bfd942e2ba45538ae717f31ce4a174beb86a633f45f5488997e20d4c12d888914c52fc601483532a960d74906816a97df57c434b4bed99423bf25f3c7971f0657c430c8fa497c7183435b92b321bd1e5e34b8699012a23da376cf15088237aa0b4c2b106c500a60b4835300520c6c1a98789154100a6829835302d21e243768d9500520e941808796805305a41a986ed045e087489c823302521e241cd802917c62502014cd950736265c3c48be30052557459f8b4716362ca45a886a317ad2f8e35d91368ddb0d4c0b487891e0e1bb25eed4570c8a44925eccaa106351bb61d3837517c50e5e02d8fa10e663fdc307826086fb039c0778e0a86470e6c1ae416986fa0d4c0b4929b1f120414723832282d30df40b48bd906a60c6c57a8f890f7201fc06680cf020e365c376839695eb0d4c5e7464b9882356469b854b198d0df65f6837d0c9641421bec3530f164a6c3fa823317ba0b741be830f018e033c6e891270b36174a325c35906a605a418e805b02662fbc12b84d915ea36d43258b9517e1192e3058db517ce192c3228bf1076a3e945e04bf180fe341469b8ce31b092fbe1ac81691c652fb6828835902d2096c7194beb86a605acb69416980fe05a25f1c16b17c60e8a5f4c2ad29752f9eb2791251f492f8e0c4911b25952f7e8e183b704ae0fba5e7c7852cce2a86b4d9270842b03bc10a4a9f80ba017c1914a85894617ea444c10d226121865e784410866376a429c52b1df117f662a8be28a5b2c2c22d8b34884719845a6438788463bb20b4c35302d208cc94d87f505da0dac5f38387195633243638747063a1a847e284b3179217fc0e48bde870f08cc3fa835325360b741c38be706d60bb429685fd10a62fb42a58a890d8e0c740a1954f19ba3854059809b1769214e1a9823325361fd429682dd070e2fa22fec5fd153e152c430452d84661fd41a9929b05ba0e1c5f38aa11ab634e418e84e70a96165c0948133150a142c429884d1112215c5f5852d1b1d2fb63508d1319b21b1c3a384bb1f892a7e2fe8bed0cce2a7a5f6c36b063a165c0948bed0cce) (ReplayFast.packedGroup 6 0x1fc5e18ac312512a1e3ac8399049e01fc32d8a8729e6184c55086b927b228e2550c6650cb62a1c51487351ac650bc1768d68950f01fc014878b0e6a13446b290731212357c51282ed285d28e614491ab1ae2564c01981a694670c74aa58b0691a757f453343999a16313458182b980da31346858a330732501482882b911a628e439a9109113627bc45c88d9028e2a8477b91cf26c928e662c8d4318d128ce8288d0b189a28cc287439980da31346858a3906f63d6c1cc4a399a16313446982b91b7228e499e8329162528e654387351136236440b8c0b17a22ebc9a686f91aa50ae6b0f82b88ed3116413b869a85731acc03f8a3905720ca43b442b980fe342c62a82b901b23712550cc0b2cb6306a51cd0510d66342c6268b731467315403f48d380fe36e4519961f065241446858c4d06f631542878a390e6a44245c588d3166d28e63ac90511a1635446a48ccb06420a3c0a18aa129e625043c38db294670ca4b0f8ddb0d6636e43b4cc550ed231346858ba1146628e49ae8b609bb7587c3ac8d0b1a9231546e2c75920a2342c15c878719f636cc4a04d4989ee16f46a48613277634126a4d4f31a9225026dfc5a9271536e68288d0b189a2b7a2a2c3d10a190abe9ab8545235645b411d82af003e07dc0d392892d8616fc232929c989b587c6264db58c264872626cc4d00fe36d41b2836718aa28426dad05100fe313450a8c5516fd36ce18d832123c605ec606938a989b414403f8c4d15aa2afc332865b0cd22c245828ae71846340457e8a4b1601313635786650cb619a4828807f1586342c4948c4c9587166467549298cee2b0c6758db317a2082639a96d1041a24a449682089b67250c49f820897a31d0c39a889b102e5b441b78bd1175d33ae5148a25142e34046118a211a862872561ca7f157a2b2c6808c23158e350c5614c4d80fe2f0e5418ae315a6308c6808ad91a862b72104c7352da20dbc7b58205041234c481a82cf093a4a2a536c6b501ba0b8c6264a3999d61acc5e14a3394da28e2518ca330b2a165c5184dab84b640825e7c61f179d29a65458a689a931e1c6a44d978c2e5a0a535c58714d506be3c581ae9b2b5814730440797c2101a6bbc5891aed363e04892dc9b1b0d9c8b84a6181962982276c73909d9065606881949b1713dc8454d899aa2505a6c2c0f71f0d202630588089b07134472842af81fe0aba2b2c6070ac935eeb6188f7033246aa6b8d4032d8611a209bc137064135a61a9929a9acb0c1471b4d639566199455c4d5f9566196c55a451da3ca14726acc107226d0e9e11080df0bfe07fc3c59479074e08847a94cffad4633fa6aac091012a15fa6a5c71312124b5a5d0cba117853526268859b2a89351e63b8dd0977b089c5de914098973b2c6254d4581da38ea542ca850c0134fe36193da85b7183435b869b05b64f9a124c73104912d2690693a324d634fa187d1d316920c3a69fd33f067d34f62e88e1709621c52698c7350e7a26ea697c3e507ba2ffa586cae90aa62c32696c233271508d611a90f29a571afc1624d278a8a01649ab4d258b321212691caab0d662bea68bccd506410a2e14594409a27183c3088a369a1f4aac8c04d0b9bda01fa682c5fd0b61340635a86db00e12f4610182ed17a133fe55986b3160533f6268845699f71b6c7bd9145048e3e043284cf99646154469249b3850e26ca5d0c557174133be35c83aa99d305e422a4ce7aaaa3cfcaf54ce58d763e42671c4e11615059e7c9816699c33d1c99f854299bf28ac585809b1575336e1b3939498ab31541904cd799f635b422d8d8c99ab04cc0a1803699a3509c60f8f1899970d8cac98f18998f58fc811419b8b3e066cafa44d3a51e053497f83e307b6134c01b4cc5815e015c8bc4ca99952336a65fd38f287d059e0b395a3064132e635e80cd05fe0b8c1524cb7996e2a4c2c58a72996f16642c68ce899673b243004cafa70634b2656c7310d2932ae5da809b19b9193612b864c993b327455c86b316112fe655d8bf9145532a62c3859115fd2e7e5cf858d0b2e2c3a603cc07167e2ca42a48b1a994f043426d464da3021932651c3e12919327e54c8a810a922a22342c44d08a6127c3424bdba21a01fa5cccc6117321aac5ed4c9d8d5a1aac5544c9b9a4e0f446794c8f85122c1a489d0ff0d4648a21e5c3cb1225323639b8fa286030c046834c8b88b63952641c3c7006d31fe14389f698eb590c38749eb87a227aa639c3e30191186634b86990c3211a2630c6b30d5a341a62ac54500aa4d5a629c03d2b2d31368798696878f4a641e34c4191ee0a5a61bc03708ce4912617c4b12ce1309e357876c98471b6c30994b6979f4e3ca1a470b8e162de43858bce983f037414895929827071c8814c0da7ea07248f34bd3a2d62d52354d1e121221a5210ec21d17b61aa45e94a6d8d6629b2601c1a10af90c2630d83089803457c965430991ee0c24049879697fb06742cf84fd08ce16025f6c0e126cd2e4e86482eb26cd1a3e6988d2e8d0b041c26f442388462e4c6c743098dd223dc347868501a60c225f5d5392a6e489a5e8c787137640dc36185a92b9a17ea5e7c367147d1086a0e84211e2a109c78943c788ce0f1a5dbc6c71a712e5e1de83ff2ce12e4e35486af1a0d27deaa882be879727dc1e58d2c936f1e449b68d371a0a33546ac4951936e)) (q (ReplayFast.packedGroup 6 0x91c6808c232b32580467d422596a22d3429693f0832b04c41218787032a478ca398ce519a106563b984d104863e4403892031d2a1b743c384d120e6024c0ca822125da0414a7a84550a62578a110c6dd1ea6088411881f90bfd06562688d472d124bb484b964502fa0e9a098c1311b5e014402f822519fa065210bc4cd15150656a1981311b5e016c02b805100be08940498195039e065c7008456832b085c266845682631aec69482250486024c033910d07ba04c4a8584d5099a50cc6978e0121f60652098c22500ce443412180931a5e019c11286bb0126090c88690fd07ba0d6c09886dd05b21dc438c827f1f9204b40e742d9a21a57d487e41318e1e1dc40988cc6844b08942d18787252a36bc1138d9085ab4b6488f870e857b58fc6d7422584860af490182250dbe0b64389422584860af490182250ee23fbc0e28daf1b221e240498fcf0e261b7410b42bd844a1dc47f781c51b5e364446b80e1093e0b548b542259fde019c11286e5221a396ca8a8ff300b6292415e82d5a28a250215ec6b50d2231d2138c7392cad099e2c58b9c84931ce49e440eb898a32ec22e4049aa160af47bf404781d65aaa003c24915f201fc0368049000e184c2fe80468493012452a804795de011c57b400795e62be4036807f1282342c1388007221a39cc848826680933f640248fb504922bcc57c806d00fe25048868ded04e21ad430686a91ce6099e31d8e7e84933ed46a040499d0a09240248b0d15f21d2c1d14249a1862be4124964907d239f2124c60b0d764acc8a2807e80933aec57c806d15d200a475d8af91b3601fc5738ad3157a2bdc355859519122a1c553404795ce136425e8e82802f3e241ee8046800f37b435b910d0cee187c74493e71d7e012473f8007002e09246e14049a21a3afc6f693e70486017c3068d5100923afc253910d076e4f9c74486b70c1a187c13382d5048e2f0216ad10d1d7e0edc6f6805f1aa24f9c1218037088e179a133c6771e761aa42e68e7308363a0c16a86390dee124436c866f111e228a124c0731d7e44341db8ded00be35449f382430bce00da024c4a7076e00dc7ee94d30ea64a9496a4007876e126c6a880071b86036c73980471cee438445195b50836109c7418107093e3dcca9e89f509b5011e1218cd52c89001e31b842f008e19bc37c86f71cee3a0c45695b31ce60df400340478c6e126c446881310521e9c1fc8009008e39cc06d88ad1b864f8473b40178c6e126c30f806d0856012474186f70cda22344148f1107f253743248e7d1d02005c73980db1bda521474285231d0d012630f842b0d860fd46e5863700da099c73e83af1e2220ac4118e85009238840b78e3104920d44294862f129a355a133c1070c3e10ac31b806d0ce2112c4468cc3105247d4a6e953d1d01005e30f82d500da0c9431b8017075e099c73e87fb102614ac6e18671085710ac74246718cda1bdc7bb8e828a5710bc33844c5891611c446744998a72485a20ec41d098901863e388290a561264aca806099a700fc03b913f01de39d2664c0dd01960c4a606c59b181a17fcb1b8976996703848424ca5a59a11a2642c35d05ba2d52641c109062531ce60f81a7284d31a6066910498b338e45144c4d8f0e352a617c4a50ddd306e75484991d61302e55982f516891c3666b870c925324a46414bf984be04cc8774bd19ae62f425f3cb0b17f22c6a5e8caf916162c6c5948abb09ce334a124c72d04912f0e1428d96977b3f34162414f829e0a923aac75525852e861ad81268a2b16840ad8ea107be14524d7c839135e174a5cbc5a119652e2e35b8c42936f182493a48978b52225a325c7370c3e32fc1e58c8d136e181c32543cf96922d4458d8af90d46181c1e78c8c89c32b945a88b1b16160d942704b7392ba2f9a5a4cae506ce28aa134c029299e09a4b314b059ffa2c12545c6b521e61c3a535cb490ea6381a534c5490aaa2baa0a5c5a502963b44a7e4889829631ca25cc8891b0e12e4664439b951629a4535839a84d3058c852929704d237ba586cb0d0a9a156457549b389f65a521f1c6b928ba3ff47ef83e30e6226cc750415f8196057ca1b4b6181ba037c3784b05a8ba05047f083e317792bf64a08ac38c2617f2550cc2f0d292a0e7d080368a0b0f44282925e93e7259410449d5833204c40e8492988062e5a1a3c929068e38ba494c1e103ca392a181c30318a1006e0ce859f231a590400d439d85122d52153c82120d108d636193de8413187c1cc82a71252082433286690cb601fc5808ae7160a2c2461182351ac22bf2104c61f12520a9c332865b2d4601fc5548abf14320e745828b090cee0da44ea820915a927566a88cfb228a119465249298d5e199432d866913aa27cc03f892915062a1e14493df0dce2d524f9ca9112512756153839913aa094c12c8fdb0eb201fc3328d5113e6463c45c884f16ea53cc58c86132bfe23a459349f380fe1d645278cef180d275632d866500fe27cc6428a8713aa357a4f9c0291fb619a403f86af0cca196c67583992a2a0a9c1ce95a30cca01fc35787592212293c6038c2313e62ae458c84b309d92a1e7bd83532a950a9e153807f0cca196c3348b0915ce3404582423584b20dac6d54221844208d2153c6af150e199432d8669125201fc3ac8a830c26341468082a695072a0c1b38a249253) (q (ReplayFast.packedGroup 6 0x38340868e9f1d561914754811f088a3a9c23a91432612010c14982990c3e3a5c54e8e9c823f3aac3228ea900823acc19d8033023e4ae2322ceaf0f3a20a43d080411d66041c6e7806302023834043810b1ce6043474f80cb09265064a6e8647008e147c29186351d4a3a7475892d721ca1a2438284d71a790cee75587a30fde1e7c3d581071b9e042c73981011c1a043474f80cb0676175426b95652026085457b8e6503520bd40d39143226a369c753433b9d5e0104759810702160cec2baceaf1ce6062457785390a03176c758433ba4822bac322876515de154457c42f986b63992020c0411d5d04563908dce80830cec753810d1d3e0b3c0838dcf00c604047068039010e042c73980e5087257843ce80411d6212740ef8880808303940868107020238340858e7306763a9c6e7803908725784020879f0f563a7c06682f91cca06b43bb8a4d013a04547558e9d0526388c8b5805b0d261a2c3158dae85f31e7c3d5879d06763a9c0868e9f059e041c6e780630202383401c8087021639cc07282f90c8e220475281db1c6a028423a8eab27e606a452685008143028414c850186b63a7217cc49b092e3aa4102c7171d5501063d2880b0f3e1eac3d08e9f059e373c0318e970082010c857829f1c4611d40d481ad05f23aac7328205023a40e4786849d1d610cee0868e9f059e041c6e780630202383401c8087021639cc072899f1d52126c757842d2bc21e743cf87a51052191c44087ab10163a940ef81d903b63ac47328e3503163a5c857829f040a0be20c5c1070216062c09080c70676147c29d853307ee0eb47fb433b8242041c08580cb018e379419d91c91f2609147d085110aea14025fcc0b51c45267e6d38445019e0ed47d785cd021a3a7c16786c3020e373c0808e0d0072021c0858e7317f2436471a899f092e3aaca3d946c933f076c072899e97f3041c6e7810b1ce63abc28f810d1d3e0b3c03181011c1a021c07280cb1d62176c24e81df203634540d481ad0ac233847324bf1982a52fa3b0c781253d194e1aa87608c9f193c32984af21d52f660ee888097831ab491a92111ebd05a616d910c826f06647458169026d1c6e22d871a8663096c19844a58d2e11aa182c30522e64ef42528c51242604048594b9d85020b02586c1a5186d2a7e7009172950f093c7ea4a6b8b5a4c7469f908c864722341ba920d28ca0d24a31926b17d20c8a1cec39d22da0bac52f45e582623dea295c07f0b2e2d143ac94f326820e1439a832506de48d45438ab284db14ac59b8b45164216bc13688df10fe1792295cb45166e2c841368b3716421524589852b1fb62b7a2f2ce2b160514ae46f887f168a2c8459b85e50a56288a2f2c8df10fe16bc2c9820d0bca12f4581452b968a2cdc59085af126a2c0c71585490a9e2c4c5788ffd07c614aa136c26d20864f0c5a148538e8e1b1ca2947bb9e02214c72644339dc63b6c2918ee087d31e1c2fb843307d23d240148c0d1fcd0fa6535843307d22be2219c4330bfe1eec54f82df24ae115422b84af076a17fc3c385f70b465a346e887732006564452090972b460b0a54fc7872baa17da3ddc7870bee1dcc3dd87870e311eee219878720063744696845508ae442c1da8a9f235a0fc2219d6b10bfd0fa63c390030bfe106c21983e92d362c32219c5ff08661eea586c17f06351eee3dd831a8867106c3c390030bfe5a6c12f8bd887d3106c1f4843294d71e1c2fb87730e321e1c2fb85a307323744535802925da01b46424a6b9ba217fc3c385f70b460e642cd90031a5a442c97685fd04b229ac85695a32c5a00bc922807e94d75ac422b4a498f421c824a6c523083e4b7c417885f0abd235e97e95f8916b1fac3ea87ed0f96045ca7481910a3e15842e5463da1ea0ff4778863d1d4d08a611480e2915b04c4969488da41a35441a4888d2a95223e1ba834914d52236906828f0d6e4e8c014946528c6047487e8bf8902700cc01a8e9318e51fee01788e88dcb4f9c75f8f812a450616094820302a20612346cded221a017c35b8257075519c61ab8fb48cdb13ac2da88a08c930d5c7ec463798f2349caf545fd84b6342a2fcc24f2c3d14ae5818b43168a2cdca338b2c88d3302c56f4275812a1aec0ac934b04ea11bc234910d1bda038406780df09560b6c5458713055a1e2418544db84ba095401b427589b60d7c2b9827513821aec9a58095270e3cfa26dc6bb012a4b4c31984db07ce343a26dc6bb25a64d2c308863317e218cc1f285aa843f087c64f43f98fbe264a19bccd5255909d60ac86bb0f0e1c3c255868d261a27d496a41a18d7627d20acc6bb09b644341db809502b2492435d957d09b5056604a849f0d76136c3068ded221a4b540ac923b0e65056619b84d50d76136c306910d1bda127c96a83f90e5e09d412b8445116a1cbc24f92d5012a470c0d0857d0ee2562c70081590a8e4ab43ab831914a906860d081211c02151cac587810ead09d6456824104ea470c3bf8f7b0ee2300ca0d43378d76136c886849f0c1a37b496a957f09e20fe46d6859d04ae0cda26dd38528da5122215c0ef00f90fe624f910d25aa15dc1af43a7874e4c34307860d270a11421d3cfd126f50e8e08d8f931fed0df6484910084ff09fc03f42d99aa23e5a13fcf7b051e184cab8827f0ea61ccc14481310bf109fe3098f7b0bfa) (ReplayFast.packedGroup 6 0x454753800908e63aac1db94e32bce158473281ad03b201640d581911c46084e08b820e80b3123403485df0fb61f643e9884b018a1fa4ad482f1042500260208ead091a040c73980fb1c1a3abc000811f09c6211c422902d106e1eac05a8e2300b200241fb82398a52083e0b78e3480b303ec70681031ce602d471180e50196027c02c81a903cb06b42b0818bac72399208ac1031ce603ec70680411d5a11e42718847205a2094a1283d31c6a05bc71140f99cca01dea728eaa80b3039406580b5013e4c64086404781f6373c01f8ea9075e0f2407e8e7301fe3a7c0208ead091a047c07280cf0196031c6ce8451228e1bfc57b875b0f4e1c4c835884b0d862b4c20e95bb071611dc7904043823e010475680e50e421bfc9154001800201047568eb10bb23aba000c0411d5a3ac4247811f00023aa402c8e0d008639cc0818dcf0072011c755847321a9011e0818dcf007201dc0208ead091e047c86a81091d3e040c6e780411d5a123c08f80cf08f202fc7538e9d076e11ac33b8047014729243ff404785320b24034827b052a08e474b91c31492011c0f281e91cca048471a409d82da38d2021c08700d20104756848f023e03940ef80431b0a409407c8dcf020a1bfc74f404380ee0104756848f013a373c0828e9f059a0b247528e9d00ea211441b87ab00863aac1d9847324620be2021c0411d5a03940668691017e010c74b916b05260d6c19d80a2817f11e44f083b71d4d02760ef80770d860104756848f023e03940678d9d007203e43d6884710e2130c239847b08fa11e47558ea7076e4b544f085611d3a0b442dd874713760a740da809c80ef3acc03b8e9f020a373c0848e7300d2047c0208ead017e1b34465884701f3047c52440bf9b9e39cc04380411d5a047c2eb879d0e4101de043806900823ab408f82cf0df603e46c288471ce61e84081811480b3000475480691d62047c0208ead01fe03f474f8e7300ee3aac04680591d660b3c37d8d8480b33aac07d8dcf00823ab4758811f017e016475340bf891e00fc23890d480b33aac04680fd1ce6077c07f8e9f01f6373c03480411d5a047c02c8e9d05921e3c05f8d8480b3016475580ff1d3e03ec6e7811f00823ab4063818b041e0ac412192a11b5e04c437f8af707ba28d2107cdcf18a63a5a0c5c0411d5a123c08f80e50f3a1e9c414884b20fe131c05fc6350de656fa03bc0ff1d3e0104756848f023e56ec07e8e7301f6373c0208ead023e0394423902d00ee03fc74f80fb1b9e010475680cf059e0b247598e9d0d2211ac1d688b30c6a58ea000ceb10002062c75583bd017e383407f820e817f3ac4000818b1d560ef405f8dcf020a083e1078e9e817f062c75584131d3e042405f4413877a083e16782c91d66278474e40bf83163aac05f80411d5a123c08f80e51ce6083c3ce87a30f4e21bc3f7884b098e3e042b085bb0a3e1b34a698eb3225a3abc2bc93fd067706b4732420f823e1c820c5c0411d5a123c08f818b108e21143d088370f56083c74f80ff020a0454706420f823e010475682cd059e0b247528eb31d3a083c706847300863a5c12184131d4e017c3908dcf02060cec5fc8e72882711742b182f88677033c06383b5088e00dc2098faf0c7e3602107c11f01f603c46e7418b823e010475680e5098611cc70680ff2b763a7a000c0411d5a3ac424780011c1a03ec07f80fd1d3e01d46e78e7300823ab408f80e500ef018c42388430f42175c001807680eb047c02095bb1d5900060208ead1d62123c08f80e5010e000471a806503d222043de884310ee130c2398eab1f0215842dd85251d5d00060208ead1d62123c08f80e5019e033406380011ce6040c8548dcf1d3e00e403b800b8f4e212cadd4001810e01047568eb1091e047c06680750a3e062c41085d700c600040058dcf020a3a7c1078eab08e6351422f8293053e0a6433b8e9722d63a72107c0631b9e02047cf418b823e010475680e50f3a210c261847908e63a9c7558f9f088e536c6e740759d62077c04380411d5a123c08f80e50316220468a88430ac2130c23980748317080c08f804100c6373c04085ff1331047e0208ead087a3aba086ce230143191c75540759f023aaa020c101020e38346e78075020e373c02084431d5d01063cf87ab0f3a20a43fe80411d66041c6e781011c1a00e40858e73021a3a7c072811f017e03040ef81dd03b2076c7588ea51cca38d4784835b27e63a740508eab244211d474b8ea70316502c754411f8f461fbc3cf87ab0f3a1f4c0838dcf021639cc0808e0d021a3a7c072811f1c4606cc1078a4d07123a74752835b217e399208fc0411d66041c0808e0d021639cc0868e9f01ca047c19d86450bcd191e0d481ad1cca047440046458f3e1eac3d08dcf00c6114c1b88f730d223a74b558a4d183606b42bb8e648bcf043474f81011c1a041c6e780411d661e7c3d5811f0aea0cec3d08063021639cc07285e70c8a3a74b558a4d183606a40d68f0d1cc919160208eb3019e1a4481d946d1c5a479475392650d7e31922bac62300860a4c14c8e972b5a3a7219dc0411d66041c08580cf018e0ef419d8f9f23c23ebca54863f1b022be40c485750a6a135c3768ff71a150cee1de879d0ffa01047598107020238340868e9f06e2278433b8e9d05920a6413e411f8f3e1eac0838dcf0202)))) (q (q (ReplayFast.packedGroup 6 0x21dc42487f109860a7cb2a42959d5a00ec758848f1d5e17640b68e350a4a0a540f48e652c6e15842dd817910e2373c3d0913e852b00ec7588eaf1d5a05b471a96bb1f521e8c89f811582f2373a01dc1151ce605e408a8e7302da38d47568dcf227e1e743e3882100763994a74851f052904561e480a3022a38d40fe816f089e12b4153c5390ba104567568eaf0bbe03dc051841b059209f41538e65023a07e47868115034d0a9e16482a71d5a3abc2ef9565059f3834166c00122050a9e75682c904fa028c1538dcf1d5e177c07b841b0fd61fc43d5884b09861324248848b0de63acc75586ff1d3e52646648c47052644cc706903120a10b260ed8ead1d5e06a417087eb0f563f2c70681c7116a3992153c15104060a860398188853f06a413e429d8f4201f2030c0f70bba01843f4965484fb000423c81b3a2063832086c2c705e20c4c74f40fb8f4240aa051ceaf028e03ec0518ea7021a373c21c81b317d600040148c3504fa04fc1048cbd14ca0834739913b12ed09f60a380fb1d5e30e44cb41b3828e028c07d810d1d4e3abc6e78439132e14646ce8143026600a48d68c39186a10345f2836f246a354457b9181261903ee0518ea7000203ec0d9827d1d5a391c14ac5cb0ac2373c89f879d1042117475584a90446457c2e841b381f61d6475780a31d4e000428f90c50f021e147c68ead086204346e7913f0f3a1e8c41487c710be576c2af8ea90bbe14e47398e3503e653a411b81c11cc903ee3ac80011d6206cc862874d0f0203ec13dce471b9d03ee7588eaf01f6176426c8eac81f73abc758851f01463a9c01f843904f639cc2af816d10b638d4b5987c701f509ee2ed87252bc106ce3ac8eaf01463a9c000827b1ce6176c0d9894d21861e047548415082e1d8c01180df0e9e020c965427b82f205b46e78e350872149457541b381463a9c00085db129a3aa47cf8eab0366373c21c8ca10ac25a2c8678eac8367028c753816f1ede38d4756852508622baa051c00100ba06cc754827b1d5e0a54758852301450a560a3827b1d5e265c0d98ea90792146409485a904fa3ab42128aeb047214a429385211b9e38d4079816d03fa39cc60085d10bbe1d3c25484b1192a26743b18eab1d6614343c083b3109a2bdc7a686c90d9a1df40ee846084fb128c70b822303fa4d3a13dc51f1d5e09ec6e781b31d5210b40a3800126c20edc75580a12832383441790832296071c3f78e73035239949fe81d91d620b848978eac84f701740008082842b1f34a0c40a395d610b405141b380ba051c86641b19e7e0c6a0d5d5830311047e28f8525082212b4758410d8002391a07fc16f1b9d03eea7496371cc903960b68e7280171c843d187a70fde212c07285230a523ac471a816d1ce6177cab284e31cca11cc00540e5905a02847d4885f1d5615742ef85d91ce63ac4af38e6502da53a471a40c780da082205fc4491b9d02d637986771aa23aa400080e321e60b1c759802d093620c2051c0831b9d0286216807480ef53a47324075a1361c8202cc1791ce5011e1728e9c808712442478eb322ae3ac2020c473098500f623c8d331f9500eeb1b85610aee1174755400babce3aaa004c5df211e5782000c0411d5a00040058009092212342458eb31d523aac2988537259100260218e0d1d5e00246e780fd1ce6010475685df01fe3a7c01d86ff213d00ee005851f008e3a9c0218e0d01fa39cc0048dcf0002010475680c7000a00ec01e8e231d2e016475488bd1c6a14ec29983a280b3002c28f80431c1a03f473980091b9e000408f80e50a7238d40ed95d68017010c70680091b9e03f4739811f0856010475680591d5212340218e0d1d5e03f473985df01fe3a7c08f800a80b3011c75380091b9e010c70680fd1ce6010475680ff1d3e000408f83b5223218d437f80f10f4a202c44882fd0cde19cc752806d13e62e9a023ceaf0012373c0218e0d01fa39cc0208ead0bbe03fc74f8001023e0f240238cd30f461e9c3f7884b098a3aac03a80c1042a0e141c48ea5174e370422b8f9e808701dc06380cf0002033402c8e73213a3a7c0048dcf1d5e047c0208ead0e42188c3d38293053e0a644258e971d3a3ccc8b58eb30d22010c2458eaa80ef031c0678001019a0164739909d1d3e00246e7808700c616a408f80411d5a03946ce847308f611f423c8eab1d4e0edca4295e70cee399403b8eb309220b3c37d87210f3a20d444086d903c61d1481b82a10362232203bc00100823ab42398eab08f23a9ca428677018e033c06680591ce6427474f80091b9e047c05f8e9d05920a64051827c80b300246e780391d5e000408f80411d5a177caf0879f0f461e9c3d587ef1096559473280591d4e028423980768143047c0208ead01ca032c05a809f0986388c24580a080b300246e78eaf0072047caf087a710961e7c3d580411d5a177c00080cb08f23f2c26280b5021900267578001023e010475680e5019603ec0818e0d1ce6177c0048ea708f201640d481b3035a388c73286472c720456755856109160a9c22e405981f638340208ead00123a9c23c8eaf020639cc2ef811f01ca3f2c3d787b10fde212c26180c105c100260048ea9020a3a7c000811f00823ab406783b5088e475c2088531225a1bfc3898af6801303ec7068087020639cc0828e9f1d5e00040208ead01ca) (q (ReplayFast.packedGroup 6 0x1fac3d5809f08ea0812020ce65022e07842568005008a06a42ea8041013e1ea43d787d30fde0644b2a8561217239ca020c15108f211d47568eab1ee217bc0c4403b800a296c02281a9008220bc3d7803b1f96027c7548ead08ea3aac7c0856100e639940f087d680e74dec7c084a103520014000871703823ac473980d9207a02fc26e4041835200142ea8fa90fde53a4b2a8e65038239ca01dc3af083e01142ea942525be0fec1fb94191d5a3ac431a80c109363aac2f78eb31ce6421c14983111d3e0a64adc8e9c80131c840739110800b04fc000910300020024002849f09be028c00480411b9e11247548eaf0002051c0b78e350a5200ec75383af000a025420d86f314aa301c2a389c11cca53a43e787d1101620cc90c8eb31eda1c247528e9f05fa0162020c13300e638340048005093e00ec75380a30836051c09480010082016c03a861f00ee188c14995151b5e098474e824505323a7c26f849f26261c242524077812a0f4450d809b155623441de845280eb106c390879f1046039c0398ea7008a127c04a84b30a32000403a847f09be1bcc1d3867514462cdc589855710fa2e0c0da918680eb106c98583d9075a3cfc59b8eaf0a92155c59094a9168d010620d8e0d00023a5c31084df07321bcc33a40059d5e00ec753800502de373c01f80a3083601d40208e0d000200140b78dcf0f461fbc03b81fd03de3ac473993fd0352440a03bc0411c1a00048818009000a05bc01d80a308a612840208e0d1b9e3a9c0d481cb1ce640f41538eb080833544002816f0076028c2298dcf1d4e3aac1d8800908361ddc39080e708ea1e74311930b10420a4c30f86211d2e016c0b68daf1ce63a740d68299245e399474f8eb303ea0b7c46140059d5e38d400480a3000a147c29285291d623aa4251844904460622002ce351d5600ec75380090146106c02084491d525064415882f0f563ea4a748e65000a06a40e081c71ce6383402280e90ff10016051841b001211247549419105e3ea4a748e6500763a9c0bc8e7303b656ac0aa8325000a01dc23a8db11c1901de051841b283220bc42f882b104600ec75383b121320f542b082092c72157c0fc8500808338d4755803b1d4e0024051841b0002373c229803f0942010403a879d0f8e53a4732818903da44ec3cd878909bd01d603d8dce808300ec753803f0146106c0d487771c1a072c0e38e731cca4054af0403b8012028c20d814700ba112c2228eaf1b9e3aa401d8e350a52010475580752832383441793ed1f52071c03b40419d523abc71a8529000251b41db849f07e2137c0ac80b503e2062201dc0091aa201740a38001023600eca3683b7093e23dc26f83f102b229b488a403b814600240b68e73088a3aa42258dcf1d5e106c755804103ea01f40d481c700763834758807509464c8203ec1f527da383403a851f0a46385c75840419d56051c051800902da39cc2228ea90896373c757841b1cca01049f68e0d00ea06b428f8523043e3ac41a88c008083000405180091aa205b47398e6503b211147548eab0926112c6e780ef1d5e106c0d4803b1d62128c0fe80e3058e4c843d9403b8a4608549fe40099d5a3abc02085df1ce605b46a88e351d5e00240518ead0082177c6748e728013028c756803b1d4e010475785df1ce601f40048eb1095a03e428f822280fb106c06180b70922123424584b5096e010c7598ea91d563a7c2238dcf01e21e7c3d287ab101615d417d90071c1901060048eb11d5a0004020816d1c6a01f4248848b1d663aac04a922500863a7c37f8b3d14aa1b7c03f8b3e80fb002475880411d5e01f428f85291d5212b4111407d808200247588ead0146106c00080f91d5201f40f381e11d4a399408e81c12c6e44ec0e48f0d0ac20c6c0e68eab1e6e4264086c4731c1903e60048eb103e600ec753805d1d5a028c00083b5088e12b46e78d5101e6038c16392551cca04740e0913b051600da03eceaf1d5a028c20d8fad002a1e7403e95bd1b9d01f60bc804180763a9c7578ead0146106c73980f70082111c0b78ea91c6a14a4246908103b60b1c00a87e910864ce4ad495bb070a1bcc030cdc71d3d005641487c707ee00540aa40419d5a39cc07b80091d6200ec75380a30836373c09f82cd1c1a1c8401e81890f4e07f442586471d56122c020403d81ee1c843cf87a30f561fbc919956501f100267578ead001206a401e8e3502de373c0308e7303be41e2030c09d007b00240d48ead091e3abc2ec80a3083607a429280611b9e00f43e3807d02aa39cc00287c080c300240d48ead00763a9c051841b088e3aa4030805880133ab42478eaf0bb2028c0048e7302da38d403e8115007b106c01e407d8a4a07a43e3886f2d7616ec73285612c6d00f6079879d00f90026756803b1d4e028c0048eaf1c6a149410185d90b5206242238547163d00260ef8ead01ee3abc01d8ea70146106c000816f1b9e018c01e88cb0de6452c706808700721c84004879d070a04342eb403d81ee0a74423403b9d5e3ab4051841b00763ac42ec848f052a39cc01e8e3502de373c89f903d0f4e06a4425827d119d00f60ef80f7091e1764292829f0b76158401e8e65022e5aec83087d10352212c13e84c2807b047401e827d034e130c0fb884710ce3a943e5837302ad00f60d481c7007a383214fc0f710e6) (ReplayFast.packedGroup 6 0x7dc75240398926004c000800b2296383475780050e4202843d3852310963ac401d85e91d59002e7578013000a175400080391d5201a40058ead27da383404380431d56124c02580591b9e1c8407380a10f3a1e8c28f85230a521fbc7588e35094617bc0fe8e7318025594732809101c619041638bd91d49016602580391d52010c75584930026002c75693ed1c1a3abc00285d5089605bc0bc8e351ce614a4074807d15d606b489a85470b8a062a025c0391d52002c7568eaf085a01d2021c00b1d5a00e47548eaf1eee373c216800b1d5a3ddc6e783b728da025400993ed1c1a00e4754805d1d5e1c843ce87a30f8e1fbc42f80430a060fc46f68f3f0236047471a8e650a5253a2021ceaf002600142ea94df0aba38d4291811b02da3ac47868058801700e47548eaf0026000424684250016211c42187a1220638343908dcf02de05e471a8e730a52076c00a400b80723aa400580430966012c22a936080b33994ab28e72809700e47548eaf084a123425980050baa05bc0bc8e35179239cc30085292102076c07b95a90f0e0b1c00a87e926720bc403040439d5e1094246801300020edc7558043108e00ec6e781791ce6452c08684e2807700142ea80f30076043426140439d5e1094009902d0f42506411c8dcf007b1c84167400b802600040058033076e3aac8a58e0d08e6010401e8dce8017140c754803d1b9e3abc212803b0016383201ec5031d523abc212848d096600142ea82390aba216c42e8829108e56eca0c83fd1d3e3aac01694992c5a05e467b4039807200f46e7403980723ab422284a100ba0014000901f00de137201cc03b1c1a00e400483b51d5e00142ea843f0e421e9c425804108e63aac04a84a71f024dec021909f0de6012c37b8eb2809712cc2ea80012b763a7c16f80e3035e3322021c001091e12447588eb30b7a17049a8841880833abc21f87210f4e212c3d187ef0f3e1eac0738013000a1754261848f0922122c7588eb31d563c3404a85751cca3a7cab280431ce500f602e8001088e020a004c013000206cc08d8e35023a39940f0808900ca00ac1da8eaf000a1754000803d0836111c2228dcf1d5a039c39080090f3a06b43e38e732d7653a4758851f03e612b46ec80e31d660b1c0c7403d823638d408e8e6503c2044475780050baa047c0aa87cb1f521fb43d195651ce605e46e784430e4100ee00080132205006600980050baa09f489f907b119d004e7578005007638340008055015e262c01e8ea700323ab40e58e73038e39940ec85d5035203dc10887ed0f4244fc6e787f1109640b43f484310bfe01040098ea90472576a009c0131f02130c2388eaa808300f475380191d5a00ec70681cb1ce6071c73281d9000a17540d480f704221fb43d0913f1b9e1fac3ea856129ce083a009c49109163acc75588fb27de4dec7528e9d0cee004a00cc03d1d4e00ec70681cb1ce6071c73281d9000a06a42ea80191b9e03bc0208210803300ec7068055000a000400c84a1089202bc4c584dc80333aa401e8ea7075e3abc034803b1c1a072c73981c71cca076404480550352001400080af00b20aec15b924d1efe3a5c74e8eb1009608f496f882b0426006202cc2930baa3a7c07a82110fda40b43f992df1d6201247bf8e97056a012c74e823d04a100f601d8e0d039639cc0e38e6503b201540d48005000200f404e805900eb3ddc6e740599d52175407782110fda1fbc3d080591d2e53bc2168eae80b3459cad982b100923a7c74e8c1b2a2500f601d8e0d039639cc0e38e6503b206a400285d51d5a03dc10887ed0f4200f402c8dcf085210aa02ccead007a3aa4246803b1c1a072c73980050baa06a407b8eaf084a027a01ec001007a56dc6e7403d807638340e58e73038e39940ec80050baa06a475680f704221fb43d0842b00ee3ab201dc0050352175401d8ea700b2373c03a8e7300f63ab403b80e70e4200f43d18eb10fde42c203dc07b1cca01d473980591b9e00ec753805d000a3abc04880e703521754000809d1d5210b4390879f0f461eac3f7821127fa07747588ea5094615c47b48e9d149a3a7a04ec4451b4e128475d901f038a137203dc075012e00142d1935480eb016401d8ea7035200140e08e65013a078403a85ef1d623abcb5d87c90faa539c2b085631ee63aaa03ac0751d5a373c3ce872100ef10fc75740758fa6435a004c1e10072039c22080090e4211cc3ce87a71d561f4c42594e70ac24b54b1684891d661bdc263405980b201dc756800500763a9c03a80011d5e06a42ea82030bfe01ec7548425091a027e107807d83b6595429480150fd101ee22390d9035501de01d8ea70002112c0b78179035501d607482271ce500ee01d80e701d201646e7403b80763aba020c0fb0fd900ee01d8e35008203fc039ce65000a175421c87210f461fbcab280e4808300ec71a83c9035200142ea800103ea070473980411d52107c039847908ea3ab4755902902de373c81e87211d621e743d18f7f0aee20a43f7846d04220a3434380c1281e18f428f90f080e7011400480fe808307047398091008a06a400285d50002010404f87a90f5e20843f782110182077c0ee8eb11d4a12b438b85711eda3aac33c95ca808311e423a8ead00e63aaa01dc045035200142ea803b0a3e14a42928ea91d6201040e08e732caa))) (q (ReplayFast.packedGroup 6 0x13dc2cf819d298100f6585859507922d445a986c50c122aec59a803d0a5a13a4b62876b012e337c78185a9031a226444f889d10a2207c420850d115e04a459f81cf2a76080c2f68ae4807737b400a8ae1241100e6ab78d0b1aa237b468d92e72a2e1afc1e483e507c20f7487e860b169a00e401d904b13ed00f69a38b5116a62c2c29686c507e619ea01dc097268e09dc5a88b5316162c6ca418595113a2104242848708b214b425e9135167d00e635f8d1b2a2e182c6858b4d0e5a35446f693471a560b0c176827716a22d4c58594830d8a225480588dd11561c0469a87450ef612cc25e85a906d62cfc4b4835f17fe17fc0f68ce0802b00546de8015063500ae00a94b125a6111c1f293311aa256bc8c04015805600540288d510c9900ae6a8802b07ba005479f402b9aa2443400a8051230218ac3b787730056112479f8a3d0d0a11b42de854702e617ea015c015089a100479f4015aade036c3e180150c4e18a401c803f0082111c225815d0102151c0158aa10dd23ad4374807f01b6096c1869267007500ae0ae8033005600c401e4041888e00cc0158031169a01fc0ae8547154200f6af384a925aa3354b5e403b9b262c2c01e803b1d4611cc2ea8e190596383a01fc05100330d4c00c403d967e2c2c01d84bd16a500ee760863b1e4500e6019802b0062014464b8015088e112c27d8033005600c40ae80811ff2151ca358039066e07e4af390f31d7d00e60ae862909f600ac01880390632049c12d81f924063d143c384fb02ba049c0fc893106ba2fb42e74015802a00e60288019806600ac0189158802b057427d80390a8600642248405221a00cc01880db0f86014401d86bb261a41c43c38319002a24c44e9403b84b6036c3e1910d0dd213ec01580312ade0c64125807f1b260d4c18696cf1db23b347128507163500e60bf910d2ade1cb4b02930d0c561dcc35f8319009a075c1a9824f00fe5b3c5f34019a21a036c3e1956f02fa0574998930d238e1ba41a9830d00fe2d34b678d931d45005606881f92bca00da009c0cd05be5502005c8270f8a04ba004c5ef225d0006000831c800b476c7c492d28003000400980091d4e002c75480151c6a046c0028ead04fa05bc6e7804100323834247848b011e02ac7588eab02da14e41de94891801001600280151c6a00247538eaf02de373c21c8038800b002c75484a1002a38d40048ea71d5e004c00285d50f46217c01d803d0822147c0b78dcf0872157c036807f04124434578403d807600147da80091d4e3abc00980151c6a002c75483bf23ee05bc6e78439077a3aac1e084a10002440c26e8e0d261a0f2c23a80c7190d00ee3cf882300163aa40048ea700260014000841b089213446e791031f6a00fc706803b075a0ef42018eab08ea3edc1ea403b80163aa42248dcf0002004c00291031c1a039c6a880630f461fbc3d0879d0942005471a85d502da39ccab28e65267e56c4163803d1d6200ecaf485791d5500f629c849922321d4c30a403b802a38d400295b1058e046c0fa928900264cfc000800b1d5205b473984491b9e440c70680e7010e018c75885fb0af6077c3c58371204a0a3424e940f06ba2dec7594015826600247538eaf0002005420d843904f500560a880151cca078401d82a11b9e013c739800b1d5200247538013000a1754000808308923ab413e80f72206383402281ad21d900ee0048ea700260014000803b1d6217bc756827d02f2373c02081b2807700547328eaf2d763ea43d181150073004c01e401580ca00247538eaf002a3ac429281e9007205e46e7803b1d5a123c00c403b802658dc0bc8dcf000a15840058ea90baa00042508e1b058e00ec9c685f51c1a021c39080e70f3a494c68a8eab093a0ef49f18eb280770b1c00285d500aa016c7068e97010e1c84073879d1a2a1ff424e9221008e3aca01cc01502a2002c7548005000217fc0c4804f298d0056048815100ca002c75480091d4e004c00084ad03f23c34b1c80e31d561584163808d002a39cc0c481db009e020c2248ead091603dc3da401580123a9c00285d50bde05e475680eb1b9d002e75780091d4e107c0098001220638340058eab08ea005471a816f1b9e1ddc39080a10f3a148c410816d1d624c6473981fd03c900560058eab0926000400991031c1a00247538475008a0ebc757841f000a175429490f5213220ac417856110463ea442f83d529d2157c732820921c658e2005c0010026440c706800b1d5a0fd475780050baa00e471a8529002a306c2f78e73007654a4732403bad1e559201cceaf00123a9c20f801302de373c390879d10524b7c75893f300e500560098eaf00123a9c20f80050baa14a487a882f1f52217c43994e90abe399408e8f0d1d6207a42dd807f0ac24434519400b9d5e0024753841f002600142ea848d04fa03b400c84c31b9e211c0b7902d284a38d2004ceaf002600142ea80010016452c2cd8e0d00123aa401d80391d563dcc2b7962d1d5a3ac42ff8c1b1d6603b4291963702da39941a38e351afa045c00a849510861b2c263403b80123aa47578425085a01d475640098016144c02e83b500120fc468f831a8073004c000800b22963834002859b1d5e175424983b30072373c0b78e3502f214a473983f703b603a403e882f266a06b47d487ef1cca56ac99c963906da) (q (ReplayFast.packedGroup 6 0x547207dc07f06ae2d4a07ccc93145225147ed835316324a6c39c82ed161203e45a98399049e50bc55c85fd168a27cc1e8826920be2c9a07cc029046625143c5835325361fd416e86f51fae599c18782ad160e0c7203ec60b0d7e346c02988e8800f001c824835700f9001e03e835701f62ba450b80f900fa03fca54800681ff3ed403e400795d6001c0148aef244610ec53482231df903ee324807c81f300a4569807d041a19c457740b5a7ce09dc452407d80fa2be405a824f13220e6205acaf9016a2bc432d8af311a62be405a8af10cb62bcc0368af114ce082407ac5e5132102d657c873d00522b4c57387350bfa342c30686b7154e0d940368bdb157a0f240728a17038a350405a965f00761b0c60c8ebe81e72bf42d840f19aa22e14a1340ef912a30ca076c77105465732075cc1d06de31aa074c3152a05039e352927e81cb4e7c3b4887481b70bfc5ce40c38d6a183445692eb02d101360268636817f0bd40608b1905265b3c1b28c9d1612030ca7885b108d202fc1048b271a862c1459e40c385ea0a4cb6780c116322c2464e8acf128a0d9403f87350c1a1adc685808317b6492c57b826b01862ccc06d8f4111763cfc0cd807318b1036e4a28553239e2c9c3a8851081872b3c3a1858b2902154c3468b2681830a4c64e82f5159e0a4cb6782f305de2c242ca8743127e250c1b2873506de09c46448d312212176c0ef849d0ab2361480d84ed0a56012c86540bfad9e01fc30994b729361b9c6f98ded08d2264410440b79aa22ff426540b595ee23ac5694065820e1ee4032407386d201ca055c73927f5028e1ab8a54814332ac544409f8c0e323204ec60d2799020e1f08bda80df0f84886405d911a27ca009c6bb13ea004a00bd21124e9004e00b801280a74bcc316401780460074010825f1a2d004e35d8787002601742fd85a100de014c31580170662204c1f5405380ba01bc0298787002617ec2d086bb22521cb4307875f0c160b543138af5002e01f603f8af880a701bc009805d0d761e1c03e862d29621cb402991230b4217ea03ec06f0d761e1c7c480510e32135c041406f802601749c540138026354435d878700de01f400b86bb0f0e037c04f809d2a3641c204ec1ff00ba01f4a2f809c813f01f400b86bb0f0e1c44a8d8b6080fb004c03e89af0d761e1c7be871880fb01f40098d5118ee3db43c3805d208d01be63b90891e89004e00b8d510026170c03786bb156d004e2e185c50d761e1c3058751013e3e3c37180130e21027e3a894150c1652cc2e286bb0f0e3d1438c81052412027c946924b0a21027e02f860b07d6527c3fd409d8bd21e1c8ef883880fb00a435d807080f74eac387406f8bd201ba02ec6bb00ba1e1c03785f30bd60fa438a801717d2096c83b835c80bb1aec3c38775046617ccb0f8c0d0641005e00b825f0c1a005c35d805d0c6101ce2cc86b30f21005e00b878719ca1dfc03996310b4201ec35d860d236a1ccc1a583570ead01ee00b8ce50d76183431596310b42527c8da859b05b61e1c38c85a309ae1dfc9c48073285a01ec99f835b0e661d5c91b833e80f71e1c35d80170e32135cb188ce50bd217cc388955521e601ec0af820080f71e1c00b86bb0c1a18acb18871909ae4e24672942d0b420fac3bf80730eae3e4a03bc01f0046339c02ec05d233d005e00b860d0d7618ac03b8071034258b203bc0170d761834315878723f655fa00bc60d0d76257403995550f0e451434d8ebf0dba1c246f6862b055a005c02f90c700ee038c7a9810923c6166c2d081950ba63ef48918d8f06be479c658833514c601b457c40779bda1aec306862b00be1a6c156895d2aaa032c18582310052067c326407586f20ea2039c6bb0c1a01d4039862c80eb555435d802900e23394268822080e7095caaa860d04be23a443c86bb1a521e1c3ba859b147218ac16d819500e61aa41af8a2d23cd01ce35d87870eea166c694933f0c1a16843158fbd0d52069c0fc854680d300c453c40659b7a0c6a01cc03915c9018e121829128e645ba030d35127bd01663a385af09ce152439c937f00d62654466908d206e077407b885909220b5cad3852e809f15e47a3404d8c1a500c12a825d2aae119c01b404b87922f6a023c28106ee0d82022c61917da45b2021cce3163501069768c84807f02a4160403d86ae0bd41b2838505260c6c186824f1b3e2f0201dc36f1ec100e659f8067272a28aa00ad56f1a1600e400a8ded296252cc35d83e507ba00f401d8abb25a6252c8c08611007e173426a8e1f099a4d0c0b28f75200230c48a58d2a807f2c2c5a886a51296115420290710ee200fc389900102ca47cc7cc85a9044900fe38390a3057d00f62688787007d00ee685956f161600e427a8b1b0b2a1ce4a5883e525a6252c8c08ded16a252cc5a6803d007500fe038953520e100f64a583691a2628aa01dc6cf0e8a2c2c352826724c6423459a836b0b5209d40d295628073342c6f6956f00722d445a98b0b00762d3430486c5007a18bc31987310e5a1dcc4f38b1b007e2cd4274876b031a305a01fcd0b2ade2c2c01e86330ee6279c58d85950e721dbc317860f1bda2d445a9803b169a1b1401c8abb1b162cfc25e879920a22b9201ed56f1a1637b401d8b4d00722aec58583c907c22c6c39c803d007e28ac5a9887508b244d4a2d8b3e807f) (ReplayFast.packedGroup 6 0x167c2ce88f883b3164c2c888f482e30234043808b230a46848d4414d80da0d445a640f581ea19a400340f593e6077c0a6817101ea07940ec8b6b03de2db20ecc07f041227cc0f391cd03b230f20f3c07f041227cc0f791cd03b231220f2c14d02e2077c4f98c3f03de2c420a6c9f303be01fc10480f5029a2dc44c283e2829b08242d2817103be01fc4f980f5029a07940f68b6e83b30764492417193e605c456c81df82e201fc10480f503be4a3c0f381f507c62d6a0fac1e7041201fc0ef814d251e0f8c10485a501ea2d745af81ed924a3f8c98b41e781ea07b40f38ab083db292c0ef817101ea079c0f68665176507b610480f504fe196c5d841e783be079603f8209251e0f8a0efc17103be082407a81e71551077e332865b03be0f440f681e483df1d04aff854d232d079628c80f5175a4ed455641df80fe03d458881e52cb622dc7a681ed03bd07966868d112bfa2e6a0efcb6516b107660c691aa82e301fc32d81711846076a0b8c1ed03ca05c40ef820901ea07645d18b630aae0f441b794ad11aa53145dd41e59fc208220b8c2091fc227cc56b873d0a32077c35789f300fe0f4432d866503ca155c8c79109117205c4442884f0252416428241e598d6308c63741df93e601fc10480f503be30fc5b580811876155c8c791cd187a16b46bb41df84123f840ef80f5041207940f6c20903cf01fc4f9839c83cb2d5c5c6836f0aae23542d485ad1d9e2e3a0f0c2352699077e03f81df1846199467841df8cb633b20ecc0f50cb62f120a6c889123903d607a814d198208220a6c0f51fc203d45d281db01ea0534190865b052609fc09888a706ba0dac67c88d481eb01b40ed807f04120a4c07a81d883b7199405b41d993e6076428c86b10c3e1cfa0ecc36514dd073e0638ab30d66501428782b9049e288c0e78f5b166e296458941cf8e6a4e7c13b8cca839b18ec77a41c98126025406980d524e504d67f09627251a541c0d683df039204d4aaa86bf09b631fc01b41c9835a589c1ef928d0102150459241ad828e46f404084ef039206b406f81610a8e2f742a141c9a39e46f494680811f6206b40fe81f32ce906b68e78cc11fc202048de94d5072d069e040802882b7083459b414f8102477c406408189de0204a464127806a069a040cfe107b6056c35c8fdb139616842ce85130102053c093948b035a488c7d341ad89de42940c1844726622a820a7d33f2355049e27793bb0102272c2ce815b0d720f6c7cc8547038e3e0420282830dde1a52040c15b010202448d5408187b6056c4e5859d034e144c3b886b909de5a1c01b815d029e060c22584470102049c387854703f243ca0a7c3db09de5a1c0ad89cb0b3a069c01b815d0b423f6c7f0922325aa0a2435c90dd0c32053c8ab8f98834f1ae430d8287038d056e4e5960b03920f6c1f083c909de5a1c7f0824f28f20d7c1ae84cf267e090c15982ad05022c940d690a502b62e1c57681a70ee21cec3a6807f039a151c7bc840506fa53ca0e6cb4d0b52173c81f84a30e2a375c6c9870d0c0a1de413141cbaa3e00da0d6cd51035a00da0e4c1c9028e28b47f08cc1251a473c0e58547267e3f6c8f341cb8b9e3f6c5f641c9888e07240e581f103f6062418c81828397072422383db1aa2094c27796871fc2056c5c38145006e0574ab08183024e5abc1cf835b252107267f08399039255b485d894a83933f841ed84ef2d0e07245c38145006e1dcc0ae812706b627da0e4c4ef2d0e3f8414289f70ee6272a0e3c6972d321a6a0e0c861000d06d65728a2b041a2cfa0d9cae51456336c59f41af89f6190c3aa41ad84864dd47dd41ab98a20d7a0d4c6131bf61a4432b41a78062007c30e917a8343152c9d9419f8f1608cc6b487f505ba0c3a0c8c6651699063eaa58be883172aa417a8ad4830b153c4ca41818e961b920bfd31f1afd030e3c486bb01863a4a092c73720e903ee2d08125021d03e612982c4817f096cb3440b781f62b8c07c8acf016e2d4c05f8b3d06ae55bc59393c106de0e4c8fe81852a1903ee05b835916a503e605b835116a503061ae835f063a0c6c121926b034a016ca5540b780da03045938acf01f202dc01489f301062d1207cc0bf167a292c57140b7816e030459380bf159e2cf42a885af128a28a410482d3168a2b8c1a98d0b04ae03e401440c1928a0304571802906a609a44f98b451a16095c07cc25f22b20f745ed40b7963201b44f98b4501f202dc59940f9817e2e4459e40b79a16096c05f859f00ce469435b8181016d030653f80bf167a0c940608e5f0ab63f8427780070412328c5a240c186de02fc59e918f11aa23042d485ad103e2ccc43d8ecf145102fe4a280f9017e03ec5718a290ce22d4c39a8209168a342c2fe824f04ae097c55c851516320304a178b0882373ae408d417d8b160f12026d555009905ce33b807e82cb16542a2415f8b4a134a058ccc5016104462cc8110821b162c086410586ca0412004c10b0011056630b953282af162480c412f935a146208fc035078d046e2d18acc822f3ae45a741159aaa312a088c6b32ad104363528480820b1ab48bb410184be193207fc613061103ee7a5806d16a502fe8248eb9159e168c07c8ae306de089c07d813f06ae45045a980bf1ffe16a42ff8101064236441ce80ae817f2b8c567836f11c2207c1ce8ab9017e))))) (q (q (q (ReplayFast.packedGroup 6 0x165c0948927239e247a005c7e5103a002c48893930021002e00883670006252410781e5010a0224043808b0e9e002c37982f5020a0c34402881b071a0dac1a68e6706860d04060933e8017002c05b4011841e23b2005ccb11291000e0b8800b12920794044808d008a000c4c189e50b1a004458880250fc21f7440888630ada15a42b58e2913b216a439187290e9a33042a1897502a20cba012c94902e2000c02281e5130602240438367001627942c691ec802327942c681e5009a260a001c003004a0042026c3670112023404381d922a10096107825b18a900460018045001600444f481e5001626041b389490f0600942d089ab00fa2712008c00312921e0c0228089011a021c2c68011017e01341b3814f004a16844e491ef22a1053e1b3858d0112023404387370d5e07d446388cd0fce218c42081bb0ad2120c10185a9096617fa026c1e5011202340438987029e1abc8a883d1009a21a205fc0890b1a4f0c684401180221634044808706ce02fc0ecc86d0fce06f40948fe7129102fe044808d22a225243c180250b422692001c9490f0601140058089011a022c05f889d10d6077c00181d90b1a45442b6814f06ce39548d386a51369053e4a4878303ca25ec0a7897c83b3002c0f2808d011626044f48367234e16644d54003801601144a48783017e227443581df1082227c3f3889503ca004c0ec898113e2000c4d541d980261afc005804512921e0c05f889d10d6077c44981e5011202342c691510ad61c7c8fd897b139e0d9c35088c6817f25243c1800b017e07640efc089011a27b42c691510ada15a44e693e513b90766046808b0d0631ec49c40bf92920234045886b017e07648d4868314a2430c49c41d9801607944c489ed140a0d9c2c68737119a1abc4dc40bf90c625243c1800b03ca1afc00980bf131227b450483670b1a1dd42d089b9139a1ce4b5040bf811a022c34181d8808b05c4107808d011624040ef8869112a011448291a922d2241c0098902808b083c0b8890103be21a444a886b017e01120efc9490f06002c10788ff011202348a8856d11f223f40a7c5a1029d011610788f10d720794479800b11be4d3414486c3008905c6005820f03ca0224046817111e623fc7d9820510d223c444a80bf8016252410780bf069a240c5199169120905c60058949041e0794044808d02e20d9c4c08fb310d222540ef898922da323c1b594d90402259a0efc1e5011a022c8b48683130e0766a8d893882e3164c005894903ca0224046808702e226048f78fb282e3164c0058949041e0224046808b22ca08343ee87e510c620747d98171017e0d344f48a33234e27b20b8c1fd071d002e00580c983ca245203ec08d010e1abc1e88249009b20fc692400b80fa002c4a480c906ce164c8b287dd0fce3d340b881d903ea077c0268a0683eb1cdc61341df8f024cecafe89390e8a05d614486b902e9076635c89bd05121e0499d95fd12721d140bad1ab22da15cc1b589610d3105c603e80c922ca1f8c41f87e70b260d9c005808d010e46140b8804d136905c639b923c819301f4005820f011a021c47a80c9120e461441d8f4d22da0dac4a4820f2086497447e89390e9a13dcae440c9841e002c47a804d12061abc03e81d90d72252404680870f024cec0ef83d1090a20f4636821311f901f600586b912920794064807d1305032600586b91292083c026807d136227e4357890106ce166439b8089011a021c458876d107e1f9c24281bd07920f4409480c9162101f63c1956a802307944bc400b841e05d403e81711276083c046808b2352227c44e88950fce210446e8d6f03ea23b4001c6a1002200340018089011a021c04583670b3234941249183234e06f425d800b07ad07d64a489b11e9625aa0b8c1d903ea1a840b881f911e907d648289b922ca453c7cd407d82ea2524107807d120a28244dc85990f02476435e859b0b3a27fc4e691650fbe07d4109c549132501f603e821313622b044de42139292084c107808d011608548ec86bd0b0a166c2ce890116220d9c39c91a7265a27e4a8c8938842b0234045890714020d9c2cc859b234e477c50342138f021e0c500407d9292083c0ec807d0f0226f448386a503f101f610781d912920234045807d042607e447e890711ea16bc8ec86bd27e2077c49c85491326213c90395f70792505448141f9811a022c1b391650fc61f9c44a81f88427083c0ec869f0d4a4c5447a89a5135226f48b2854907f101f61078085011a022c10986a50d4623d44da91650fc601f444a86831271084e27b89490e9a023404582130d02180c3994213841e17544a4889f0fce31b454d4175929207944c4897902ea26343c091d90d7a4c542cd897b1306084c636897c8427079410788f30d4a1af44a487810b3202342d7854927e224e4a8d8993130e402c8b4417583ca083c47985990d4a25240468087011646a43638171113a260c42087830b3605d48c191df12fa12cc4c387470bee181c44b42118b3e06748e59625026e0a1494c81cb17aa4b3c604420f9fde2522102c36f040302240468fb3209e4caa0fec36f12e507ee7cd894e83f31a0438e876c83eb42ec4ee41ef825a0752093c0ff2805018605380a9239a065c0cc82890476018409380ff16e507b684192f883cf5b0c35c8289060507961ac894883bf) (ReplayFast.packedGroup 6 0x41e56b854918b5014e568836f0026252c35d8b4d00c62aec029836504de146458d873924c62d443068ded221a093c08083c916160394515819b01db22b40b440538d76252c02980639a36096c8e3862d0c1e3352029c385038a2d340318abb0ee20e1400981b514562cfc56886bb25e253dc2d485ad0d9e2cd45a8860d1bda44340298257020d01ee03d800b00fe44341e48d0b04be095c127860d0d76354408a86c327ce1a549a591c32afe09d41468145081e1bac5d0407b80fe44341e48d0b049e183435d87350299018e03d80ed0e6a1aec031860d221a0f246f6824f029b028c0e28a15154a039456a407b81da1aec031860d2b1601ec361910d079237b4127800b022b1cd430680130146071435d8007022a2a8c50980e5157d04566e48f4e81db1aec031860d2b1601ec361910d079203b405181c50e16004c00586bb15a228ac0da8abb06de4d3446c88e1107a207c1c882ed0e3212cc0888b0a81db028c5724063814601fc572801300c6140c28c873901460714005807f0e162d345a88ad127f22aea031c6bb029a01fc0518b1b00161aec3ba8013028e0c8407680630229053606e8b6100f50456916835c81a3034406a85d0820f4e1c08a407b80f61c42002c6bb0c5a004c7c48d590009031614496c328064f14652405982ce2efa001c00300b10276001879280cb000c3db402f80060312005c0070696002c0178387001600bc08384208017587c005805f20c6051c874874f0ea62502005c00b02c60d2c017809d18ae0f7c7c9874f067a00040368065169a265c0e6409d8ea63e4c62b406580da05c45a6400b82ea1d4c1a58151001639e419f400b82ea1d3c3a9834b029a3ae40178029067200b40bb800b00ca561404e95bf189a01b40da8e9082ef0e041bf834b1aa200bc53190410311054601a815082eb0d2c1a28d5106363e4c1209248805f00bc6a883b524920ed40a8c031004235441a58fd903620fba017c15107820efc0118033005e00d41a582971f2e105ca7c80cf001621820a8c34b02a105c63308941002602da0a8cdcd02a2434c88f81af1aa20c6c18e8ff700b61cc429a917b04820d12083c10700150546430800b019e10440f5831a816b164425e86ad06ca1e644588ded0d86201412780b4829f54b45a64105833e00a2064c4f908024c9a060cbed217902ee05d83a4817f3c3c8de40bd974e010205dc31b031e0d7205cc7710ecd0276b4d8179063d023600f80188117040412f80188113197459740879a4257da042cd6718f6357203ec98f155d01d61bc819700ea07440e9924f06c101ce0cc89b280d31e1c2d19259250a3474a9d8a8517c6135c0bb405d997e004c9a3404585122c348d5402580260674033860d115a0d8a008d16d05120dac4cd965c801f4b14073400d834e06b2005c7b91bfd000e001806d004a2444008800d001e2364005934d0d865a9c485400d801e003400180251222004432f89390cca236400581e112b5003e01283650022205c488935f001b244400888d91172205c407800b0006009400680bd01723d041b7934d1dee1b0c2d4800f0c7201141958bdb1d7e5a9c29281550fa221dc48592a30406176c2dd892d0ac23dcc2ff400f802222e40018f41101e002c33b800f001a02f405c80bb0db2228c3e587f704ca4474195404580ba000a008c045001600941c28011073a000c02285fd041224ca022c003008a093c48d89910571011640180451215017632d8932808b246c012808701160d94ac64025922a000c03e893300ba02dc0098045004a000c0468927125a463c8ae807f0ab6247c04e800680bb2454001802500ba01b43ae865f1272000c03f89f3005224cc34680831246153448f405d8e7a000a022c9150052011402e80030e6a02140458933123617f468581011216093c0cd939f11d90176001807f008a24540148003010a24cc685860d0d6e095c12f801906a6456487e8928808b022448a4025922a22e445b88bb20163d34022806900ba00940398089800601f603689f280e7000c39e89b50f12402c39a8073140a1ad4b2980d925d605d44fc89032ce6256a039c003136a00a43c48735011a022c33b86a50cfe1b0c9de895b00e6240c8e5925923fe222c9e74025917221948288789004a48349d194cf069251946d7818f1fe60accb1b8654804b000c044808d13e627a48a8802480bb2944001805d140d01a645c88651176000c39a8085011600a42fe8d0b049e095c12f806912c601f44f880bf018226f49cf89070336030e5fe8f3e818328044b180030e6a28240338a7d120d02fe4b180030e6a022c9ec89bd0d6e4e7cb36890680fb000c0428089011a4544a0089cf02a62802034c0031a16097c12b85fd0052021435d91890186178408080af00d201fc009809d0b4d01a60198789010a069403485ab046228ec1bb9029151501361ba920d17d20d3c1d24045922a004400189f31266000c2fe88b92016023404591a91276000c4f9804d12be01144ab894f011a022445c886522a2254c41e8f9b23f22562022c8b9107a0112026c00313e622e441e8803011a021c04586ad20a2093c154893306d223b45c5892d230a246a022d3d903f62562012cfdb139100460368002801701fc001c0c90006242c008800b041a24b43388948801700441b38089010e002c0dd81b70b1a)) (q (ReplayFast.packedGroup 6 0x3b60448b3500fe00f401d807b1771022601e8b3500de01fc35a803b1a5203d201ecb3500de2b140428adb016e022439a85fd155e0dbc91a803d21562c3a044c0b7166a1994596408592ca00ea039cda923d201ca03dc60d01d901be75c803a80cb1b0c364814e808b12ec003403d8cd6020c003403b808a0d6401e8065008a287c042803b00f61cdc63d806f158a2b6c5578b2b06de1ac466d407b80f6304201dc03d165a1cdc07d8085143e01bc022806500762b6c5cf8ac5165e2abc044836f0d621e049318cdb1ed62cc459582ed09a2242207dc649008902161a8804480df00f40378b2c80f718d4329808518be21ec86092f1102a34ec2d48f4d276e4d4a037c06f00f602dc32c8b2e81131cdc05b8adb158a1a74597407d88aa115cb4483ff07e101ee0228671008a476432485a680df011463d839b15fe011463d803b03ea207c0378a1f16560d4443d8ac480df194c56d4045808a2cd2032c045166a001c1ab806500de152c2aa8b1d1d762caa037c649161d01963248b0f06ae001c0328667016e1d84044406586ae1924014803d00762a3462f8a7b00ca08347da8d5c80cb00a462f800b18220d5c0039409272616a440b87df109e3fa40d081bf0372142c69d8097031a13943a68e130a8605b4742403d807a018e93b86bf00c500f60228b3500ca0d6405b8adb00fa01bc6ca807b00ca00ec07d8b8f0d5a00f207dc07d00de019401d86ab007b3654587873927f60d4401e407b9baa33342cc8a7680df019402280b7166a00a456d802900fa01940058007193a2bfc56284bb0e920dbc7e286c30d8e1b245988181165d00f601e8b5c80cb01140518b34808b031c03f806500f603ec022888f1a16597c2fe8aaf0d5a01bc32f8b2e80df00ec03787c3161e2e7c99e8b1c81f7019403d8735007603ec01c8d0b0bfa093c03e8adb155e2f040418b9e81f701b4562407b8cd6001a038c07b016d019602280b71a16093c30686b70bfa1cd498683c9143e2abc0728afe808b28cc04c80390696304201dc03b00ca0d9c0388c5f008a02661a98a32808b01c401d804500fe35b2038c045018e2cd2032c045152600ec0638a8c808b0d6456d8367143d00ee50f803b008a17f412d91ad0c6e2a3c6ba836706aa318a022c04502e6287c1b38b35235a0d5456d4045943e00ee1b48aae80730c941048adf002f005c1b7832500fe08243ac804506ce00ec176806525e2235401c94f308d22cdc30986b9051254b43738098807301c401c8afc80e335e430986db1ef62b0c38995cd048e52dc203817080cb0c9403f8209002e00ec176804500ca21ec03880fb0d6a1c443c38b3681f701c4192807f0412005c01d875929e64f7c2344071864a01fc104836f002e01140329393040621ec2d4803b05da0d9c3ac86c312e201c4a7984690c261b9c59b80998eb216c4a798d5106de0c9410483991be6526c12980fb11c60dec0bc40718db625046c18d7880cb0dbc3a1881512fe019201dc325008a0d9c3a18baf25ea00ec3618065903222ec7a08817064a011410487590e6a044c04c86b500ca25040388cf51af2293cb3990c1179a02046a74065864a019456140998b521d64a7985b126a60262089c81f06ce1cd40a28b0281332c9c47185b51eb635aa032c5a9103222ec7a09353064a08243ac86b51ef601c49b28171121e090c1cc40458412288a00bc6350eb253cc192801700fe1ad431a832504121d644a08a2300e21b0c1b38663000e0dbc31a87430eb23d8417694f300731ad47c840178e860824511836706de005c0ad94092726205c40c88150fbe20447a6877b0c721b5c36a832d06560c5c29281e9166e155c2d6806502aa1f243ea819322c61efc04c8112802f0d9c0ad905a8023564c6a8801100520d741bb8a9e8023005c0088ad10d7a0d8c0c6835d06d632145aa8ba705820bac9cc8d2914be472c59f8b3517be32a499585ad196900461ae836b241a004200bc6bd06c60c8415f82c3060e304a008c24f002e096c0088b46802f503cac98ae5001606bc4a58abb06ca005c5a886a70072004c3c38b4709c22e5c28e82030792317491f401795760d8c0d786b51ef62d340218017166a067458586b30365005e59f874515ca0d9498285870d62005c5a34043802627d46948cca80230d8c572800b1296096412986bd00862d4402295fd166a2d343a2860500222cfc0a981a716162c6c60286af07a23232008c18d129616b42c380111a1228ac59481991881010e1b1818d15ca002c0d786a300862cfc0d991cb03322cd4585815f0b5a2c6c1e888828087252c0a981a7008506be39b8739168e2c6c0d6c26f0015069e1c28b4906ca262c55d4017852618d45728365002e014c56880b717320c34b67836f0d9230946d28b931b41005e5728365167e1d14192800b04de2c6c39c801716a21adc30681a7118e218c5358b3517e6000c59441a78d662c2a00bcb1b0e722b941b286a70c121b3c00b9262833f00a4005805315c90646123952c831307fc2b891e682f31be437e8d3082ef19640c84175976e34da0b8c9ef195d05ae06f80cf042d0426084823682d306645d38bed21f6235a007c00f2169059e0b5835e82a31b0cae6414d85da4fea054c0a7015245b46bd8640822b1b1c08a407b8bfa002c0148ac300f505163559620822b226446d93bf2c8d) (q (ReplayFast.packedGroup 6 0x225442088dd021a01f60dc934d0399010603e8381060e0bb435e89f500262e245018d2904620dac5ba8041055e017411d8f6b018d01f635e89f51a5232e40098b75014a0e0a036cb7503e201b4916806d0d7a01f40098d2913ea0296b0f834b20c6063c9ea407d83e201b45ba8eb9021101b603e8b7500da07c435e834b070625dc0e180da80db061403e81f116ea1af411b80fd02f60b041ad806c80fb042c0c281f116ea1af476990491f1608dc91180fd0206060416080f906b6096c4bb80a51fb2002c0968b4b00f9094e3618a2e821706140f88b75021641b20c2c7870d7a4cec2fa85eb07d21c520bcc185000d05c62da817126d5005e00b817882eb005c0ba4251802e2d1a0a9c01702a5004600b801080cb005c032419f802e067a029c01700a5041e00b810680bb005c02e41b5802e06d20d9c0170365028600b80a08497005c5a64249802e337a122c01717a1090600b83ce847b005c325423b802e2d2211cc01709c108d600b8cbe8467005c64d4231802e32da112c0170e15088e00b8c608443005c25c421f802e0c0210ec0170795085e00b8bce842b005c5cc4213802e108a108c0170439083e00b85b28413005c2964205802e5b3a100c017272d07f600b96a483f7005c6c941f9802e4d1a0fac0170e4d07ae00b8c6683d3005ca2341e7802e50aa0f2c0172819078e00b891283c3005c50741df802e356a0eec0171a99076e00b8c7083b3005c63e41cf802e33620e6c01717f5071e00b8cdc8373005c62241b7802e341a0d8c01719e506be00b8a2a8343005c539419b802e2a620cac017147d064e00b8b3e8323005c4a5418b802e2ea20b9c017179505a600b8b788293005c6c34141802e308209dc01716cd04ae00b8c2a823f005c52b40fb802e2c2a07bc017176903ce00b8b2881b3005c55d40c7802e2b92061c01715a102d600b8a468133005c58d408d802e2a02044c0171a71021600b89d08107005c5a8407f97ea00ea03dc4f1007501c647b81e680db0c741a5897680970af451b403d80660404a8a403999aa060a017c6b5008603640ca401ba34a00ea00cc7530189005e01c85fd002e012c2ab918f117222dc45f884f10ca3d3443f8019007616b44738149216a45747e1950f23a223543ec81e3092e11c416b80f7123200ba00cc0170096155c8c788b71e9a22e4805858f0072342c00c85d500da23bc5088a190d66006c548836500e2068491d812b143a59bc5129461144e1adc306807b007a0f74200811e80f7463c45b8f4d0e7a0dac1bc83770ef6197c36180b70f12102a036c06703365554061404b80e2006401c804b0106286a025c039002e175439a80fb00ce2bec5558025016e02d44b28ad6803301c40258019193a254401c8d0b002e164c0368bdb01060f241ee8d230aae463c45c884f24be14240948f3f20a6069452191e68097005c01d8019193a254401c89fb1722348a00cc0391a16012c1b48b7f121a01c40d08257003205ca025c0391a16093c00b85930e7a1cd403f91091ca62f6c35b860d0aae001c1e483e11556039457d4039802e17540638b030b22012c511806d00722acc67f83692212436c2ab8b2101122c4a01cc07f0072031c0258399126a005c129825922da0dac6b08b2119de0c14a784039818e012c01c93408097012c00b80c700f600ec8c985a90b5e3b3c590407b8096463c45f887f116e3d3445c8865109e031c581892f002e16b47e1950f23a2235425a84bf03ba0b5c01787d902922c4c2d281411fbe1394079404b802e031c2ab855116263f84590401b8096277a00bc0c700e201b4046807f00f62b7c59b8ac9002e0dbcabb80b7073a031c56f873515662c1491a8b13003642aa03dc06d011a02640388013016e04ec03f86b71a16095c2fe807b154a2a8c32f819305d2021495a811714620f240c8407b80e2004c05b813b17b61ab4685824f00fe183435b85fd00e21cd41e4807b141a2a4444d881702d2039450a8a131c722eba0b4c735157e2b540c593fa8133342c127806d011a01fc30686b704ae097c2fe80c70cee24f4038873515ba2ac40b48ac706de48d405b930d160200941e480e514410236038808d0132342c12b8d5102e743f45ed409986a601c40638935166e1e2c52d87f51ad208cc16e86f502e602645a141a7856228da0d0c25f1a1505a62c28b870a31058e5e189a1146d04b68e08163252d03d62bd803a818f031c75c80f50b4601fcb1881da80f70f7430695550d6e095c79f812d0336071c0b48d2e804b009403d41918e6a0dbc91a81930f8606442fe94551555064e2fe8ab483231cd41b792350bfa2ab200dc07f0a320c946a8801b0b822a5200dc19d1e5a472c00d828d1f3906060f88fc9177902261048089010206045fb8fdb039d06067ed803882f330ac614946717f505d669b8cd902ea15920b8c36b265e159a0adc59f033a472c8d28d8911ca0a0410885bf1f3a340c3204155857a26420a9c69f1a52108a05dc3530175053ea0792e8828b3bbc77485631cd9044e21a844f000d03ee7f28071801601c2079c5871eae51342f140ed82ba14f4541407180fe0224003866b00e1022603f875901e5021635b8bf1032100f649b85aa807700ec7f7803c80df1984003403d807600f459a807f00de0a4c03d8089165901be0768b35010a01bc03f839d0075) (ReplayFast.packedGroup 6 0x5c0c7818d1316412c12882770512020c0f1860700e6227444a886b11ba3d640e38853036d018600b818f031a003c4c5904b04a245b41ae808303c609dc303806100e622744358f5901f501862748098808f09ec03e401b8d7235440309356802f0d7c007801b00e2412c12891ab0106181c4c581e30b52005c6a8804709ca0d8c13b828500e63a8444e817510d605f407d4047801e006c03885a3026e011a038c1ff12ca35442d196410f2a3b4411585ef23ce19042568112808f003c4c5904b12ca006c8d581ff0b520dac12891e701060b641b1827703f6333a00dc01b1fbe003c1138047001e25942d181d303a204a403891e7012e003c8258153002e262c128808f06c6020c13b860700e6226444e88511082055c0e7858b168101ce33e80e704f501c600780471aa2412c10e807106fe3b242ff4071808e25948f34047801e086c00785a303a60d8c158899080370dac007898b1aa2168c825872f0e620d8c8d5827705020a1400d92e504360e04b208f55039601c489293ea803746ac1b182770e621cbc1b58017001e262c4b2904b23ce006c02384f9077213cc0388251010601cc13a821e80e70514199864e80e3020c128824b03f61d146274047801e35441b18285034e168c0f7401b878608da00bc00f1aa2168c1af9625026e0d8c0e58281030a08c401d81eb03fe3e746819026801f003c0c781c3001e05ec0c78071008e3c940d2801704fe08c4068828c802f006c1b5800f031e05ec03880471e4a4e8c8258251002e085c0418459012a4dec99b93f718a2092c0f584a9051601fc397873103964b8432b401b801e006a038c00f02f6063c3c6877506be412c1288017042e003c0bd818f06d601c414282b503a607544bb81f1012209fc11890b7030a06040394091810611649fb824b0ea64b34a64846b00fe01ce09e8fa480e3063c1b14017801e063c8d5400f801e46ac00781c3209609440418217017a01c400781e1029206dc2d6845b27e2092c00b812b06c609dc1429155113a21acb12827100e623a200bc1b708b616b482582510c0e1cdc3a480170e524aa41af886b06d6237c9954071801e412c128807101061b1c04881b108b603a44fe81dd11323f84443885104662c446db8c9902ad024604186c7209609442d6836304ee46446674071a356003e0078192802f06dc22d88a1025a13a40ef8fe10111003e75c81cd033206340489625001e0e74038916c801f161c2d68083002e003c46c8865294a41941488286801f412c12886070b5a3bdca65932b03b206dc1b5835d005209dc0af800f011107360c68b75017a0a540d881b9052e3ae40e6429786de270c6848286852b0a5406b8082852b412c12880bd0022181c1488869112a483c073429188b63ecc9b794a103ba3f84588428d830a0604b1281ca851705ec0238f25034a08c4648803a834b05440d2803a838700441af403f807e2da20d2c1a5038645fa143c1c71fc2073a141c69f03f2412c749427f831e05ec11a427d823a538213dc6c7036d09d607d80e901e509c60a48f3903bd09ae0b580f484d3432c0b941ab818e2dd4a79419f849625040cf806e831301ec0b5851682172b2c05b8659159101be03780b6817b161c2c581b0815318340a892bf2aaa1aec969862b04d20f74080819d06be0d8c0548ba717da02f40c4820d00762784ae640a98f12042c05481aa84d3028c0cf4007884e001a132c441000d098e217800684bf10f4003425d886e001a12dc5610b4d09562b085ce8483158481d42378ac211ba01dc57d007508d62bf803a8463160401d420d8b0600ea104c4650075068e0d1803a8403119c01d41eb88c600ea0f2c5bf0075070e2e3803a834b172401d41a18b7a00ea0cec1a50075063e0ce803a830b13f401d418189fe00ea0bdc59f007505ae2ce803a82b7166c01d415189ee00ea096c7470cd904362c5871a815303540b5408f811e02a2085c789148901d610c80748213036c12041038b1e2f5a001c58f000503a622d85b501d10196032877a81fb162c64540f994ba5402026c04d28c502ee3c4802920a2294c05d965f235e314206dc2311eb6080206bc01122d9029e01481b4814b0654106816880db0f340034053889a1084003404180a6031a01cc4e913d50046008809300720eec12840398512020c3518b7506d61cdc02081b3051200e45f48990807301045ba8039000e0a241ad82e300da1af4005838317da07fc45480a7007602944c882b101b502960528192814f1c643b8857f26fa15f2052c0830ac216b481d8f270372073497881a080730a2401c904b046a2dd4049815b01060dac052824b04124fda052c06d06b600e405382e30126035c05240a78d7a029c26a80dba5f6074a06bc0df0dc228ba052c36b0512020c01c904b04a20d6c049827700da19048178991152e0ac460781d302a2313a01cc04116ea0a24041828506b60b8c049827700da0dac35e8a4104a2029426a8e01099a190488a966b01ae092c01c8a970d86303c62740398ca21124201803881af1d1406b40a58e26079413b86c3178e333c2d487190ee202942bf857d07862782052c03b0b5a07ac1b3819a8083010405286bd1a521e1c65c8a0b0e31029602086bd13ea00ec0098251171225b43c38b750702298413b828901061c6425984d1043a57343618c2d113a)))) (q (q (ReplayFast.packedGroup 6 0x2f8201ed4312cd500c60418d51002a2df41288607041e00144d08751004e0894127962900960f240158151274a0424204845280573ee40188c1f29c1005601382251aa20014125804d033e00ac00a8fb9020200f412b8121023a49245e98f8b0305013604180db1406083c45880ef118d009e0418d51000a00a43c480271406083c026805f84961d1436780db00be0dac1ae8277009226da02fc0db009226ea026c0290f12009c026892b017501663a8800500b1009e0028013252a096c00a8fb9033a0402006c0050152004c12d4009813e020a002c009000a0032004c329000a017c0a380be800b00240a391bd0c4e001402f864909de01bca09824a8013051c8d9877300be18b44049610800b051c8de83e70d76492c0a3928d00be46cc3b8816b00d2189c00280090ea24aec013825503e649e2013c05f028e4a3435d924b23661dc40b5806909de33042a1853f01da024c069802916a900260a391b30ee2017c94686bb24960f9c0b5864900d2189c00281c505aa009c0c181870a8e00240f9839f0e31009e02f8147251a1aec92583e723661dc40b580690c4e057403680732aaa009a039c77120e231a465386f12b9901b606a822e80d31aeca5992d305aa18444048a7126863e940b08254806300c47dd82432b26538202fc26f07da19247f0808100be3f6c11240498092036202fc9171fc21924128824b0c0a02040fe84ef00960f24a46404b81b63232024c369035d00feac994e106c500de00b86b7003500d613481b0804b3ae44b280172772003c00d86b700ce01244c891e70c5218945e98257031e0384078824112aa046a00dc965007201c406380210072088c0108eb9006a04ac00782050036007404c85890e72009401c40358042003c102801b003a02642c480aa804b26441278bc08047275c3274021801e009400b401d8b4a35443818017802e006c01a8037007e259401c82510d621cdc0079623049e007404c84e9004208140388f5f04ee0d741b1836b031a3dac7e385ad03b5008600b801b003a026427480352c4600dc01f8965001e00e412886b10e6e04c41b1818d018e0d947e385ad0325007601a962300be007401085a5021d005e01a801d004200dc01f8965001e019c12880390ee6008cb1180172c7e017c0f3818d021e1ac439b81f500e23f1a011c00f006e019c3b98017001e00dc03386b50ee600d4011801d004200fc4b2803904a21ac439b9623124257bc7f08205049e58fc101818d00e21db4025881f09d20e5456b404b8eda233440f880710d621fc1ca82ab0ad6076c0dc84731e3500d6007803700ce3544034801b006a012a034c991001e00dc03389650d6a081401f803904a21ac439b8daf06ba0dac5c080c6806b00c401a861b004d012e1308990807f14640078067017a04bc01f40498196086c0cb910e806f00dc3b785a3044e04fc7b289910bf601240eb403780d2003c0258199032e310c694801b0b462644113806c804f00dc14787970d3612ac013406d9b2236bc07f879706ba1a6c17595f11e6212ac6da83c3004d012e2d1800f02aa0d8a00bc18f002e3c5c6a8804b06c501a6007806900361dbc360818f0b4635441af8363284e0b8c010902303da074c10d8f9d141607942fb406981f6003c0368c430f1601a4360406d80e6020c22d858b04a2003c13c803901e601b405b86c7258e01c61b280c680db031c22d858b0d621cdc1b289bf04ce1e448d388410496221c038829b090a0f245df806c80e33c141e48bbf04b901a62d1822d2a7601a403a807080e7020c22d858b04a2181c9b78869112a039c13b8d1880e32a148954061804e49ca01fc18f00f6052c2d2818f002e3c5c09c90228073003c06c4025804a3a4a00dc18f1aa205ec3ba801b007e018478b8017007206041af8363006e0b8c5d5403982f6005c78b803b0be200e2030c01b00c209fc00781a1022d018600d817b0eea003c030803b0be2074c72c836280c3006c01f818508d500fe6218d29001e037c0f2827f08b2082425384ab06be479c04181f9284e0daca1093f70495006e0bd800f00ce00fc00d820904fe08c42588cac807f50cc1b1401b82f6003c03380171e2e006c01cd64113aa00da00dc17b003609fc0f990b68037003c033801b02f6005c78b8039007e2ffc01b8ba706c601fc0c08693257e562201fd63f2c4500e607181f106bd006e10c8228802f06141008230801f003c4c589650b46354400b8197033201841ad803901061ae400d803f06fe023c8598c831b22006647b801917dd00fe35c8d51245a3cc401f4039802e003c4b2806106b60dac0c78197031a262c82582510cee00e45f68383245a53b4173824100e201cc09a8c0f01f6116c36391f1201a27f2039c6070d460a4c07d86c708b658345bb8ed51d8a3af42dc85b715ae021417b823e80e3005c007896500c2065c01c838305ce19dc4c58bed29da412c12886a306d606640c7818d1aa206dc038845b27ee092cb128da917c100e682582510c0e1a8c33b8017001e25940c7818d13163544039813500fa06dc044845b00722ddc127816303f501f682582510c0e1a8c030836b002e06640c7818d0d8e03ec22d876b27ee1394125962505b101ce030836b002e063c0c6800f131609d4038c1df134606da030c06100e213947ef407180c20d740078965026a) (q (ReplayFast.packedGroup 6 0x2401082510e6e003c06d822500320dac01184eb0b6a4cbc7e34023800600140794019803e0062004c00f001207f2010c003028e062200fc00f001100660fe800f044a000c00280f301b6094439b800f00064dac03d81471ba606ca00ac01501b6000c002817901424aba00ac035033500460018005038e05e40d8400f9fb6000a006c0dd1fd9000e0018029004a026400880150de6000c0068105180e03cc00190530252003c00f84e7232a0044024400f801e036a008c003002202cc1284011802a196412580110322000c1a989a1162d004600180f300320944260809909ce0044061874901f600540b2884d10a23d3401040118022000a010c115010645b414486b906d6019200cc0b30005005605b80150032008c01080030f12007c04c819301e641340814023980e00860018b750019006600a80b70026000c0148b7506360c74017805b1b5e58a464093af297900561a98002801f000c01280288007000c05b8099001e06bc063800f01b6000c00a80190e7248d406c40198006005410283670e72003c06d801f06d60d7413b80d906de3d7c2fc80c2801f3ae400780370032005c4c893b917a604fc11380cd015e4502001c0090de600ec04c8739003e031c06c836501f61654466886b1136236400680f3048a05c401080030186064cb0f80130046093c11c8250804306bc06396d106de3fc41018dbf0369007e34f801f042a07f44a880fb0d66062c0098173004200340ca80f70b5e00c40b480a525e24c44960813a803f007c5ba80088047056cb18401f801202cc109401b80f2368a00cc037001e019a003c263000e377a008c88d06ea4834a318323069251945f487532cc20d0a004c00f01b6018c1288737002a1af400894790032020c351801b004600ac1ae835f050206340d1801f0336076c58883670eda1f9c0048321063604a40de809706960b140a68140801309dc0418bc70d861a8c1278be9001228bc6dd401f80220d7c0d1818d06ba0a0413b802304a2020ca3c800f01b600cc00f802702520c841278be900720d9c5e38253047900e656b8ad9010e06e2013c2510c0e1a8c39b80db004e363456c81070e8e16bc2738ee700d647f44268ff52022215c395820704161b44369852f064e046404e401f806600441af819d031a0d7413b825101061a8ca3c8737001e054400f81291b1a2cec7df81aa803f036c19082591f7e092c367801e8067003c0d7402b828e0054008835d050a006c1af819d2be605ac03d80050046006428d83211d962fa41359589094612c4389402382b625b200dc023031a0064041801500c6006c008835d04ee094435180fd01f5009e0468ad71b1a2c42011c1c30029007e11d8bc68033035c00ac00f002a008c8d5801926ae007c08e805b004d007e00a801921660a24011940f22da1ae40e4831d066a32cc93992cd2911006600a8023003e006418e4027a3560a24a0793770d72072447b812717de013c6da4019a3560a24a0786b90392047402a8018803f005401191ab0512503c35c81c9001e009c00f8033033a02b40678060804f0a248b683350d72031447b8057029d008e0118ba7001e005414486b9054a00541448c84804745b400ac01b002a02dc03182510106181c0f18737001e036c45888c7112a3d3407c8749018500560318251016e008c00a8176804702dc0318251001e036c11d8124802b354405b806304a2020c30381e30e6e003c06d88d9002a006c458889501f21d1c4d38ad88037003c11d4015801e00541b381ae802b018c128873703c6003c06d88b1112a23646a880b70106181c07c8747134e03ca006c00d006e019c649800d006e019c00d8773002a008c01c8071002e006c35d85890e7200dc04182831136231c46c88930076009c0158046804f13a439c8ffb031a009a01dc01700361aec05b402b804a002a013c45b021a507c8d4401582a206840c7803a801b001400680150056036406d809900921ce4013402b81b200140068015013206bc39c94f3221a37b430686b70792093c07280fa804f092c04181e903f6498c90889b68047001404c4015802a182cb378e8f02a200fc01186b700ee0a3c1d54023801a00543058e8f2cde054401f8751004500564d0800d1aa2036c0028a03042200540418027044a226c05b88d9018e16c46b78409018605649244027802a26843a88d51004e1ccc30b8cd520a5009e27d81510056414200ac00d0422001450189a10ea2184c747873302a200fc13b954b051e0d4c6a880db044a081400a816927f600f200ac0db044a3d7c1278d16801b00540068751228a308c3098f7b0e66002c12381a8801b00540138041001a594a020c015004e18346a88ded10f20102018c02901164142013c027000a00c201ed249027500c60fe824b04a2181450180db2d72026406c8049032603ec12488cd09da0f443f28c8d049e0c8409481bf0bbe4772013c0150d6a001400981fd2c62010c1288a0302b6009c09483212a2a54acad1805119fa2502013c0db0092233442a809909d2059407d4015800a020c00a801300ba280c013805900bd009e1288a0301b600a410e8225001222c4127883f013203640d780fb06420444094825f23b900560418d5101b600140138225002a26845be82511406083c303803106420c6c01e8cd50c2e093413b92750d86) (ReplayFast.packedGroup 5 0x18e400bce4d1e02149477f400f80060d64002863504e60004004801327ba1bac060801a801b18d40068003000a0024009835914aa1bbc58f8c2f17da12c4007400d801a000c002863504e60004004801306b2004606086391dc90036002863504e600040098b1f001a18e477f85db1e0100360018359000a00240088ee5001a3a22008c0050c6a09cc31c8000801f3b8c76f8ee0801b07c41c140058006004c0708011001e54941758f95002e0034002802d000610641df94d3017203d200dc00107424bdc2928e10800b000c00783590026037400882e323ce005c002800d063a050c094819d0c923e5452a82eb01c2006c3b340198012004c00c401b96460024009876f0ee21e5c00e872f01ea534c00d401d9646002400989e300371eec00cc17f23fa1a3a00bd56f0005003e00180090026002c0078f8b1cf63e5477094a9002203740048013001a3b8c2ed8b1f0a4a148c7208edb242e048ca69820c802b3e54001401180060374005831d23ce3fbc13e400b86b2000a004c00306b2000c7ca800300120dac3a7968506810026001831b063a016c1b5835d04860d7c08e80071aa2002487e918128fe1d9a004c00306d60d7ca5492171f2a0c7418d835d04863f4c52a82470026042c72480b704da19640018b2301d615243248b14800f000cab780030022003c004802900160d5c18d831d00b6004c3248133000e1ee406589c72ace1d9402991e70ee21cbc8ea9328800f000c1ab8015000e000c1ab80091bb9005600183570012098c1328ef280273ed4001401180060d5c7da800301461362007cfef000500260018357000652a4001831b063a016c014800b2cd63544004874b082e2e54a7c80cf0f720702004d1252c6a593ca2b80df13b6251a002c31d02de05b490b81668007000c0048a750006051c00480110026001400781e70311003e06c80090022004c0078017044a036c001826f000a00541b5835f031a006405381b903b6047c462809b23d606ea00cc009000606b41b780c2802b00240088013002e000c00281ad181e09bc3be88e111be207c43f80a7001200440098017001e089406d800304de00141c781db118a178a008c0d901f6005c1248215001e0c341028017044a036c001800904de06b400c80450022005408f93fb0169006610a800f061a081400b822501b6000c00481ad03b204ac1b793fb1b4236645d380b080230044007830d040a005c001800904de011400a8a87285d005600d8d9880230044004800307ce35440a3851504ae0c82008c0090006085400b83c9001e0c34102822501b609bc11084d91b4600540084017803a000a004c017003e))) (q (ReplayFast.packedGroup 2 0x2600194a90006004c00a800116720024591864924162c52000c0032952000c31a8005001200341ac8a5500021bbc5f684b1095e10ca000c00306b2001431a8273000200240098011000618d4006800f29a60d6400280090036485c3758e6b1dba3b8c2b1820d046a1cbc4b7401b801a001431a82730002) (q (ReplayFast.packedGroup 1 0xd440018a55000600240038001000a19240058f950dd635445f683831fd61bbc0fb831b063a564c7dd8129026633540648b23002e0064aa590fd2219) (ReplayFast.packedGroup 0 0x183570006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36120 : (runProg 6 (evenMask 217) (s36120,get4 s36120 0) p36120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h76 h84 h90 h93 h94 h102 h108 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z754,Z4663,Z754,Z754⟩,⟨Z1793,Z5467,Z1793,Z1793⟩,⟨(R Z2506 u108 108),Z6910,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u76 Z185 76),Z3763,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1051 93),Z5019,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1945,(R Z5654 u102 102),Z1945,Z1945⟩,⟨(R Z2744 u61 61),(R Z7447 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4095,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1217,(R (R (R Z5141 u20 20) u84 84) u102 102),Z1217,Z1217⟩,⟨Z2131,(R Z5745 u102 102),Z2131,Z2131⟩,⟨(R Z2902 u64 64),(R Z7767 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4439,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1591 93),Z5250,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2346 u125 125),Z5844,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z794,(R (R Z4914 u20 20) u84 84),Z794,Z794⟩,⟨(R u52 Z1821 52),Z5492,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2576 52),(R Z7072 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z270,Z3818,Z270,Z270⟩,⟨Z1090,Z5054,Z1090,Z1090⟩,⟨(R u71 Z2010 71),Z5672,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2774 62),(R Z7584 u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4154 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5159 u20 20) u84 84),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2191,Z5769,Z2191,Z2191⟩,⟨(R u57 Z2939 57),(R Z7823 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z638,Z4506,Z638,Z638⟩,⟨Z1650,Z5271,Z1650,Z1650⟩,⟨(R u126 Z2386 126),Z6497,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),Z4954,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 Z1837 52),(R Z5604 u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2652,(R Z7248 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z3864,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1126 u94 94),(R (R Z5092 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,Z5696,Z2047,Z2047⟩,⟨(R Z2821 u102 102),Z7626,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4178 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1389 u89 89),(R (R Z5178 u20 20) u84 84),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R Z2237 u108 108),Z5793,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u57 Z3021 57)⟩,⟨⟨Z679,Z4554,Z679,Z679⟩,⟨(R u65 Z1701 65),Z5290,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2431,(R Z6775 u108 108),Z2431,Z2431⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3732,Z88,Z88⟩,⟨(R Z913 u84 84),Z4996,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z5627,Z1897,Z1897⟩,⟨(R u52 Z2672 52),Z7280,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 Z332 71),Z3886,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5122 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2081,(R Z5726 u102 102),Z2081,Z2081⟩,⟨Z2857,(R (R Z7737 u28 28) u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u76 Z526 76),Z4240,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5216,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2295,Z5819,Z2295,Z2295⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u7 Z716 7),Z4614,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1752,Z5441,Z1752,Z1752⟩,⟨(R Z2475 u64 64),(R (R Z6844 u28 28) u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z772,Z4711,Z772,Z772⟩,⟨Z1799,Z5473,Z1799,Z1799⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3780,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1058 93),Z5027,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1977,(R Z5658 u102 102),Z1977,Z1977⟩,⟨Z2749,(R Z7452 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4122 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,(R (R (R Z5145 u20 20) u84 84) u102 102),Z1228,Z1228⟩,⟨Z2157,Z5754,Z2157,Z2157⟩,⟨Z2914,Z7782,Z2914,Z2914⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4455,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1614,Z5255,Z1614,Z1614⟩,⟨(R u62 Z2354 62),Z5855,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z798,(R (R Z4918 u20 20) u84 84),Z798,Z798⟩,⟨Z1825,Z5504,Z1825,Z1825⟩,⟨Z2605,Z7153,Z2605,Z2605⟩⟩,⟨⟨Z290,Z3826,Z290,Z290⟩,⟨Z1101,(R (R (R Z5062 u20 20) u84 84) u102 102),Z1101,Z1101⟩,⟨(R u71 Z2018 71),Z5677,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2783 62),(R Z7590 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z440,(R (R Z4161 u20 20) u84 84),Z440,Z440⟩,⟨Z1358,(R (R Z5163 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2198,Z5775,Z2198,Z2198⟩,⟨(R u57 Z2947 57),(R Z7837 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z652,(R Z4519 u102 102),Z652,Z652⟩,⟨(R Z1656 u94 94),Z5275,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2401,(R Z6727 u108 108),Z2401,Z2401⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),Z4979,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,Z5609,Z1851,Z1851⟩,⟨Z2658,(R (R Z7253 u28 28) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3874,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5096 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2056,Z5705,Z2056,Z2056⟩,⟨(R u63 Z2830 63),(R Z7701 u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4183 u20 20) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1421 90),(R (R Z5183 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2243,Z5798,Z2243,Z2243⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z685,Z4567,Z685,Z685⟩,⟨Z1712,Z5295,Z1712,Z1712⟩,⟨Z2440,(R Z6789 u108 108),Z2440,Z2440⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3738,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,(R Z5004 u102 102),Z958,Z958⟩,⟨(R Z1919 u102 102),Z5632,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u52 Z2680 52),Z7346,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z336 7),Z3967,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5128 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5730 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2872 u127 127),(R Z7742 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z538,Z4322,Z538,Z538⟩,⟨(R u62 Z1520 62),Z5235,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2319 u61 61),Z5824,(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z723 7),Z4627,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1759 u102 102),Z5446,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2482,Z6858,Z2482,Z2482⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u12 12),(R (R Z4904 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1813,Z5482,Z1813,Z1813⟩,⟨(R u121 Z2542 121),Z6985,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3799,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,Z5033,Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z5663,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2761,Z7469,Z2761,Z2761⟩⟩,⟨⟨Z387,(R (R Z4131 u20 20) u84 84),Z387,Z387⟩,⟨Z1232,(R (R Z5150 u20 20) u84 84),Z1232,Z1232⟩,⟨Z2171,Z5758,Z2171,Z2171⟩,⟨(R Z2926 u116 116),Z7798,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z621,(R Z4470 u102 102),Z621,Z621⟩,⟨(R Z1630 u64 64),(R Z5261 u102 102),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u62 Z2362 62),Z5863,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z802 76),(R Z4926 u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1829,Z5589,Z1829,Z1829⟩,⟨(R Z2611 u122 122),(R Z7192 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R Z297 u102 102),Z3833,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1108,(R (R Z5066 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5683,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2790 62),(R Z7594 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4166 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1366 u28 28),(R (R Z5168 u20 20) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2226,Z5780,Z2226,Z2226⟩,(R u121 Z2961 121)⟩,⟨⟨Z660,(R Z4527 u102 102),Z660,Z660⟩,⟨(R u1 Z1666 1),Z5280,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2409 63),Z6740,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),Z4984,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1867 u116 116),Z5614,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2662 u116 116),Z7266,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3878,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R (R Z5100 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2073,(R Z5711 u102 102),Z2073,Z2073⟩,⟨(R u63 Z2839 63),(R Z7714 u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z493,(R Z4212 u102 102),Z493,Z493⟩,⟨(R u76 Z1430 76),(R (R Z5188 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2248,Z5803,Z2248,Z2248⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z701 u94 94),Z4581,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1729,Z5300,Z1729,Z1729⟩,⟨(R Z2452 u127 127),Z6811,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3753,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R Z5009 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,Z5636,Z1925,Z1925⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z7359 u28 28),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4063,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,(R (R Z5132 u20 20) u84 84),Z1191,Z1191⟩,⟨(R u121 Z2115 121),(R Z5735 u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2877 u127 127),(R Z7747 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4338,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 Z1562 63),Z5240,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2325,Z5830,Z2325,Z2325⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z739 71),Z4639,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1763 u102 102),Z5451,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2490,(R Z6865 u108 108),Z2490,Z2490⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,(R (R (R Z4910 u20 20) u84 84) u102 102),Z787,Z787⟩,⟨Z1817,Z5486,Z1817,Z1817⟩,⟨(R u121 Z2550 121),Z7021,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z258,Z3805,Z258,Z258⟩,⟨Z1079,Z5040,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z5667,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2769 u125 125),Z7547,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4145 u20 20) u84 84) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 Z1328 90),(R (R Z5154 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5764,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z2930 u116 116),Z7818,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u93 Z631 93),Z4485,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1639,(R Z5266 u102 102),Z1639,Z1639⟩,⟨(R u62 Z2368 62),Z6057,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,Z4931,Z811,Z811⟩,⟨Z1833,Z5596,Z1833,Z1833⟩,⟨(R u52 Z2620 52),Z7241,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3859,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1115,(R (R Z5070 u20 20) u84 84),Z1115,Z1115⟩,⟨Z2041,Z5689,Z2041,Z2041⟩,⟨(R u126 Z2807 126),(R Z7614 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z473,(R (R Z4171 u20 20) u84 84),Z473,Z473⟩,⟨Z1385,(R (R Z5173 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2233,Z5786,Z2233,Z2233⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z675,(R Z4539 u102 102),Z675,Z675⟩,⟨(R u65 Z1694 65),Z5286,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2417 63),Z6745,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z907 90),(R Z4991 u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1871,Z5619,Z1871,Z1871⟩,⟨(R u52 Z2667 52),Z7273,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z328 71),Z3882,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5118 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u102 102),(R Z5715 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2848,(R Z7729 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z520 76),Z4227,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1439 76),Z5212,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2256,Z5812,Z2256,Z2256⟩,Z3071⟩,⟨⟨(R u7 Z707 7),Z4595,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1738,Z5308,Z1738,Z1738⟩,⟨Z2459,(R Z6835 u108 108),Z2459,Z2459⟩,Z3446⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3758,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1044 u29 29),Z5014,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1937,Z5647,Z1937,Z1937⟩,⟨Z2735,Z7437,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z4083,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R (R Z5136 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),(R Z5740 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u52 Z2885 52),(R Z7753 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4427 u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u93 Z1582 93),Z5245,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2339,Z5838,Z2339,Z2339⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4651,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z5461 u102 102),Z1788,Z1788⟩,⟨(R Z2502 u108 108),(R Z6878 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,Z4666,Z758,Z758⟩,⟨Z1794,Z5468,Z1794,Z1794⟩,⟨Z2507,Z6911,Z2507,Z2507⟩⟩,⟨⟨(R Z190 u84 84),Z3775,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1053,Z5021,Z1053,Z1053⟩,⟨Z1948,(R Z5655 u102 102),Z1948,Z1948⟩,⟨(R Z2745 u61 61),(R Z7448 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4099,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1222,Z1222⟩,⟨Z2136,(R Z5747 u102 102),Z2136,Z2136⟩,⟨Z2907,Z7777,Z2907,Z2907⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4443,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R Z1604 u127 127),Z5251,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2347 u125 125),Z5845,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),(R (R Z4915 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨Z2585,(R Z7097 u28 28),Z2585,Z2585⟩⟩,⟨⟨Z271,Z3821,Z271,Z271⟩,⟨Z1092,(R (R Z5058 u20 20) u84 84),Z1092,Z1092⟩,⟨(R u71 Z2012 71),Z5673,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2777 62),Z7587,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4155 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5160 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2194,Z5770,Z2194,Z2194⟩,⟨(R u57 Z2940 57),Z7826,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4514 u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1653 u94 94),Z5272,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2390 126),Z6513,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z843 65),Z4960,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1838 52),(R Z5605 u102 102),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2655,(R Z7249 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1127 u94 94),(R (R Z5093 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,Z5700,Z2052,Z2052⟩,⟨Z2825,(R Z7627 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4179 u20 20) u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1390 u89 89),(R (R Z5179 u20 20) u84 84),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R Z2238 u108 108),Z5794,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u57 Z3022 57)⟩,⟨⟨Z680,Z4558,Z680,Z680⟩,⟨(R u65 Z1703 65),Z5292,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,(R Z6783 u28 28),Z2432,Z2432⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z4999,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1908,Z5628,Z1908,Z1908⟩,⟨(R u52 Z2674 52),(R Z7283 u108 108),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3939,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z5124 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u102 102),(R Z5727 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2858,(R Z7738 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z529 76),Z4243,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5217,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2310,Z5820,Z2310,Z2310⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u7 Z719 7),Z4622,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1753,(R Z5443 u102 102),Z1753,Z1753⟩,⟨(R Z2477 u64 64),Z6849,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z773,Z4714,Z773,Z773⟩,⟨Z1802,Z5475,Z1802,Z1802⟩,⟨(R u121 Z2535 121),(R Z6936 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3782,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1060 93),Z5029,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1981 7),(R Z5659 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2755,Z7455,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4123 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5146 u20 20) u84 84) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2159,Z5755,Z2159,Z2159⟩,⟨Z2920,Z7784,Z2920,Z2920⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4458,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1620,Z5256,Z1620,Z1620⟩,⟨(R u62 Z2356 62),Z5857,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z799,(R (R Z4919 u20 20) u84 84),Z799,Z799⟩,⟨(R u52 Z1826 52),Z5506,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7154 u108 108),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z294,Z3827,Z294,Z294⟩,⟨Z1102,(R (R Z5063 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u71 Z2019 71),Z5678,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2786 62),(R Z7591 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4162 u20 20) u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1362 u28 28),(R (R Z5165 u20 20) u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2207,Z5776,Z2207,Z2207⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7843 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z653,(R Z4523 u102 102),Z653,Z653⟩,⟨(R Z1658 u94 94),Z5277,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2402,Z6731,Z2402,Z2402⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z4981,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,Z5610,Z1857,Z1857⟩,⟨Z2659,(R Z7254 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,(R Z5708 u102 102),Z2061,Z2061⟩,⟨Z2832,Z7702,Z2832,Z2832⟩⟩,⟨⟨Z484,(R (R Z4184 u20 20) u84 84),Z484,Z484⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5184 u20 20) u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2244,Z5799,Z2244,Z2244⟩,(R u121 Z3046 121)⟩,⟨⟨Z689,Z4574,Z689,Z689⟩,⟨Z1723,Z5296,Z1723,Z1723⟩,⟨(R Z2448 u127 127),Z6799,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R Z5005 u102 102),Z961,Z961⟩,⟨(R Z1920 u102 102),Z5633,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u52 Z2683 52),(R Z7353 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4050 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5129 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z5732 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2873 u127 127),(R Z7743 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z545,(R Z4327 u102 102),Z545,Z545⟩,⟨Z1553,(R Z5236 u102 102),Z1553,Z1553⟩,⟨(R Z2320 u61 61),Z5825,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z725 7),Z4634,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1760 u102 102),Z5447,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2484,(R Z6859 u108 108),Z2484,Z2484⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z782,(R (R Z4906 u20 20) u84 84),Z782,Z782⟩,⟨Z1814,Z5483,Z1814,Z1814⟩,⟨(R u121 Z2544 121),(R (R Z6997 u28 28) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3800,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5664,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2764,(R Z7470 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4138 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u84 84),(R (R Z5151 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2180,Z5759,Z2180,Z2180⟩,⟨(R Z2927 u116 116),(R Z7799 u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z625 u29 29),Z4474,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5262 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 Z2364 62),Z5864,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z803 76),Z4927,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u52 Z1830 52),Z5590,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7195,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R Z298 u102 102),Z3837,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1109,(R (R Z5067 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2030,Z5684,Z2030,Z2030⟩,⟨(R u62 Z2792 62),(R Z7596 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4167 u20 20) u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1372,(R (R Z5169 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2228,Z5781,Z2228,Z2228⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z663,(R Z4528 u102 102),Z663,Z663⟩,⟨(R u1 Z1672 1),Z5282,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2411 63),Z6741,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z895 90),Z4985,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5615,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2663 u116 116),Z7267,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3879,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5115 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R Z5712 u102 102),Z2074,Z2074⟩,⟨(R u63 Z2840 63),Z7717,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z514 u12 12),Z4215,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5190 u20 20) u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2250,Z5804,Z2250,Z2250⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z702 u94 94),Z4582,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1734,Z5301,Z1734,Z1734⟩,⟨(R Z2453 u127 127),(R Z6814 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3441⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,⟨(R Z968 u84 84),(R Z5010 u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,Z5639,Z1928,Z1928⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z7413 u28 28),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4071,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,(R (R Z5133 u20 20) u84 84),Z1196,Z1196⟩,⟨(R u121 Z2117 121),(R Z5736 u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2878,(R Z7749 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z577 76),Z4339,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 Z1571 63),Z5241,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2330,Z5832,Z2330,Z2330⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z740 71),Z4641,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1764 u102 102),Z5452,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2495,Z6866,Z2495,Z2495⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,(R (R Z4911 u20 20) u84 84),Z788,Z788⟩,⟨Z1818,Z5488,Z1818,Z1818⟩,⟨(R u121 Z2551 121),Z7024,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z267,Z3806,Z267,Z267⟩,⟨Z1082,Z5043,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z5668,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2770 u125 125),(R Z7548 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4147 u20 20) u84 84) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5155 u20 20) u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z5765,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2933 57),(R Z7819 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z632,Z4486,Z632,Z632⟩,⟨Z1640,Z5268,Z1640,Z1640⟩,⟨(R u126 Z2377 126),(R Z6309 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),Z4933,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1834 52),(R Z5598 u102 102),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2623 52),Z7242,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3860,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,(R (R Z5071 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2042,Z5690,Z2042,Z2042⟩,⟨(R u126 Z2809 126),Z7615,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4175 u20 20) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1386,(R (R Z5174 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2234,Z5790,Z2234,Z2234⟩,Z3018⟩,⟨⟨Z676,(R Z4540 u102 102),Z676,Z676⟩,⟨(R u65 Z1695 65),Z5287,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2423,Z6757,Z2423,Z2423⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z908 90),Z4992,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1879,Z5623,Z1879,Z1879⟩,⟨(R u52 Z2668 52),(R Z7274 u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3883,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R (R Z5119 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u102 102),(R Z5718 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2852,(R Z7734 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z522 76),Z4231,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u93 Z1487 93),Z5213,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2259,Z5814,Z2259,Z2259⟩,(R u52 Z3079 52)⟩,⟨⟨(R u7 Z710 7),Z4598,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,Z5310,Z1740,Z1740⟩,⟨Z2461,(R Z6840 u28 28),Z2461,Z2461⟩,Z3449⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3759,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1046,Z5015,Z1046,Z1046⟩,⟨Z1939,Z5648,Z1939,Z1939⟩,⟨(R Z2740 u61 61),(R Z7444 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4086,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5138 u20 20) u84 84) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2125 121),(R Z5741 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2888,(R (R Z7759 u28 28) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z584 76),Z4431,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1584,(R Z5247 u102 102),Z1584,Z1584⟩,⟨(R Z2342 u125 125),Z5840,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1789,(R Z5462 u102 102),Z1789,Z1789⟩,⟨(R Z2503 u108 108),Z6902,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z761,Z4679,Z761,Z761⟩,⟨Z1796,Z5469,Z1796,Z1796⟩,⟨(R u57 Z2509 57),Z6912,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z194,Z3776,Z194,Z194⟩,⟨(R u93 Z1054 93),Z5022,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1949,(R Z5656 u102 102),Z1949,Z1949⟩,⟨Z2746,(R (R Z7449 u28 28) u108 108),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z366 71),Z4107,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1223,Z1223⟩,⟨Z2145,(R Z5748 u102 102),Z2145,Z2145⟩,⟨Z2912,(R Z7778 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4444,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1606,Z5252,Z1606,Z1606⟩,⟨Z2348,Z5848,Z2348,Z2348⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z796 76),(R (R Z4916 u20 20) u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1823,Z5497,Z1823,Z1823⟩,⟨Z2593,Z7127,Z2593,Z2593⟩⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,⟨Z1098,(R (R Z5060 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u71 Z2013 71),Z5674,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2780 62),(R Z7588 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4158 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R (R Z5161 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2196,Z5771,Z2196,Z2196⟩,⟨(R u57 Z2941 57),(R Z7827 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4515 u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1654 u94 94),Z5273,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2393 126),Z6529,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),Z4963,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1845,(R Z5606 u102 102),Z1845,Z1845⟩,⟨Z2656,(R Z7250 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z3868,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1128 u94 94),(R (R Z5094 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2053,Z5702,Z2053,Z2053⟩,⟨Z2826,Z7677,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4180 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1391 u89 89),(R (R Z5180 u20 20) u84 84),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R Z2239 u108 108),Z5796,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z682,Z4559,Z682,Z682⟩,⟨(R u65 Z1704 65),Z5293,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,Z6786,Z2434,Z2434⟩,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z5000,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,Z5629,Z1911,Z1911⟩,⟨(R u52 Z2677 52),(R Z7322 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z334,Z3947,Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5125 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5728 u102 102),Z2083,Z2083⟩,⟨Z2863,(R Z7740 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z532,Z4246,Z532,Z532⟩,⟨(R u62 Z1515 62),Z5219,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2316 u61 61),Z5821,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨(R u7 Z720 7),Z4623,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1754,Z5444,Z1754,Z1754⟩,⟨(R Z2478 u64 64),(R Z6852 u108 108),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,Z4716,Z774,Z774⟩,⟨Z1805,Z5478,Z1805,Z1805⟩,⟨(R u121 Z2538 121),(R Z6961 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3793,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1064 93),Z5030,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1984 7),(R Z5660 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2757,Z7456,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4124 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1230 u84 84),(R (R Z5148 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2161,Z5756,Z2161,Z2161⟩,⟨Z2924,(R Z7787 u108 108),Z2924,Z2924⟩⟩,⟨⟨Z599,Z4459,Z599,Z599⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5258 u102 102),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2358 62),Z5858,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z800,Z4922,Z800,Z800⟩,⟨Z1827,(R Z5587 u102 102),Z1827,Z1827⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7163 u108 108),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R Z295 u102 102),Z3829,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1103,(R (R Z5064 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z5680,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2787 62),(R Z7592 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4163 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),(R (R Z5166 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2210,Z5777,Z2210,Z2210⟩,⟨(R u121 Z2955 121),(R Z7845 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,(R Z4524 u102 102),Z654,Z654⟩,⟨Z1659,Z5278,Z1659,Z1659⟩,⟨(R u63 Z2404 63),Z6733,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z859 u89 89),Z4982,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5611,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2660 u116 116),(R Z7256 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3876,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R (R Z5098 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2062,(R Z5709 u102 102),Z2062,Z2062⟩,⟨(R u63 Z2834 63),Z7711,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u90 Z485 90),Z4206,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u90 Z1424 90),(R (R Z5185 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2245,Z5800,Z2245,Z2245⟩,(R u121 Z3047 121)⟩,⟨⟨Z693,Z4575,Z693,Z693⟩,⟨Z1724,Z5298,Z1724,Z1724⟩,⟨(R Z2450 u127 127),(R Z6802 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3741,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),(R Z5006 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1921 u102 102),Z5634,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u52 Z2687 52),(R Z7354 u28 28),(R u52 Z2687 52),(R u52 Z2687 52)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4051 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R (R Z5130 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u57 Z2099 57),(R Z5733 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2875 u127 127),(R (R Z7744 u28 28) u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z573 76),Z4334,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1558,Z5237,Z1558,Z1558⟩,⟨(R Z2321 u61 61),Z5826,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4635,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1761 u102 102),Z5448,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2488,Z6863,Z2488,Z2488⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u12 12),(R (R Z4908 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1815,Z5484,Z1815,Z1815⟩,⟨(R u121 Z2547 121),(R Z7000 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5036,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5665,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2766 u125 125),(R Z7479 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4139 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u84 84),(R (R Z5152 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5761,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z2928,(R Z7808 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z626,Z4478,Z626,Z626⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5264 u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),Z5866,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z804,Z4928,Z804,Z804⟩,⟨Z1831,Z5591,Z1831,Z1831⟩,⟨Z2613,(R Z7217 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1112,(R (R Z5068 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2032,Z5685,Z2032,Z2032⟩,⟨(R u126 Z2800 126),Z7612,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4168 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1374,(R (R Z5170 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2230,Z5783,Z2230,Z2230⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z666,(R Z4531 u102 102),Z666,Z666⟩,⟨(R u65 Z1689 65),Z5283,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2413 63),Z6743,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z4988,Z897,Z897⟩,⟨(R (R Z1869 u108 108) u116 116),Z5617,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2664 u116 116),(R Z7268 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3880,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2075,(R Z5713 u102 102),Z2075,Z2075⟩,⟨(R u63 Z2842 63),Z7722,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z515 u12 12),Z4222,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u90 Z1433 90),Z5210,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2253,Z5805,Z2253,Z2253⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z703 u94 94),Z4590,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1735,Z5304,Z1735,Z1735⟩,⟨Z2454,Z6822,Z2454,Z2454⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3756,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z969,Z5012,Z969,Z969⟩,⟨Z1931,Z5640,Z1931,Z1931⟩,⟨(R u52 (R Z2692 u20 20) 52),Z7418,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4079 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,(R (R Z5134 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R Z5738 u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u52 Z2879 52),(R (R Z7750 u28 28) u108 108),(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u76 Z578 76),Z4343,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1580 93),Z5243,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2334,Z5833,Z2334,Z2334⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z742 71),Z4642,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,(R Z5456 u102 102),Z1765,Z1765⟩,⟨Z2500,(R Z6874 u108 108),Z2500,Z2500⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),(R (R Z4912 u20 20) u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1819,Z5489,Z1819,Z1819⟩,⟨Z2556,(R Z7027 u108 108),Z2556,Z2556⟩⟩,⟨⟨Z268,Z3808,Z268,Z268⟩,⟨Z1084,Z5044,Z1084,Z1084⟩,⟨(R u7 Z1997 7),Z5669,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2771 u125 125),(R Z7568 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4150 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5157 u20 20) u84 84),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5766,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u57 Z2935 57),Z7820,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4487,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1642,Z5269,Z1642,Z1642⟩,⟨(R u126 Z2380 126),(R Z6409 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),Z4934,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1835 52),(R Z5600 u102 102),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2632,(R Z7244 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),Z3861,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1121,(R (R Z5090 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2044,Z5691,Z2044,Z2044⟩,⟨(R u126 Z2813 126),Z7622,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4176 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1387,(R (R Z5175 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2235,Z5791,Z2235,Z2235⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z677,(R Z4543 u102 102),Z677,Z677⟩,⟨(R u65 Z1698 65),Z5288,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2428,(R Z6760 u108 108),Z2428,Z2428⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3727,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z4994,Z909,Z909⟩,⟨Z1893,Z5625,Z1893,Z1893⟩,⟨(R u52 Z2669 52),Z7275,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3884,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2079 u102 102),(R Z5723 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2854,(R Z7735 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z523 76),Z4232,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5214,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2264 u12 12),Z5817,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4607,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1741,Z5437,Z1741,Z1741⟩,⟨Z2463,(R Z6841 u28 28),Z2463,Z2463⟩,Z3451⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3760,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1047 u29 29),Z5016,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1940,Z5650,Z1940,Z1940⟩,⟨(R Z2741 u61 61),(R Z7445 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4087,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5139 u20 20) u84 84) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),(R Z5743 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u52 Z2891 52),(R (R Z7763 u28 28) u108 108),(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R u76 Z586 76),Z4435,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1585,Z5248,Z1585,Z1585⟩,⟨(R Z2344 u125 125),Z5841,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4658,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1790,Z5465,Z1790,Z1790⟩,⟨Z2504,Z6906,Z2504,Z2504⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z762,Z4683,Z762,Z762⟩,⟨Z1797,Z5471,Z1797,Z1797⟩,⟨(R u57 Z2512 57),Z6914,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3778,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z5023,Z1056,Z1056⟩,⟨Z1950,(R Z5657 u102 102),Z1950,Z1950⟩,⟨Z2748,(R Z7450 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z367 71),Z4111,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R (R (R Z5144 u20 20) u84 84) u102 102),Z1224,Z1224⟩,⟨Z2151,(R Z5750 u102 102),Z2151,Z2151⟩,⟨Z2913,Z7779,Z2913,Z2913⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4447,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1609,Z5254,Z1609,Z1609⟩,⟨(R u62 Z2351 62),Z5850,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z797 76),(R (R Z4917 u20 20) u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u52 Z1824 52),Z5501,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2596,(R (R Z7133 u28 28) u108 108),Z2596,Z2596⟩⟩,⟨⟨Z287,Z3824,Z287,Z287⟩,⟨Z1100,(R (R Z5061 u20 20) u84 84),Z1100,Z1100⟩,⟨(R u71 Z2016 71),Z5676,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2781 62),(R Z7589 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4159 u20 20) u84 84),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1353,(R (R Z5162 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2197,Z5772,Z2197,Z2197⟩,⟨(R u57 Z2945 57),Z7834,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z647,(R Z4518 u102 102),Z647,Z647⟩,⟨(R Z1655 u94 94),Z5274,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2396 u102 102),Z6724,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,Z5608,Z1848,Z1848⟩,⟨Z2657,(R Z7251 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),Z3873,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5095 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2055,Z5703,Z2055,Z2055⟩,⟨(R u63 Z2827 63),(R (R Z7693 u28 28) u108 108),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4182 u20 20) u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1393 u89 89),(R (R Z5181 u20 20) u84 84),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2240 u108 108),Z5797,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z683,Z4562,Z683,Z683⟩,⟨Z1706,Z5294,Z1706,Z1706⟩,⟨Z2438,Z6788,Z2438,Z2438⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R Z5002 u102 102),Z943,Z943⟩,⟨Z1914,Z5630,Z1914,Z1914⟩,⟨(R u52 Z2678 52),(R Z7343 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3963,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5729 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2864,(R Z7741 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z535,Z4319,Z535,Z535⟩,⟨(R u62 Z1516 62),Z5220,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2318 u61 61),Z5823,(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,⟨⟨(R u7 Z722 7),Z4624,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1758,Z5445,Z1758,Z1758⟩,⟨(R Z2480 u64 64),Z6856,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),Z4724,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1808,Z5479,Z1808,Z1808⟩,⟨(R u121 Z2541 121),Z6970,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3795,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1067 93),Z5032,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1986 7),(R Z5661 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2758,Z7458,Z2758,Z2758⟩⟩,⟨⟨Z386,(R (R Z4130 u20 20) u84 84),Z386,Z386⟩,⟨(R Z1231 u84 84),(R (R Z5149 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2162,Z5757,Z2162,Z2162⟩,⟨(R Z2925 u116 116),Z7788,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R Z620 u29 29),Z4462,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5260 u102 102),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2360 62),Z5860,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z801 76),Z4925,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u52 Z1828 52),Z5588,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7178 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R Z296 u102 102),Z3830,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1105,(R (R Z5065 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z5681,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2789 62),(R (R Z7593 u28 28) u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4165 u20 20) u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1364 u28 28),(R (R Z5167 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2212,Z5779,Z2212,Z2212⟩,(R u121 Z2956 121)⟩,⟨⟨Z657,(R Z4526 u102 102),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5279,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2407 63),Z6735,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,Z4983,Z864,Z864⟩,⟨(R Z1866 u108 108),Z5613,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2661 u116 116),Z7265,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3877,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R Z5099 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2064,(R Z5710 u102 102),Z2064,Z2064⟩,⟨(R u63 Z2836 63),Z7713,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4211 u102 102),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u76 Z1426 76),(R (R Z5187 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2247,Z5802,Z2247,Z2247⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z699 u94 94),Z4579,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1726,Z5299,Z1726,Z1726⟩,⟨(R Z2451 u127 127),(R Z6808 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z5007 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1922 u102 102),Z5635,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R (R Z7358 u28 28) u108 108),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4052 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,(R (R Z5131 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u121 Z2112 121),(R Z5734 u102 102),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2876 u127 127),(R Z7745 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z574 76),Z4337,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1560 63),Z5239,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2323,Z5829,Z2323,Z2323⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z736 71),Z4638,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1762,Z5450,Z1762,Z1762⟩,⟨Z2489,Z6864,Z2489,Z2489⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z785 76),(R (R Z4909 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1816,Z5485,Z1816,Z1816⟩,⟨(R u121 Z2548 121),Z7006,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z247,Z3803,Z247,Z247⟩,⟨Z1078,Z5039,Z1078,Z1078⟩,⟨(R u7 Z1993 7),Z5666,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2767 u125 125),(R Z7491 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4142 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),(R (R Z5153 u20 20) u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5762,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z2929 u116 116),(R Z7812 u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u93 Z628 93),Z4482,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1637,(R Z5265 u102 102),Z1637,Z1637⟩,⟨(R u62 Z2367 62),Z5869,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z808,Z4930,Z808,Z808⟩,⟨(R u52 Z1832 52),Z5592,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2619 52),Z7240,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3858,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1114,(R (R Z5069 u20 20) u84 84),Z1114,Z1114⟩,⟨Z2038,Z5687,Z2038,Z2038⟩,⟨(R u126 Z2803 126),Z7613,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4170 u20 20) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1384,(R (R Z5172 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2232,Z5784,Z2232,Z2232⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z673,(R Z4532 u102 102),Z673,Z673⟩,⟨(R u65 Z1692 65),Z5285,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2415 63),(R Z6744 u108 108),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z899 90),Z4989,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5618,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2665,Z7272,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z3881,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5117 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,(R Z5714 u102 102),Z2076,Z2076⟩,⟨(R u63 Z2843 63),(R Z7723 u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z518 u12 12),Z4223,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5211 u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2254,Z5809,Z2254,Z2254⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z704 u94 94),Z4594,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1736,Z5307,Z1736,Z1736⟩,⟨Z2458,Z6832,Z2458,Z2458⟩,Z3445⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3757,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1023,Z5013,Z1023,Z1023⟩,⟨Z1936,Z5641,Z1936,Z1936⟩,⟨Z2719,(R Z7434 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z343 7),Z4082,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,(R (R Z5135 u20 20) u84 84),Z1202,Z1202⟩,⟨(R u121 Z2121 121),(R Z5739 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u52 Z2884 52),(R Z7751 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z580 76),Z4422,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1581 93),Z5244,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2336,Z5835,Z2336,Z2336⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z745 71),Z4650,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1787,(R Z5458 u102 102),Z1787,Z1787⟩,⟨(R Z2501 u108 108),Z6875,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z791 76),(R (R Z4913 u20 20) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1820,Z5491,Z1820,Z1820⟩,⟨Z2560,(R Z7031 u108 108),Z2560,Z2560⟩⟩,⟨⟨Z269,Z3809,Z269,Z269⟩,⟨Z1088,Z5045,Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5670,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2772,(R Z7578 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4151 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5158 u20 20) u84 84),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2189,Z5768,Z2189,Z2189⟩,⟨(R u57 Z2936 57),Z7822,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4498,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1649,Z5270,Z1649,Z1649⟩,⟨(R u126 Z2384 126),(R Z6493 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z4935,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,(R Z5601 u102 102),Z1836,Z1836⟩,⟨Z2651,Z7245,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5091 u20 20) u84 84) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2045,Z5694,Z2045,Z2045⟩,⟨(R u126 Z2816 126),(R Z7623 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4177 u20 20) u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1388 u89 89),(R (R Z5176 u20 20) u84 84),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2236 u108 108),Z5792,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u57 Z3020 57)⟩,⟨⟨Z678,(R Z4546 u102 102),Z678,Z678⟩,⟨(R u65 Z1700 65),Z5289,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,Z6772,Z2429,Z2429⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z910 90),Z4995,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1894,Z5626,Z1894,Z1894⟩,⟨(R u52 Z2671 52),Z7278,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3885,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R (R Z5121 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u102 102),(R Z5725 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2855,(R Z7736 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z525 76),Z4239,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5215,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2267 u12 12),Z5818,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,⟨⟨(R u7 Z714 7),Z4610,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1746,Z5440,Z1746,Z1746⟩,⟨Z2472,(R Z6843 u28 28),Z2472,Z2472⟩,Z3452⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3762,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1049 u29 29),Z5018,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1943,(R Z5653 u102 102),Z1943,Z1943⟩,⟨(R Z2743 u61 61),(R Z7446 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z4091,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1212,(R (R (R Z5140 u20 20) u84 84) u102 102),Z1212,Z1212⟩,⟨(R u121 Z2128 121),(R Z5744 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u52 Z2897 52),(R (R Z7765 u28 28) u108 108),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z589 76),Z4438,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u93 Z1590 93),Z5249,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2345 u125 125),Z5843,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4659,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1792,Z5466,Z1792,Z1792⟩,⟨(R Z2505 u108 108),Z6909,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36120 ok36120)
