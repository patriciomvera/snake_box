import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s23764 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 83566776352792) (lf 155653) (lf 155653)) (node (lf 128654404575370) (lf 94564711350316) (lf 128654404575370) (lf 128654404575370)) (node (lf 14430027926) (lf 8855473095452583051340) (lf 14430027926) (lf 14430027926)) (node (lf 3375457) (lf 114359276273686) (lf 3375457) (lf 3375457))) (node (node (lf 112711552966797) (lf 1080947480969642008) (lf 112711552966797) (lf 112711552966797)) (node (lf 1396180759832092694) (lf 1116998268757737526) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 13208400242012121219110) (lf 9150639026026098540640) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 85771235541020) (lf 107762877497376) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 1237015) (lf 8486403079600620503068) (lf 1237015) (lf 1237015)) (node (lf 56630687899719) (lf 1053954470104891450) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507191877809) (lf 6272559594774731063308) (lf 132507191877809) (lf 132507191877809)) (node (lf 6711328775) (lf 936859785516154954) (lf 6711328775) (lf 6711328775))) (node (node (lf 12819112095) (lf 136347495383080) (lf 12819112095) (lf 12819112095)) (node (lf 13758931085) (lf 1053947873035321408) (lf 13758931085) (lf 13758931085)) (node (lf 3244315) (lf 6125039689778361270292) (lf 3244315) (lf 3244315)) (lf 116557293060180))) (node (node (node (lf 4630618117) (lf 8633850929201975492632) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 9150485875051465343020) (lf 3288719403) (lf 3288719403)) (node (lf 1843405) (lf 8855446078252865290324) (lf 1843405) (lf 1843405)) (node (lf 3391859) (lf 7010501423015074758682) (lf 3391859) (lf 3391859))) (node (node (lf 1433735) (lf 1053928081825529884) (lf 1433735) (lf 1433735)) (node (lf 34638576148527) (lf 1117004865827602486) (lf 34638576148527) (lf 34638576148527)) (node (lf 131957033582792) (lf 5903624711100845686792) (lf 131957033582792) (lf 131957033582792)) (node (lf 1080949681804935196) (lf 1044931881579446308) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 1261025489527685140) (lf 8855401011470265925660) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8486466157489704943750) (lf 1053962166686400570) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2039929) (lf 7674539165976971395084) (lf 2039929) (lf 2039929)) (node (lf 116557292929082) (lf 114362363281476) (lf 116557292929082) (lf 116557292929082))) (node (node (lf 106113677910169) (lf 963882476215304232) (lf 106113677910169) (lf 106113677910169)) (node (lf 14966972619) (lf 8486457146985404858440) (lf 14966972619) (lf 14966972619)) (node (lf 3260715) (lf 7231916391796985692180) (lf 3260715) (lf 3260715)) (lf 1035947770391609434))) (node (node (node (lf 319495) (lf 1035911484024504344) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 8634058105779951190060) (lf 16040452263) (lf 16040452263)) (node (lf 15101321423) (lf 8486511197877514797142) (lf 15101321423) (lf 15101321423)) (node (lf 3383707) (lf 127555698114586) (lf 3383707) (lf 3383707))) (node (node (lf 5436219409) (lf 864776894657511452) (lf 5436219409) (lf 5436219409)) (node (lf 106115624272032) (lf 123152013983798) (lf 106115624272032) (lf 106115624272032)) (node (lf 876621) (lf 6051252706886319079432) (lf 876621) (lf 876621)) (node (lf 9060515880) (lf 107763280150566) (lf 9060515880) (lf 9060515880))) (node (node (lf 85232590831888008332066826) (lf 9150620974244193681436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1044945627757707400) (lf 1117024657037197370) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 3293443) (lf 93467883945996) (lf 3293443) (lf 3293443)) (lf 1008911878976176192)) (node (node (lf 2885984291) (lf 1053959967663112232) (lf 2885984291) (lf 2885984291)) (node (lf 132506252353743) (lf 1080973869248708680) (lf 132506252353743) (lf 132506252353743)) (node (lf 3408193) (lf 15570468884) (lf 3408193) (lf 3408193)) (lf 131950724382820))) (node (node (node (lf 900803498022609030) (lf 8633995044390051610648) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 132503030833297) (lf 116553870164022) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206689) (lf 9150593986731289870426) (lf 15101206689) (lf 15101206689)) (node (lf 918817895927611416) (lf 828753601639006240) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 1220629) (lf 85768618328092) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 105559827677242) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175194343) (lf 127555697967112) (lf 16175194343) (lf 16175194343)) (node (lf 1008900883859898412) (lf 108863462883376) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 10805813397) (lf 116553870131240) (lf 10805813397) (lf 10805813397)) (node (lf 44535388921925) (lf 9150539929242110165056) (lf 44535388921925) (lf 44535388921925)) (node (lf 3211535) (lf 15570403340) (lf 3211535) (lf 3211535)) (lf 1008916276754251848)) (node (node (lf 11678310534) (lf 136347495727144) (lf 11678310534) (lf 11678310534)) (node (lf 6107603027) (lf 8855401037858544992332) (lf 6107603027) (lf 6107603027)) (node (lf 3375445) (lf 6494001593950499291158) (lf 3375445) (lf 3375445)) (lf 702645107438092312)))) (node (node (node (node (lf 1106053) (lf 954846689523728408) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 1116987273641410604) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 9150666036628746534988) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 6125039693076896153626) (lf 3514795) (lf 3514795))) (node (node (lf 7527046286980976582794) (lf 9150620972045170425880) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622809) (lf 1008916274136809526) (lf 16711622809) (lf 16711622809)) (node (lf 131407277777063) (lf 1117019159478976612) (lf 131407277777063) (lf 131407277777063)) (node (lf 900805696441352220) (lf 1044943975939096608) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 84022336846697872777953286) (lf 918820092602056732) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217785703672605851654) (lf 116554944118842) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507124760752) (lf 81373255860236) (lf 132507124760752) (lf 132507124760752)) (node (lf 128649974431751) (lf 14899675230) (lf 128649974431751) (lf 128649974431751))) (node (node (lf 12819095703) (lf 981890277923356712) (lf 12819095703) (lf 12819095703)) (node (lf 6376005711) (lf 9150620994035402981440) (lf 6376005711) (lf 6376005711)) (node (lf 3440925) (lf 7231844334202947633172) (lf 3440925) (lf 3440925)) (lf 1117009264881107028))) (node (node (node (lf 11074084997) (lf 900803493190090776) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 9150503889449974857772) (lf 3154468903) (lf 3154468903)) (node (lf 1679517) (lf 1080980466318475348) (lf 1679517) (lf 1679517)) (node (lf 3539315) (lf 828753601236353050) (lf 3539315) (lf 3539315))) (node (node (lf 1695919) (lf 7084324429206577840156) (lf 1695919) (lf 1695919)) (node (lf 1581121) (lf 1053958868151468086) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 5682272789415183171592) (lf 1925227) (lf 1925227)) (node (lf 9328574504) (lf 107763145932836) (lf 9328574504) (lf 9328574504))) (node (node (lf 101715094462613) (lf 8855419025868775440412) (lf 101715094462613) (lf 101715094462613)) (node (lf 44535120453641) (lf 1053965465221333050) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040040) (lf 6272613637970259607564) (lf 2040040) (lf 2040040)) (node (lf 9328951354) (lf 130855037943876) (lf 9328951354) (lf 9328951354))) (node (node (lf 106113677893777) (lf 1035940071326973992) (lf 106113677893777) (lf 106113677893777)) (node (lf 16040845519) (lf 8265123239698251857992) (lf 16040845519) (lf 16040845519)) (node (lf 3244337) (lf 12349243412) (lf 3244337) (lf 3244337)) (lf 123154362826848))) (node (node (node (lf 1368199) (lf 7822284261949826400280) (lf 1368199) (lf 1368199)) (node (lf 35737416605737) (lf 8855446056262632734764) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967070879) (lf 1053959967663226966) (lf 14967070879) (lf 14967070879)) (node (lf 9060139019) (lf 1044942876024799258) (lf 9060139019) (lf 9060139019))) (node (node (lf 14026940557) (lf 981870486713974812) (lf 14026940557) (lf 14026940557)) (node (lf 5033730115) (lf 126450683117622) (lf 5033730115) (lf 5033730115)) (node (lf 925741) (lf 87970057289736) (lf 925741) (lf 925741)) (node (lf 131950724382760) (lf 122056931524646) (lf 131950724382760) (lf 131950724382760))) (node (node (lf 119857371897994) (lf 94561624227880) (lf 119857371897994) (lf 119857371897994)) (node (lf 50033081294923) (lf 900825485301841984) (lf 50033081294923) (lf 50033081294923)) (node (lf 3547567) (lf 1044931879968833548) (lf 3547567) (lf 3547567)) (lf 1035933476472012864)) (node (node (lf 55528357437477) (lf 119853479051304) (lf 55528357437477) (lf 55528357437477)) (node (lf 132505178579089) (lf 9150666034429723279432) (lf 132505178579089) (lf 132505178579089)) (node (lf 3547567) (lf 6493947550754970746902) (lf 3547567) (lf 3547567)) (lf 1053968763756265483))) (node (node (node (lf 614411) (lf 8634031073187070640152) (lf 614411) (lf 614411)) (node (lf 1080961229026328720) (lf 6711361590) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6778806339) (lf 1117012562409193562) (lf 6778806339) (lf 6778806339)) (node (lf 1008889888475185176) (lf 1044926383752790048) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 46730922074117) (lf 1116978477548388380) (lf 46730922074117) (lf 46730922074117)) (node (lf 117111478853827) (lf 954873077803057210) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175194287) (lf 108860778528776) (lf 16175194287) (lf 16175194287)) (node (lf 9328607286) (lf 122057602613296) (lf 9328607286) (lf 9328607286))) (node (node (lf 1302559) (lf 128649974431784) (lf 1302559) (lf 1302559)) (node (lf 42336231399437) (lf 9150548936441364922432) (lf 42336231399437) (lf 42336231399437)) (node (lf 3326223) (lf 7231799298206673846292) (lf 3326223) (lf 3326223)) (lf 1080973870792310856)) (node (node (lf 22542605918217) (lf 1117021358502264872) (lf 22542605918217) (lf 22542605918217)) (node (lf 186922681647172) (lf 8634058123372137234508) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490133) (lf 93468555034646) (lf 3490133) (lf 3490133)) (lf 7084252369413516525592)))) (node (node (node (node (lf 1597579) (lf 83569594925080) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 8633941012189639344172) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967070923) (lf 8855401042256591503444) (lf 14967070923) (lf 14967070923)) (node (lf 3359079) (lf 7010483408616565243930) (lf 3359079) (lf 3359079))) (node (node (lf 1187975) (lf 774704900767809564) (lf 1187975) (lf 1187975)) (node (lf 172627486793770) (lf 1080973869248479286) (lf 172627486793770) (lf 172627486793770)) (node (lf 127558852591782) (lf 9150639029324633423974) (lf 127558852591782) (lf 127558852591782)) (node (lf 981870490002604060) (lf 130852622024736) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 963857191877664902) (lf 9150503880653881835548) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 127007486189767) (lf 1117009263874179130) (lf 127007486189767) (lf 127007486189767)) (node (lf 811091) (lf 6051225687487578062860) (lf 811091) (lf 811091)) (node (lf 131950455947318) (lf 107764890763326) (lf 131950455947318) (lf 131950455947318))) (node (node (lf 35736342732825) (lf 1116998268757737512) (lf 35736342732825) (lf 35736342732825)) (node (lf 7449731147) (lf 8043699260418551283784) (lf 7449731147) (lf 7449731147)) (node (lf 3195173) (lf 1044923084412551188) (lf 3195173) (lf 3195173)) (lf 117656804687958))) (node (node (node (lf 13221601413) (lf 1116976278525100056) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 954857685714108460) (lf 11879702699) (lf 11879702699)) (node (lf 53332690034767) (lf 9150621005030519259220) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424633) (lf 1044926383350136858) (lf 3424633) (lf 3424633))) (node (node (lf 2214731789) (lf 7895981168451274506268) (lf 2214731789) (lf 2214731789)) (node (lf 1441187619047604256) (lf 1035945568885194806) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61030076604459) (lf 1044917586049024008) (lf 61030076604459) (lf 61030076604459)) (node (lf 109960223064104) (lf 1044928583178731558) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 101715094446217) (lf 8634085118581622439964) (lf 101715094446217) (lf 101715094446217)) (node (lf 128106595147973) (lf 128649974808634) (lf 128106595147973) (lf 128106595147973)) (node (lf 1949918) (lf 7305631306099873546252) (lf 1949918) (lf 1949918)) (node (lf 131950724382778) (lf 122059079008326) (lf 131950724382778) (lf 131950724382778))) (node (node (lf 123708011454609) (lf 1008922871206674472) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388905489) (lf 8855419050058031251528) (lf 44535388905489) (lf 44535388905489)) (node (lf 3522871) (lf 1044942875622146068) (lf 3522871) (lf 3522871)) (lf 1080987063388209163))) (node (node (node (lf 79790579942186610048679940) (lf 9150449835259330035736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 62126769446953) (lf 1080958476085919788) (lf 62126769446953) (lf 62126769446953)) (node (lf 1843297) (lf 8855473100950141190230) (lf 1843297) (lf 1843297)) (node (lf 83571943735320) (lf 15570518042) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 11879587985) (lf 1080949679992520732) (lf 11879587985) (lf 11879587985)) (node (lf 13624713411) (lf 1080990361923141686) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 6494001586253917896712) (lf 1957999) (lf 1957999)) (node (lf 94567328596012) (lf 909828291207708714) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 15944730714125) (lf 981879282806915112) (lf 15944730714125) (lf 15944730714125)) (node (lf 129206375243971) (lf 8043699256020504772672) (lf 129206375243971) (lf 129206375243971)) (node (lf 3260681) (lf 936849886958714892) (lf 3260681) (lf 3260681)) (lf 1116998269764829248)) (node (node (lf 11544076420) (lf 123152013983784) (lf 11544076420) (lf 11544076420)) (node (lf 132506252353681) (lf 954875277900152908) (lf 132506252353681) (lf 132506252353681)) (node (lf 3162439) (lf 84672461881366) (lf 3162439) (lf 3162439)) (lf 1117019160485757030))) (node (node (node (lf 1663115) (lf 8634058094784834912280) (lf 1663115) (lf 1663115)) (node (lf 1515685) (lf 900825483422728246) (lf 1515685) (lf 1515685)) (node (lf 6913024035) (lf 9150639022727563657306) (lf 6913024035) (lf 6913024035)) (node (lf 1053925882802143239) (lf 1044931881311010848) (lf 1053925882802143239) (lf 1053925882802143239))) (node (node (lf 10182981044251920580612) (lf 8486367050803601473564) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 117111747289221) (lf 1053952271081603130) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911055) (lf 8191291192222633558024) (lf 16040911055) (lf 16040911055)) (node (lf 112159246352438) (lf 12752191550) (lf 112159246352438) (lf 112159246352438))) (node (node (lf 6375612447) (lf 112155286781992) (lf 6375612447) (lf 6375612447)) (node (lf 5436448781) (lf 8855419045659984740416) (lf 5436448781) (lf 5436448781)) (node (lf 3211543) (lf 6272586620770541846548) (lf 3211543) (lf 3211543)) (lf 112156897542155)) (node (node (lf 1333088032240467976) (lf 918828887084285996) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14295802005) (lf 8634085144969901506636) (lf 14295802005) (lf 14295802005)) (node (lf 3490135) (lf 855785094336987158) (lf 3490135) (lf 3490135)) (lf 8043483061248158040088)))) (node (node (node (node (lf 2483101701) (lf 1116976278524985368) (lf 2483101701) (lf 2483101701)) (node (lf 96768634470564) (lf 8043681230626878980140) (lf 96768634470564) (lf 96768634470564)) (node (lf 1794261) (lf 9150566961834990714964) (lf 1794261) (lf 1794261)) (node (lf 3285391) (lf 87971265249306) (lf 3285391) (lf 3285391))) (node (node (lf 1302667) (lf 900805692213231644) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 1008918473160097846) (lf 1564735) (lf 1564735)) (node (lf 132506789404873) (lf 5682227753418909384712) (lf 132506789404873) (lf 132506789404873)) (node (lf 1035913685262712860) (lf 7010528450110397169700) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 18143619768341) (lf 9150539909450900865052) (lf 18143619768341) (lf 18143619768341)) (node (lf 7896134315035445444742) (lf 1053959967663112250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121147447) (lf 828747003226963980) (lf 8121147447) (lf 8121147447)) (node (lf 136348770959414) (lf 15570812990) (lf 136348770959414) (lf 136348770959414))) (node (node (lf 53330676293649) (lf 981894675969933352) (lf 53330676293649) (lf 53330676293649)) (node (lf 14027448519) (lf 8855355999663247949896) (lf 14027448519) (lf 14027448519)) (node (lf 3408169) (lf 91269397528596) (lf 3408169) (lf 3408169)) (lf 1117010364661170262))) (node (node (node (lf 7231862348606289805445) (lf 954846689523875864) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452199) (lf 963864884968865836) (lf 11745452199) (lf 11745452199)) (node (lf 12913148743045081579550) (lf 981902373222563926) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3539321) (lf 1044931880908357658) (lf 3539321) (lf 3539321))) (node (node (lf 3288473609) (lf 8633850931400998748188) (lf 3288473609) (lf 3288473609)) (node (lf 106115691323553) (lf 119853479051318) (lf 106115691323553) (lf 106115691323553)) (node (lf 130857655943338) (lf 6272586614173472079880) (lf 130857655943338) (lf 130857655943338)) (node (lf 117656804573224) (lf 1044931881713664038) (lf 117656804573224) (lf 117656804573224))) (node (node (lf 828750302635278472) (lf 1053928081826021404) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 128106595131529) (lf 1080990361923141690) (lf 128106595131529) (lf 128106595131529)) (node (lf 3162371) (lf 90169349013516) (lf 3162371) (lf 3162371)) (node (lf 918839886428602432) (lf 122059750096976) (lf 918839886428602432) (lf 918839886428602432))) (node (node (lf 8265006124671624773776) (lf 1117009263874179112) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 101553901283135817486237712) (lf 8855446071655795523656) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3506491) (lf 1044943975133790228) (lf 3506491) (lf 3506491)) (lf 126453166162020))) (node (node (node (lf 684626317392527492) (lf 7822338305145354944536) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 132503030849709) (lf 9150666019036560490540) (lf 132503030849709) (lf 132503030849709)) (node (lf 193520556703776) (lf 9150666042126304673878) (lf 193520556703776) (lf 193520556703776)) (node (lf 83571943882776) (lf 7305649331493499338784) (lf 83571943882776) (lf 83571943882776))) (node (node (lf 1543675923) (lf 954848888547131420) (lf 1543675923) (lf 1543675923)) (node (lf 46734143692867) (lf 1117024657037197366) (lf 46734143692867) (lf 46734143692867)) (node (lf 132507192090855) (lf 96766150443016) (lf 132507192090855) (lf 132507192090855)) (node (lf 954857688062918700) (lf 12349472816) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 1279039888305586188) (lf 1116987273641295912) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8634004080183119200394) (lf 9150503900445091135552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3244301) (lf 107761535320076) (lf 3244301) (lf 3244301)) (lf 954873081225707592)) (node (node (lf 30239724199971) (lf 1117015860944044072) (lf 30239724199971) (lf 30239724199971)) (node (lf 8855446076609906966672) (lf 8043744298613848326220) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3424585) (lf 87970996813846) (lf 3424585) (lf 3424585)) (lf 1117021359509012586))) (node (node (node (lf 95117487743109) (lf 8634085116382599184408) (lf 95117487743109) (lf 95117487743109)) (node (lf 12349374612) (lf 1008911876090232886) (lf 12349374612) (lf 12349374612)) (node (lf 1603336999258325028) (lf 1080987063388242016) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 1116976279800709144) (lf 127555698163744) (lf 1116976279800709144) (lf 1116976279800709144))) (node (node (lf 14295441557) (lf 7527172387765978988572) (lf 14295441557) (lf 14295441557)) (node (lf 954873085387358340) (lf 963882476215304250) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7584211025) (lf 130851011411976) (lf 7584211025) (lf 7584211025)) (node (lf 119855827861558) (lf 13154844740) (lf 119855827861558) (lf 119855827861558))) (node (node (lf 6375596055) (lf 123151745237032) (lf 6375596055) (lf 6375596055)) (node (lf 13758980293) (lf 8634085138372831739968) (lf 13758980293) (lf 13758980293)) (node (lf 3326231) (lf 7305604288900155785236) (lf 3326231) (lf 3326231)) (lf 1053954472319729740)) (node (node (lf 90068884478223274941366282) (lf 1053936877918666796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672326) (lf 1053954470105088076) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3490139) (lf 107762206408726) (lf 3490139) (lf 3490139)) (lf 8633778871607937433624))))) (node (node (node (node (node (lf 286725) (lf 864774695634141208) (lf 286725) (lf 286725)) (node (lf 128654538793098) (lf 1035922479140782124) (lf 128654538793098) (lf 128654538793098)) (node (lf 122060220711062) (lf 9150621000632472748108) (lf 122060220711062) (lf 122060220711062)) (node (lf 3408225) (lf 122055857782806) (lf 3408225) (lf 3408225))) (node (node (lf 6346382602072256233604) (lf 1116976278525476888) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1396180759362191382) (lf 918844280247222326) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 13208400238163494748198) (lf 9150666047623862812768) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 85770967138332) (lf 1044942876427452448) (lf 85770967138332) (lf 85770967138332))) (node (node (lf 47832447000599) (lf 8633977032190565351452) (lf 47832447000599) (lf 47832447000599)) (node (lf 56630687883331) (lf 1080976068271767610) (lf 56630687883331) (lf 56630687883331)) (node (lf 132506789224625) (lf 828743704692031500) (lf 132506789224625) (lf 132506789224625)) (node (lf 9060515894) (lf 13557497930) (lf 9060515894) (lf 9060515894))) (node (node (lf 14966595743) (lf 900825483422728232) (lf 14966595743) (lf 14966595743)) (node (lf 936861435992506508) (lf 1080969471202197568) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3277083) (lf 6272613642368306118676) (lf 3277083) (lf 3277083)) (lf 1035944471588290644))) (node (node (node (lf 4630683653) (lf 8855211858086892765208) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 918828888695078956) (lf 3288719399) (lf 3288719399)) (node (lf 1843357) (lf 9150593983432754987092) (lf 1843357) (lf 1843357)) (node (lf 3424627) (lf 90170288537626) (lf 3424627) (lf 3424627))) (node (node (lf 1695879) (lf 1080949679992406044) (lf 1695879) (lf 1695879)) (node (lf 12953575599) (lf 963886874261880886) (lf 12953575599) (lf 12953575599)) (node (lf 136355080093896) (lf 828743704423596040) (lf 136355080093896) (lf 136355080093896)) (node (lf 1116978478555529244) (lf 127555698196516) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 1261021641035644936) (lf 9150548916650155622428) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1646665) (lf 1080983764853276730) (lf 1646665) (lf 1646665)) (node (lf 25233924214) (lf 84671790792716) (lf 25233924214) (lf 25233924214)) (node (lf 117656804573242) (lf 1044949475913236548) (lf 117656804573242) (lf 117656804573242))) (node (node (lf 123708011454623) (lf 981896874993221672) (lf 123708011454623) (lf 123708011454623)) (node (lf 16040714443) (lf 8634031099575349706824) (lf 16040714443) (lf 16040714443)) (node (lf 3309867) (lf 7305703368091958116372) (lf 3309867) (lf 3309867)) (lf 1053962168901124186))) (node (node (node (lf 581639) (lf 1053925882802421784) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 9150566939844758159404) (lf 16040583343) (lf 16040583343)) (node (lf 15101321375) (lf 8634085150467459645526) (lf 15101321375) (lf 15101321375)) (node (lf 83571943604235) (lf 7674701303260138422298) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 9731940489) (lf 900805692213346332) (lf 9731940489) (lf 9731940489)) (node (lf 106115624206496) (lf 1053965465221333046) (lf 106115624206496) (lf 106115624206496)) (node (lf 876589) (lf 6125039683181291503624) (lf 876589) (lf 876589)) (node (lf 9328951336) (lf 108862791794726) (lf 9328951336) (lf 9328951336))) (node (node (lf 86871888846986) (lf 8855491083462813499420) (lf 86871888846986) (lf 86871888846986)) (node (lf 1044949476249747592) (lf 7527172407557188288576) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3350935) (lf 1044928581433901068) (lf 3350935) (lf 3350935)) (lf 105562176782400)) (node (node (lf 2886000675) (lf 1080981565829988392) (lf 2886000675) (lf 2886000675)) (node (lf 123709085556937) (lf 1117002666804543560) (lf 123709085556937) (lf 123709085556937)) (node (lf 3440961) (lf 5903651740395191353366) (lf 3440961) (lf 3440961)) (lf 136348502524004))) (node (node (node (lf 106507) (lf 8855355973274968883224) (lf 106507) (lf 106507)) (node (lf 132504104607889) (lf 117653516009526) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709957996704) (lf 1035947767908565082) (lf 123709957996704) (lf 123709957996704)) (node (lf 954846692946640920) (lf 7305658338692754096160) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 46730922074131) (lf 1035913683047759900) (lf 46730922074131) (lf 46730922074131)) (node (lf 55531042054213) (lf 1080969471201902650) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507192058063) (lf 104462731952136) (lf 132507192058063) (lf 132507192058063)) (node (lf 94567328940076) (lf 111062486171696) (lf 94567328940076) (lf 94567328940076))) (node (node (lf 10805813389) (lf 117653515976744) (lf 10805813389) (lf 10805813389)) (node (lf 5436448843) (lf 8265105220901695832128) (lf 5436448843) (lf 5436448843)) (node (lf 3244303) (lf 5682272796012252938260) (lf 3244303) (lf 3244303)) (lf 109960223293512)) (node (node (lf 15436406918) (lf 1053968763756265512) (lf 15436406918) (lf 15436406918)) (node (lf 6107619411) (lf 8265123241897275113548) (lf 6107619411) (lf 6107619411)) (node (lf 3391829) (lf 7453232285785140805654) (lf 3391829) (lf 3391829)) (lf 6346382606463792283672)))) (node (node (node (node (lf 1138821) (lf 963853888912687128) (lf 1138821) (lf 1138821)) (node (lf 3288703019) (lf 7379562415175108132908) (lf 3288703019) (lf 3288703019)) (node (lf 1558297154224275530) (lf 8265105231896812109908) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3539297) (lf 6272613645666841002010) (lf 3539297) (lf 3539297))) (node (node (lf 7527046286980775231620) (lf 8855491081263790243864) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136902151184537) (lf 109957874253878) (lf 136902151184537) (lf 136902151184537)) (node (lf 128108608413863) (lf 1080992560946430052) (lf 128108608413863) (lf 128108608413863)) (node (lf 954848891969896476) (lf 114359947362336) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 84023517438318590189256710) (lf 8486421093999130017820) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 118210990497987) (lf 1035944469373550650) (lf 118210990497987) (lf 118210990497987)) (node (lf 1085498367650955440) (lf 5682272791614206427148) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 128649974431755) (lf 1900728) (lf 128649974431755) (lf 128649974431755))) (node (node (lf 14966579351) (lf 1008911876090232872) (lf 14966579351) (lf 14966579351)) (node (lf 7449747535) (lf 8855491103254022799424) (lf 7449747535) (lf 7449747535)) (node (lf 3211553) (lf 7305631310497920057364) (lf 3211553) (lf 3211553)) (lf 1117009265149542484))) (node (node (node (lf 13221568645) (lf 83569595039768) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 7896161321232462676012) (lf 4228243499) (lf 4228243499)) (node (lf 1008926177527169180) (lf 1117009263874310228) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3252619) (lf 7231871359099246788634) (lf 3252619) (lf 3252619))) (node (node (lf 7600842271574581133446) (lf 7379472334386467536924) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356162593) (lf 1080980466318344246) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459531) (lf 6124994647185017716744) (lf 7181459531) (lf 7181459531)) (node (lf 9060171816) (lf 108862657576996) (lf 9060171816) (lf 9060171816))) (node (node (lf 101715631349911) (lf 9150566931048665137180) (lf 101715631349911) (lf 101715631349911)) (node (lf 44535120437257) (lf 1080987063388209210) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712007864) (lf 828750301761896460) (lf 16712007864) (lf 16712007864)) (node (lf 126450682773515) (lf 111063962566726) (lf 126450682773515) (lf 126450682773515))) (node (node (lf 123708011454621) (lf 1053954470104891432) (lf 123708011454621) (lf 123708011454621)) (node (lf 1712209) (lf 981894676641169480) (lf 1712209) (lf 1712209)) (node (lf 3359031) (lf 104463537258516) (lf 3359031) (lf 3359031)) (lf 1035951068658057312))) (node (node (node (lf 1630343) (lf 864774698050256920) (lf 1630343) (lf 1630343)) (node (lf 62125695672361) (lf 9150593961442522431532) (lf 62125695672361) (lf 62125695672361)) (node (lf 14967038159) (lf 1080981565830103126) (lf 14967038159) (lf 14967038159)) (node (lf 117656804573195) (lf 7674737332057157451802) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 10805715081) (lf 1008892084880850972) (lf 10805715081) (lf 10805715081)) (node (lf 6644342851) (lf 128649974808630) (lf 6644342851) (lf 6644342851)) (node (lf 827469) (lf 1044923083607244808) (lf 827469) (lf 827469)) (node (lf 136348502523944) (lf 15570616358) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 1286173) (lf 94561892663336) (lf 1286173) (lf 1286173)) (node (lf 58829979623499) (lf 8486403099391829803072) (lf 58829979623499) (lf 58829979623499)) (node (lf 3178761) (lf 855785093665898508) (lf 3178761) (lf 3178761)) (lf 1053947874981527616)) (node (node (lf 10773096719422698307588) (lf 1053962166686400552) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 132506252353737) (lf 7896161338824648720460) (lf 132506252353737) (lf 132506252353737)) (node (lf 3178821) (lf 828747003898052630) (lf 3178821) (lf 3178821)) (lf 1080990363466727526))) (node (node (node (lf 1155211) (lf 8855392002071987912728) (lf 1155211) (lf 1155211)) (node (lf 8855301943827497320592) (lf 128649974464566) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6778806307) (lf 8855473103149164445786) (lf 6778806307) (lf 6778806307)) (node (lf 1008889888743620632) (lf 93469226123296) (lf 1008889888743620632) (lf 1008889888743620632))) (node (node (lf 46731190509573) (lf 7379562406379015110684) (lf 46731190509573) (lf 46731190509573)) (node (lf 117111747289283) (lf 981894675969933370) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040943847) (lf 1044943974328483848) (lf 16040943847) (lf 16040943847)) (node (lf 105562176487478) (lf 15570698288) (lf 105562176487478) (lf 105562176487478))) (node (node (lf 2214846491) (lf 131948911968296) (lf 2214846491) (lf 2214846491)) (node (lf 5167996941) (lf 8265123235300205346880) (lf 5167996941) (lf 5167996941)) (node (lf 3195157) (lf 82473304375316) (lf 3195157) (lf 3195157)) (lf 1117002667811340360)) (node (node (lf 26940786663433) (lf 1117024657037197352) (lf 26940786663433) (lf 26940786663433)) (node (lf 186922681647124) (lf 8855419052257054507084) (lf 186922681647124) (lf 186922681647124)) (node (lf 3539285) (lf 7305703369191469744150) (lf 3539285) (lf 3539285)) (lf 7526974227183351070744)))) (node (node (node (node (lf 106661890015364) (lf 1035911484024356888) (lf 106661890015364) (lf 106661890015364)) (node (lf 97318390292621) (lf 8855301941074556616748) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967070875) (lf 9150548947436481200212) (lf 14967070875) (lf 14967070875)) (node (lf 3408231) (lf 7231844337501482516506) (lf 3408231) (lf 3408231))) (node (node (lf 1302673) (lf 85765531172892) (lf 1302673) (lf 1302673)) (node (lf 172627486793754) (lf 954875276826345526) (lf 172627486793754) (lf 172627486793754)) (node (lf 1071984270166769830) (lf 9150666050922397696102) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 85770967482396) (lf 6272640672762163413028) (lf 85770967482396) (lf 85770967482396))) (node (node (lf 117657945956486) (lf 954848889621086236) (lf 117657945956486) (lf 117657945956486)) (node (lf 127008023060679) (lf 981902372551442490) (lf 127008023060679) (lf 127008023060679)) (node (lf 203417570787410) (lf 6125012663782550487052) (lf 203417570787410) (lf 203417570787410)) (node (lf 131948911968267) (lf 108864402407486) (lf 131948911968267) (lf 131948911968267))) (node (node (lf 53328528777241) (lf 918844280247222312) (lf 53328528777241) (lf 53328528777241)) (node (lf 6375989319) (lf 8265060189303468556360) (lf 6375989319) (lf 6375989319)) (node (lf 3211559) (lf 90169885884436) (lf 3211559) (lf 3211559)) (lf 1035945571099918422))) (node (node (node (lf 11074183301) (lf 864774695634288664) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 8486457131592242069548) (lf 11879702695) (lf 11879702695)) (node (lf 53332690034719) (lf 8855491114249139077204) (lf 53332690034719) (lf 53332690034719)) (node (lf 3449251) (lf 93468823470106) (lf 3449251) (lf 3449251))) (node (node (lf 3288473613) (lf 8264916049926136627228) (lf 3288473613) (lf 3288473613)) (node (lf 175926222913568) (lf 1053959967663112246) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411765419) (lf 5903651732698609958920) (lf 131407411765419) (lf 131407411765419)) (node (lf 109955994943499) (lf 7305703377987562766374) (lf 109955994943499) (lf 109955994943499))) (node (node (lf 6789122479188201341064) (lf 8855446047466539712540) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 110514274869385) (lf 131948912345146) (lf 110514274869385) (lf 110514274869385)) (node (lf 1949886) (lf 7674566187574735667212) (lf 1949886) (lf 1949886)) (node (lf 136348502523962) (lf 15570878534) (lf 136348502523962) (lf 136348502523962))) (node (node (lf 7084274890716363292816) (lf 116554944118824) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 62128917192781) (lf 1008916274405441608) (lf 62128917192781) (lf 62128917192781)) (node (lf 3359035) (lf 8781532965983954173972) (lf 3359035) (lf 3359035)) (lf 1117015861950873696))) (node (node (node (lf 79791760533807327459983364) (lf 900803495069286424) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91880723694654925561987088) (lf 1116987273641754668) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332689952801) (lf 9150621006130030886998) (lf 53332689952801) (lf 53332689952801)) (node (lf 774702708119928856) (lf 6125057710773940551712) (lf 774702708119928856) (lf 774702708119928856))) (node (node (lf 14027071633) (lf 1116978477548355612) (lf 14027071633) (lf 14027071633)) (node (lf 13624729795) (lf 1117019159478976566) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929895) (lf 91268592222216) (lf 62129856929895) (lf 62129856929895)) (node (lf 864785695783780396) (lf 127555698245674) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 18143888187405) (lf 1008900880973791272) (lf 18143888187405) (lf 18143888187405)) (node (lf 129207314784459) (lf 918839883811356736) (lf 129207314784459) (lf 129207314784459)) (node (lf 3293449) (lf 12349177868) (lf 3293449) (lf 3293449)) (lf 1116998270033264704)) (node (node (lf 30239321546787) (lf 1035951066443415592) (lf 30239321546787) (lf 30239321546787)) (node (lf 8855446076609906966728) (lf 8486457149184428113996) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3211591) (lf 1044919786011836438) (lf 3211591) (lf 3211591)) (lf 1117019160754192486))) (node (node (node (lf 80999653353768227677749252) (lf 8855419023669752184856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515669) (lf 918839882200645686) (lf 1515669) (lf 1515669)) (node (lf 7181459523) (lf 9150666044325327929434) (lf 7181459523) (lf 7181459523)) (node (lf 1053925884748972056) (lf 855785095008075808) (lf 1053925884748972056) (lf 1053925884748972056))) (node (node (lf 10537345173) (lf 8633941003393546321948) (lf 10537345173) (lf 10537345173)) (node (lf 954875284611965122) (lf 1080973869248479290) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16040911023) (lf 1044949471886704648) (lf 16040911023) (lf 16040911023)) (node (lf 112159514787894) (lf 127556101013566) (lf 112159514787894) (lf 112159514787894))) (node (node (lf 2080595991) (lf 116553870164008) (lf 2080595991) (lf 2080595991)) (node (lf 114912724082885) (lf 9150566950839874437184) (lf 114912724082885) (lf 114912724082885)) (node (lf 3227927) (lf 828747003763834900) (lf 3227927) (lf 3227927)) (lf 112159514984524)) (node (node (lf 1400875) (lf 954857684640120876) (lf 1400875) (lf 1400875)) (node (lf 14295793812) (lf 8855446073854818779212) (lf 14295793812) (lf 14295793812)) (node (lf 3359067) (lf 12349259798) (lf 3359067) (lf 3359067)) (lf 8264843990133075312664)))) (node (node (node (node (lf 4630585349) (lf 7084324427007554584600) (lf 4630585349) (lf 4630585349)) (node (lf 96768634470540) (lf 8265042159511796252716) (lf 96768634470540) (lf 96768634470540)) (node (lf 1794253) (lf 1008922871475208276) (lf 1794253) (lf 1794253)) (node (lf 3309935) (lf 6125057707475405668378) (lf 3309935) (lf 3309935))) (node (node (lf 1433739) (lf 981870486713860124) (lf 1433739) (lf 1433739)) (node (lf 35738356244535) (lf 112156897542198) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904835915977) (lf 5903588682303826657288) (lf 136904835915977) (lf 136904835915977)) (node (lf 1053928084040663068) (lf 93469494558756) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 13745439023113) (lf 8265105201110486532124) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486430125394151096454) (lf 1080981565829988410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798679) (lf 7010456379322219577356) (lf 7986798679) (lf 7986798679)) (node (lf 105562444922938) (lf 108864805060676) (lf 105562444922938) (lf 105562444922938))) (node (node (lf 87045020344130017658339344) (lf 109957874253864) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14966989007) (lf 9150503904843137646664) (lf 14966989007) (lf 14966989007)) (node (lf 3457321) (lf 1044926382947483668) (lf 3457321) (lf 3457321)) (lf 119853479051275))) (node (node (node (lf 1105927) (lf 963853888912834584) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 8634040091381441675308) (lf 12819226795) (lf 12819226795)) (node (lf 123710025195735) (lf 8855419057754612645974) (lf 123710025195735) (lf 123710025195735)) (node (lf 3187075) (lf 855785094605422618) (lf 3187075) (lf 3187075))) (node (node (lf 5435957257) (lf 8855211860285916020764) (lf 5435957257) (lf 5435957257)) (node (lf 106115288670369) (lf 1053962166686400566) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772237994) (lf 828747002958528520) (lf 15772237994) (lf 15772237994)) (node (lf 119855827861544) (lf 12349390886) (lf 119855827861544) (lf 119855827861544))) (node (node (lf 828750302635262088) (lf 1080949679992897564) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 128107132035209) (lf 1117019159478976570) (lf 128107132035209) (lf 128107132035209)) (node (lf 3195139) (lf 1044925282898968588) (lf 3195139) (lf 3195139)) (node (lf 963875882433953856) (lf 15570960464) (lf 963875882433953856) (lf 963875882433953856))) (node (node (lf 8265006124671624741008) (lf 981902372551442472) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 132505178595533) (lf 9150593976835685220424) (lf 132505178595533) (lf 132505178595533)) (node (lf 3522875) (lf 114359142055956) (lf 3522875) (lf 3522875)) (lf 128651921014884))) (node (node (node (lf 7379382255801213173892) (lf 8265060162915189489688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132504104607919) (lf 105557411708982) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101321425) (lf 1008926170010091610) (lf 15101321425) (lf 15101321425)) (node (lf 83572212318232) (lf 90170691190816) (lf 83572212318232) (lf 83572212318232))) (node (node (lf 1812111379) (lf 963856087936090140) (lf 1812111379) (lf 1812111379)) (node (lf 46734412128323) (lf 900825483422728250) (lf 46734412128323) (lf 46734412128323)) (node (lf 16175194347) (lf 1044931879700398088) (lf 16175194347) (lf 16175194347)) (node (lf 954857688331354156) (lf 127555698294832) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 88521223397517) (lf 105557411676200) (lf 88521223397517) (lf 88521223397517)) (node (lf 8634058124478226456714) (lf 954868680830386240) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3260685) (lf 1044942875085275148) (lf 3260685) (lf 3260685)) (lf 954873081494143048)) (node (node (lf 56628540137507) (lf 126450683117608) (lf 56628540137507) (lf 56628540137507)) (node (lf 8855446076609906933904) (lf 963882477154910284) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3244363) (lf 1044923084546768918) (lf 3244363) (lf 3244363)) (lf 1117021359777448042))) (node (node (node (lf 112711552868493) (lf 8855446045267516456984) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307581975) (lf 105559827677238) (lf 34638307581975) (lf 34638307581975)) (node (lf 1892455) (lf 1117015860944076896) (lf 1892455) (lf 1892455)) (node (lf 85770966990876) (lf 7305766425083811184672) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 14295474325) (lf 7822320292945868685340) (lf 14295474325) (lf 14295474325)) (node (lf 954875284410613892) (lf 1008918473160097850) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856716849) (lf 5534689831825006821388) (lf 62129856716849) (lf 62129856716849)) (node (lf 119856096297014) (lf 127556503666756) (lf 119856096297014) (lf 119856096297014))) (node (node (lf 6375858207) (lf 6711361576) (lf 6375858207) (lf 6375858207)) (node (lf 14027432133) (lf 8855446067257749012544) (lf 14027432133) (lf 14027432133)) (node (lf 3424537) (lf 7674539170375017906196) (lf 3424537) (lf 3424537)) (lf 1117004866834595916)) (node (node (lf 129204361732267) (lf 1080958476085542956) (lf 129204361732267) (lf 129204361732267)) (node (lf 12618104422856248672278) (lf 1080976068271964236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3539291) (lf 1044942875756363798) (lf 3539291) (lf 3539291)) (lf 8855139800492854706200))))) (node (node (node (node (node (lf 286739) (lf 900803493189976088) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 1053936877918699564) (lf 1417261) (lf 1417261)) (node (lf 122060220711062) (lf 8855491109851092566092) (lf 122060220711062) (lf 122060220711062)) (node (lf 3440993) (lf 15570485270) (lf 3440993) (lf 3440993))) (node (node (lf 7526974222789667537028) (lf 8634112137980363456536) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953526425) (lf 954873077803057206) (lf 12953526425) (lf 12953526425)) (node (lf 13208400242012120989734) (lf 1053968763756265572) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 85771235573788) (lf 7674737335355692335136) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 47832446984211) (lf 8855337961075482624028) (lf 47832446984211) (lf 47832446984211)) (node (lf 56630687948871) (lf 1117004865827602490) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507124957392) (lf 7010429357724455305228) (lf 132507124957392) (lf 132507124957392)) (node (lf 6711328779) (lf 13960151120) (lf 6711328779) (lf 6711328779))) (node (node (lf 12819095707) (lf 918839882200645672) (lf 12819095707) (lf 12819095707)) (node (lf 5436465227) (lf 1116998268758032448) (lf 5436465227) (lf 5436465227)) (node (lf 3375389) (lf 828750302298767380) (lf 3375389) (lf 3375389)) (lf 1035944469373550603))) (node (node (node (lf 9463472261) (lf 9150359763266782461976) (lf 9463472261) (lf 9463472261)) (node (lf 4228259887) (lf 8633995055385167888428) (lf 4228259887) (lf 4228259887)) (node (lf 1745101) (lf 1035944469373681748) (lf 1745101) (lf 1745101)) (node (lf 3473779) (lf 1044925283838492698) (lf 3473779) (lf 3473779))) (node (node (lf 1433759) (lf 1116978477548240924) (lf 1433759) (lf 1433759)) (node (lf 12953575583) (lf 981901273039798326) (lf 12953575583) (lf 12953575583)) (node (lf 1117024664621465800) (lf 81372987424776) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 1116978478823964700) (lf 104464611000356) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 1261025489527668744) (lf 981870487385358364) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 44535120453701) (lf 123152013983802) (lf 44535120453701) (lf 44535120453701)) (node (lf 25233924214) (lf 6051252709085342334988) (lf 25233924214) (lf 25233924214)) (node (lf 119856096297018) (lf 122058944790596) (lf 119856096297018) (lf 119856096297018))) (node (node (lf 106113677893785) (lf 1008918473160097832) (lf 106113677893785) (lf 106113677893785)) (node (lf 14966972615) (lf 8855392028460266979400) (lf 14966972615) (lf 14966972615)) (node (lf 3178801) (lf 96766955749396) (lf 3178801) (lf 3178801)) (lf 1117012563415990362))) (node (node (node (lf 1122439) (lf 1080947480969297944) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 1008900881242652716) (lf 1450033) (lf 1450033)) (node (lf 14967070935) (lf 9150593984532266614870) (lf 14967070935) (lf 14967070935)) (node (lf 85770966892555) (lf 7305793443383040573466) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 10805715085) (lf 918820090991263772) (lf 10805715085) (lf 10805715085)) (node (lf 106115221553312) (lf 1080987063388209206) (lf 106115221553312) (lf 106115221553312)) (node (lf 925797) (lf 6493974564656153624584) (lf 925797) (lf 925797)) (node (lf 126452897726504) (lf 111061815083046) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 981871590655615114) (lf 9150638988642703196188) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1044949476249731208) (lf 7822320312737077985344) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 3449251) (lf 7305703363693911605260) (lf 3449251) (lf 3449251)) (lf 105559827677195)) (node (node (lf 6644129827) (lf 1117010363385823272) (lf 6644129827) (lf 6644129827)) (node (lf 132505178579145) (lf 8634112164368642523208) (lf 132505178579145) (lf 132505178579145)) (node (lf 3506497) (lf 6051225692985136201750) (lf 3506497) (lf 3506497)) (lf 136348770959460))) (node (node (node (lf 221195) (lf 8265096191712208519192) (lf 221195) (lf 221195)) (node (lf 864788446912544912) (lf 119852807700534) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6913040483) (lf 1053962166686482522) (lf 6913040483) (lf 6913040483)) (node (lf 963853892201398296) (lf 7453232291282698944544) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 46731190509587) (lf 1053928081825677340) (lf 46731190509587) (lf 46731190509587)) (node (lf 55531042086981) (lf 1116998268757737530) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192058031) (lf 107761266884616) (lf 132507192058031) (lf 132507192058031)) (node (lf 1053936880133685292) (lf 1044946176036126768) (lf 1053936880133685292) (lf 1053936880133685292))) (node (node (lf 10537312397) (lf 119852807667752) (lf 10537312397) (lf 10537312397)) (node (lf 44535388921869) (lf 963875880085143616) (lf 44535388921869) (lf 44535388921869)) (node (lf 3260687) (lf 5903633724897170210836) (lf 3260687) (lf 3260687)) (lf 1035937874518523976)) (node (node (lf 126455515504774) (lf 1117019159478976552) (lf 126455515504774) (lf 126455515504774)) (node (lf 5839151123) (lf 981896875664425036) (lf 5839151123) (lf 5839151123)) (node (lf 3424597) (lf 91269531746326) (lf 3424597) (lf 3424597)) (lf 702645108377616408)))) (node (node (node (node (lf 1597573) (lf 981868287690604568) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 1558297154224275482) (lf 963886875201421396) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309923) (lf 6493974574551758274586) (lf 3309923) (lf 3309923))) (node (node (lf 81605370723245044590002182) (lf 9150638986443679940632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136352328261784) (lf 1035937872303685686) (lf 136352328261784) (lf 136352328261784)) (node (lf 130857454854342) (lf 1117021358502264932) (lf 130857454854342) (lf 130857454854342)) (node (lf 963856091224653852) (lf 122056528871456) (lf 963856091224653852) (lf 963856091224653852))) (node (node (lf 84023517546408279781031942) (lf 8633995046589074866204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 127007083520195) (lf 1053958868151468090) (lf 127007083520195) (lf 127007083520195)) (node (lf 132506722107568) (lf 5903633720499123699724) (lf 132506722107568) (lf 132506722107568)) (node (lf 128652189450294) (lf 15973417070) (lf 128652189450294) (lf 128652189450294))) (node (node (lf 14966841503) (lf 105559827677224) (lf 14966841503) (lf 14966841503)) (node (lf 5302214727) (lf 9150639008433912496192) (lf 5302214727) (lf 5302214727)) (node (lf 3244321) (lf 7674566191972782178324) (lf 3244321) (lf 3244321)) (lf 981902375571374166))) (node (node (node (lf 10000375941) (lf 1053925882802389016) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 8043735273822407524396) (lf 4228243495) (lf 4228243495)) (node (lf 1826911) (lf 8634112170965712289876) (lf 1826911) (lf 1826911)) (node (lf 3375481) (lf 7674593216869081333786) (lf 3375481) (lf 3375481))) (node (node (lf 1187857) (lf 7527046286976412385308) (lf 1187857) (lf 1187857)) (node (lf 175926223028272) (lf 1117009263874179126) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459499) (lf 828744803935240200) (lf 7181459499) (lf 7181459499)) (node (lf 9328607272) (lf 114360215797796) (lf 9328607272) (lf 9328607272))) (node (node (lf 88520954912905) (lf 1008892085149630492) (lf 88520954912905) (lf 88520954912905)) (node (lf 1477224663142137864) (lf 1117015860944044090) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2039992) (lf 7010483400919983849484) (lf 2039992) (lf 2039992)) (node (lf 128652189450298) (lf 114362497499206) (lf 128652189450298) (lf 128652189450298))) (node (node (lf 106113677861009) (lf 1080976068271767592) (lf 106113677861009) (lf 106113677861009)) (node (lf 53331750395977) (lf 8486484168583169130568) (lf 53331750395977) (lf 53331750395977)) (node (lf 3408183) (lf 7453367392674450538516) (lf 3408183) (lf 3408183)) (lf 1053965467167572064))) (node (node (node (lf 40133852274697) (lf 8633941001194523066392) (lf 40133852274697) (lf 40133852274697)) (node (lf 62126769446957) (lf 1035922479141126188) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038111) (lf 1117010363385938006) (lf 14967038111) (lf 14967038111)) (node (lf 702645113813434392) (lf 108861986488346) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 11879456905) (lf 85768618295324) (lf 11879456905) (lf 11879456905)) (node (lf 5033746499) (lf 131948912345142) (lf 5033746499) (lf 5033746499)) (node (lf 827437) (lf 90169080578056) (lf 827437) (lf 827437)) (node (lf 136348770959400) (lf 96768432144426) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 18143888236565) (lf 954857684640038952) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291179273090748661770) (lf 8633977051981774651456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3211529) (lf 882806691430170636) (lf 3211529) (lf 3211529)) (lf 1053947875249963072)) (node (node (lf 10773348921001831055364) (lf 1080983764853276712) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 123709085524113) (lf 8043735291414593568844) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227973) (lf 7010456384819777716246) (lf 3227973) (lf 3227973)) (lf 1080990361923141643))) (node (node (node (lf 1269899) (lf 963853889852588056) (lf 1269899) (lf 1269899)) (node (lf 1080969475564880016) (lf 131948912001078) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 7181492323) (lf 9150621008329054142554) (lf 7181492323) (lf 7181492323)) (node (lf 83571944226840) (lf 7305703374689027883040) (lf 83571944226840) (lf 83571944226840))) (node (node (lf 10182728842672787832836) (lf 7896071240443822080028) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 117111747322053) (lf 1008916274136809530) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040943823) (lf 111059801817096) (lf 16040943823) (lf 16040943823)) (node (lf 105562444922934) (lf 1044957171152568368) (lf 105562444922934) (lf 105562444922934))) (node (node (lf 2214846487) (lf 136347495350312) (lf 2214846487) (lf 2214846487)) (node (lf 5436448837) (lf 981890278594658368) (lf 5436448837) (lf 5436448837)) (node (lf 3227925) (lf 6051225691885624573972) (lf 3227925) (lf 3227925)) (lf 963882479503720524)) (node (node (lf 26940786647049) (lf 94561892745260) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531270608053633044) (lf 1008918473428697164) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3359063) (lf 96767089967126) (lf 3359063) (lf 3359063)) (lf 7822122132363240767512)))) (node (node (node (node (lf 872488965) (lf 1053925882802274328) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 7527172396562072010796) (lf 97318390243469) (lf 97318390243469)) (node (lf 122060489179290) (lf 981901273710936148) (lf 122060489179290) (lf 122060489179290)) (node (lf 3457383) (lf 7305631313796454940698) (lf 3457383) (lf 3457383))) (node (node (lf 1433745) (lf 85765799608348) (lf 1433745) (lf 1433745)) (node (lf 1414164371814563866) (lf 963882476215304246) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 130857387475110) (lf 9150666053121420951658) (lf 130857387475110) (lf 130857387475110)) (node (lf 85768618082315) (lf 91270471270436) (lf 85768618082315) (lf 85768618082315))) (node (node (lf 117658348609670) (lf 8634031075386093895708) (lf 117658348609670) (lf 117658348609670)) (node (lf 127007486173379) (lf 1008923970718318650) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495)) (node (lf 131950724382774) (lf 111063425695806) (lf 131950724382774) (lf 131950724382774))) (node (node (lf 53330676293661) (lf 954873077803057192) (lf 53330676293661) (lf 53330676293661)) (node (lf 7449731143) (lf 918844281857867848) (lf 7449731143) (lf 7449731143)) (node (lf 3227943) (lf 7231871355800711905300) (lf 3227943) (lf 3227943)) (lf 1080981567373705302))) (node (node (node (lf 13221666949) (lf 900803493190123544) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 8634031084182186917932) (lf 12819243183) (lf 12819243183)) (node (lf 105784551419033653416149022) (lf 9150639019429028773972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473785) (lf 1044928582373425178) (lf 3473785) (lf 3473785))) (node (node (lf 5435957261) (lf 774704904525938716) (lf 5435957261) (lf 5435957261)) (node (lf 106115691389105) (lf 1080981565829988406) (lf 106115691389105) (lf 106115691389105)) (node (lf 15973834954) (lf 6051225685288554807304) (lf 15973834954) (lf 15973834954)) (node (lf 112159246352424) (lf 7674638259462424887334) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 720660063086346376) (lf 9150593952646429409308) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 128107132035271) (lf 136347495727162) (lf 128107132035271) (lf 128107132035271)) (node (lf 1818814) (lf 87970325725196) (lf 1818814) (lf 1818814)) (node (lf 136348770959418) (lf 130855172161606) (lf 136348770959418) (lf 136348770959418))) (node (node (lf 8264866511433774596240) (lf 1053958868151468072) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 62128917192777) (lf 8486511190180933402696) (lf 62128917192777) (lf 62128917192777)) (node (lf 3391803) (lf 7674737328758622568468) (lf 3391803) (lf 3391803)) (lf 1117015862219309152))) (node (node (node (lf 79791760605864921497911300) (lf 8633977029991542095896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91882494582086001678942224) (lf 8855491092258906521644) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 193520556818512) (lf 8855491115348650704982) (lf 193520556818512) (lf 193520556818512)) (node (lf 83571943850008) (lf 6272631663363885400096) (lf 83571943850008) (lf 83571943850008))) (node (node (lf 14027202705) (lf 900805692213379100) (lf 14027202705) (lf 14027202705)) (node (lf 111063963566275) (lf 1080992560946430006) (lf 111063963566275) (lf 111063963566275)) (node (lf 110620845065368920025317422) (lf 1044926382142177288) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 900814492534374444) (lf 111062083518506) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 1279039888305635348) (lf 94564711235624) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 129207314768067) (lf 8633995066380284166208) (lf 129207314768067) (lf 129207314768067)) (node (lf 3178765) (lf 1044939576550342668) (lf 3178765) (lf 3178765)) (lf 918844284206678088)) (node (node (lf 30239724216359) (lf 1053965465221333032) (lf 30239724216359) (lf 30239724216359)) (node (lf 8265082710607389065360) (lf 8634031101774372962380) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3342663) (lf 828750302432985110) (lf 3342663) (lf 3342663)) (lf 1080992562489983082))) (node (node (node (lf 81000833945388945089052676) (lf 1008889886126374936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351829) (lf 963875879145439286) (lf 1351829) (lf 1351829)) (node (lf 106993846205060452603936802) (lf 1035951066443448416) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 1080947482513244184) (lf 891813892027105312) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 10268876933) (lf 8855301932278463594524) (lf 10268876933) (lf 10268876933)) (node (lf 7822338331541218279556) (lf 1117002666804314170) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8855513644349823500462) (lf 122054918258696) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 116557292929078) (lf 909834889216999492) (lf 116557292929078) (lf 116557292929078))) (node (node (lf 4228112411) (lf 117653516009512) (lf 4228112411) (lf 4228112411)) (node (lf 14027432139) (lf 1008911876358930496) (lf 14027432139) (lf 14027432139)) (node (lf 3277079) (lf 7010456383720266088468) (lf 3277079) (lf 3277079)) (lf 1035940073541779532)) (node (node (lf 58827831877675) (lf 981879282806997036) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 9150593979034708475980) (lf 1761367) (lf 1761367)) (node (lf 3391835) (lf 104463671476246) (lf 3391835) (lf 3391835)) (lf 702645111464624152)))) (node (node (node (node (lf 1409392645) (lf 8264916047727113371672) (lf 1409392645) (lf 1409392645)) (node (lf 95119165653132) (lf 900814490185564204) (lf 95119165653132) (lf 95119165653132)) (node (lf 1794205) (lf 8486511196778003169364) (lf 1794205) (lf 1794205)) (node (lf 3482023) (lf 6272631660065350516762) (lf 3482023) (lf 3482023))) (node (node (lf 1695883) (lf 1008892084880736284) (lf 1695883) (lf 1695883)) (node (lf 35738356244511) (lf 1053954470104891446) (lf 35738356244511) (lf 35738356244511)) (node (lf 136905372803273) (lf 76974940848136) (lf 136905372803273) (lf 136905372803273)) (node (lf 1080949681536499740) (lf 1044928583044513828) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 18143619768329) (lf 963856088875843612) (lf 18143619768329) (lf 18143619768329)) (node (lf 8486466154191170060422) (lf 1008926169741606970) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798647) (lf 7231817308207136849932) (lf 7986798647) (lf 7986798647)) (node (lf 109960223064122) (lf 1044943978355015748) (lf 109960223064122) (lf 109960223064122))) (node (node (lf 87046200935750735069642768) (lf 1035937872303685672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 16040730831) (lf 8043735289215570313288) (lf 16040730831) (lf 16040730831)) (node (lf 3195179) (lf 7231889370199221420052) (lf 3195179) (lf 3195179)) (lf 119856096378970))) (node (node (node (lf 73735) (lf 1008889885857628184) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 9150548925446248644652) (lf 16040452267) (lf 16040452267)) (node (lf 15101321435) (lf 9150566962934502342742) (lf 15101321435) (lf 15101321435)) (node (lf 3219847) (lf 936849887898239002) (lf 3219847) (lf 3219847))) (node (node (lf 3288604689) (lf 9150359765465805717532) (lf 3288604689) (lf 3288604689)) (node (lf 869299194036617376) (lf 1080983764853276726) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 925803) (lf 7010456377123196321800) (lf 925803) (lf 925803)) (node (lf 119856096297000) (lf 127555698212902) (lf 119856096297000) (lf 119856096297000))) (node (node (lf 32437539397651) (lf 1116978477548732444) (lf 32437539397651) (lf 32437539397651)) (node (lf 1044949476249747652) (lf 1080992560946430010) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 3227907) (lf 7231871351402665394188) (lf 3227907) (lf 3227907)) (node (lf 981890281211904064) (lf 15571075166) (lf 981890281211904064) (lf 981890281211904064))) (node (node (lf 8265006124671490523280) (lf 1008923970718318632) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 123709085573321) (lf 1035937872303915080) (lf 123709085573321) (lf 123709085573321)) (node (lf 3350935) (lf 1044949472692011028) (lf 3350935) (lf 3350935)) (lf 128652189450340))) (node (node (node (lf 900799099506311300) (lf 918817893578801176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766673) (lf 109955995090998) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101321377) (lf 8486511200076538052698) (lf 15101321377) (lf 15101321377)) (node (lf 864774700399067160) (lf 1044925284241145888) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 1812127763) (lf 981870486714007580) (lf 1812127763) (lf 1812127763)) (node (lf 55531042021443) (lf 918839882200645690) (lf 55531042021443) (lf 55531042021443)) (node (lf 132507192090831) (lf 855785093397463048) (lf 132507192090831) (lf 132507192090831)) (node (lf 981879286095626284) (lf 104465416306736) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 10805813403) (lf 109955995058216) (lf 10805813403) (lf 10805813403)) (node (lf 8634058124478159274122) (lf 8634031095177303195712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3293453) (lf 108861046964236) (lf 3293453) (lf 3293453)) (lf 963880280480464968)) (node (node (lf 88858040197222780681601030) (lf 128649974808616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8855446076609772716176) (lf 8486466156383682871372) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3293515) (lf 6272631657866327261206) (lf 3293515) (lf 3293515)) (lf 1117024658043895920))) (node (node (node (lf 95118293049477) (lf 1035911484024848408) (lf 95118293049477) (lf 95118293049477)) (node (lf 1396149973036613654) (lf 1053947873035026486) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 61029808136231) (lf 9150621011627589025888) (lf 61029808136231) (lf 61029808136231)) (node (lf 774704907143184412) (lf 104464342564896) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 14295408773) (lf 8043681221830785957916) (lf 14295408773) (lf 14295408773)) (node (lf 954875284611965060) (lf 112156897542202) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 132507192074449) (lf 6051198665889813790732) (lf 132507192074449) (lf 132507192074449)) (node (lf 123154362794038) (lf 13289062470) (lf 123154362794038) (lf 123154362794038))) (node (node (lf 10805829787) (lf 128649974464552) (lf 10805829787) (lf 10805829787)) (node (lf 114912724033677) (lf 9150593972437638709312) (lf 114912724033677) (lf 114912724033677)) (node (lf 3490073) (lf 84672327663636) (lf 3490073) (lf 3490073)) (lf 1117004867103031372)) (node (node (lf 95669055742090) (lf 900814488306401324) (lf 95669055742090) (lf 95669055742090)) (node (lf 14899929286) (lf 1117004865827799116) (lf 14899929286) (lf 14899929286)) (node (lf 3318163) (lf 108861718052886) (lf 3318163) (lf 3318163)) (lf 774702701744554008))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 918817891967893528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 1080958476085575724) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794139) (lf 9150639015030982262860) (lf 1794139) (lf 1794139)) (node (lf 3490145) (lf 6051252716781923729434) (lf 3490145) (lf 3490145))) (node (node (lf 7527046280383705464964) (lf 8855473066865280729112) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711688377) (lf 981894675969933366) (lf 16711688377) (lf 16711688377)) (node (lf 131407277777095) (lf 1080990361923141732) (lf 131407277777095) (lf 131407277777095)) (node (lf 864776899690758172) (lf 108862389141536) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 47832447049751) (lf 7896125283639350624284) (lf 47832447049751) (lf 47832447049751)) (node (lf 98530627489893313900199942) (lf 1008922871206674490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507124957360) (lf 7305577262904345001996) (lf 132507124957360) (lf 132507124957360)) (node (lf 9328951350) (lf 127557308973136) (lf 9328951350) (lf 9328951350))) (node (node (lf 14966579355) (lf 963875879145439272) (lf 14966579355) (lf 14966579355)) (node (lf 5436465223) (lf 8855473088855513284672) (lf 5436465223) (lf 5436465223)) (node (lf 3391773) (lf 7010483405318030360596) (lf 3391773) (lf 3391773)) (lf 1080980467862077524))) (node (node (node (lf 10000343173) (lf 83566776467480) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 8855355984270085161004) (lf 7449485359) (lf 7449485359)) (node (lf 1745053) (lf 1053958868151599188) (lf 1745053) (lf 1745053)) (node (lf 3506547) (lf 6272640667264605274138) (lf 3506547) (lf 3506547))) (node (node (lf 1695903) (lf 774704901438930972) (lf 1695903) (lf 1695903)) (node (lf 105565935485086) (lf 116554944118838) (lf 105565935485086) (lf 105565935485086)) (node (lf 136355549880520) (lf 1044916486537379848) (lf 136355549880520) (lf 136355549880520)) (node (lf 9060139048) (lf 1044939578160955428) (lf 9060139048) (lf 9060139048))) (node (node (lf 88520954929301) (lf 8486484144393913319452) (lf 88520954929301) (lf 88520954929301)) (node (lf 40136939708425) (lf 1035951066443415610) (lf 40136939708425) (lf 40136939708425)) (node (lf 3080313) (lf 6125039685380314759180) (lf 3080313) (lf 3080313)) (node (lf 123154631229498) (lf 15570862148) (lf 123154631229498) (lf 123154631229498))) (node (node (lf 123705863938201) (lf 112156897542184) (lf 123705863938201) (lf 123705863938201)) (node (lf 16040714439) (lf 963880278131654728) (lf 16040714439) (lf 16040714439)) (node (lf 3211569) (lf 1044931880505704468) (lf 3211569) (lf 3211569)) (lf 1117012563684425818))) (node (node (node (lf 1237127) (lf 1116976278525132824) (lf 1237127) (lf 1237127)) (node (lf 35737416622121) (lf 8634085127377715462188) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967070927) (lf 1035945568885309526) (lf 14967070927) (lf 14967070927)) (node (lf 9060024331) (lf 107762474844186) (lf 9060024331) (lf 9060024331))) (node (node (lf 11879456909) (lf 963856087936057372) (lf 11879456909) (lf 11879456909)) (node (lf 4765294659) (lf 1117015860944044086) (lf 4765294659) (lf 4765294659)) (node (lf 925773) (lf 828750301493461000) (lf 925773) (lf 925773)) (node (lf 131950455947304) (lf 114360350015526) (lf 131950455947304) (lf 131950455947304))) (node (node (lf 119857237680266) (lf 9150666010240467468316) (lf 119857237680266) (lf 119857237680266)) (node (lf 1663051) (lf 8043681241621995257920) (lf 1663051) (lf 1663051)) (node (lf 3514795) (lf 96766418878476) (lf 3514795) (lf 3514795)) (lf 105562445217856)) (node (node (lf 1351717) (lf 1008926169741606952) (lf 1351717) (lf 1351717)) (node (lf 132506252353741) (lf 9150639012831959007304) (lf 132506252353741) (lf 132506252353741)) (node (lf 3522881) (lf 6125012669280108625942) (lf 3522881) (lf 3522881)) (lf 1053968765702455398))) (node (node (node (lf 352267) (lf 954846690597830680) (lf 352267) (lf 352267)) (node (lf 1080969475564880044) (lf 123151745237046) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7181475939) (lf 1080983764853358682) (lf 7181475939) (lf 7181475939)) (node (lf 981868290710913048) (lf 91270202834976) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 46731190542357) (lf 1080949679992553500) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681079912863791333380) (lf 918844280247222330) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194319) (lf 1044942874816839688) (lf 16175194319) (lf 16175194319)) (node (lf 1116987274916986924) (lf 114361021104176) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 720662262378037388) (lf 6711328808) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5167996997) (lf 8855401031261475225664) (lf 5167996997) (lf 5167996997)) (node (lf 3293455) (lf 828744804740546580) (lf 3293455) (lf 3293455)) (lf 1053952273028038728)) (node (node (lf 26940786663461) (lf 1080992560946429992) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 8486484170782192386124) (lf 1744981) (lf 1744981)) (node (lf 3473749) (lf 1044926383081701398) (lf 3473749) (lf 3473749)) (lf 702645108646051864)))) (node (node (node (node (lf 1597575) (lf 1008889885857480728) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 864785693166534700) (lf 26941055082509) (lf 26941055082509)) (node (lf 1558295504352788506) (lf 8634040113371674230868) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391845) (lf 828750302701420570) (lf 3391845) (lf 3391845))) (node (node (lf 1187979) (lf 9150666008041444212760) (lf 1187979) (lf 1187979)) (node (lf 34638576050203) (lf 1053952271081603126) (lf 34638576050203) (lf 34638576050203)) (node (lf 130857454854310) (lf 1117024657037197412) (lf 130857454854310) (lf 130857454854310)) (node (lf 981870489734168604) (lf 15570567200) (lf 981870489734168604) (lf 981870489734168604))) (node (node (lf 86871620378758) (lf 8855355975473992138780) (lf 86871620378758) (lf 86871620378758)) (node (lf 118211393167559) (lf 1080980466318344250) (lf 118211393167559) (lf 118211393167559)) (node (lf 974931) (lf 82472767504396) (lf 974931) (lf 974931)) (node (lf 131948911968263) (lf 7305793463174249873470) (lf 131948911968263) (lf 131948911968263))) (node (node (lf 1318945) (lf 1080969471201902632) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 9150666030031676768320) (lf 6375989323) (lf 6375989323)) (node (lf 3277089) (lf 87970862596116) (lf 3277089) (lf 3277089)) (lf 1008923973335646294))) (node (node (node (lf 11074117765) (lf 1080947480969265176) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 8265096202707324796972) (lf 7449468967) (lf 7449468967)) (node (lf 53332690034775) (lf 8855473099850629562452) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408249) (lf 91269800181786) (lf 3408249) (lf 3408249))) (node (node (lf 1140957193) (lf 7822194192156302082076) (lf 1140957193) (lf 1140957193)) (node (lf 175926223028256) (lf 117654455762998) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181262891) (lf 82472499068936) (lf 7181262891) (lf 7181262891)) (node (lf 105562176487464) (lf 15570599972) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 101715631349909) (lf 8486511165991677591580) (lf 101715631349909) (lf 101715631349909)) (node (lf 114912455614661) (lf 126450683117626) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040845503) (lf 7231844329804901122060) (lf 16040845503) (lf 16040845503)) (node (lf 131948912001031) (lf 1044949476047454278) (lf 131948912001031) (lf 131948912001031))) (node (node (lf 123708011454617) (lf 1117004865827602472) (lf 123708011454617) (lf 123708011454617)) (node (lf 62127843418185) (lf 8634058121173113978952) (lf 62127843418185) (lf 62127843418185)) (node (lf 3424567) (lf 107762072190996) (lf 3424567) (lf 3424567)) (lf 1080987064931844192))) (node (node (node (lf 40134926082057) (lf 8855301930079440338968) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416572945) (lf 1053936877919043628) (lf 35737416572945) (lf 35737416572945)) (node (lf 8265145767599913156766) (lf 8634112172065223917654) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 702645114081869848) (lf 111061009776666) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 14026940553) (lf 1053928081825644572) (lf 14026940553) (lf 14026940553)) (node (lf 13356277955) (lf 136347495727158) (lf 13356277955) (lf 13356277955)) (node (lf 630829) (lf 1044925282630533128) (lf 630829) (lf 630829)) (node (lf 94567328563244) (lf 1044931881982099498) (lf 94567328563244) (lf 94567328563244))) (node (node (lf 18143888236557) (lf 963864884028997672) (lf 18143888236557) (lf 18143888236557)) (node (lf 129206509478091) (lf 7896125303430559924288) (lf 129206509478091) (lf 129206509478091)) (node (lf 3227913) (lf 909828289194442764) (lf 3227913) (lf 3227913)) (lf 1080969472745799744)) (node (node (lf 11611185285) (lf 1117012562409111592) (lf 11611185285) (lf 11611185285)) (node (lf 132505178546321) (lf 8265096220299510841420) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293509) (lf 7674539171474529533974) (lf 3293509) (lf 3293509)) (lf 1080990363735162982))) (node (node (node (lf 1400971) (lf 981868288362102808) (lf 1400971) (lf 1400971)) (node (lf 1080969475564863632) (lf 136347495383094) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6913024067) (lf 8855491117547673960538) (lf 6913024067) (lf 6913024067)) (node (lf 1035911486239457304) (lf 96767761055776) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 83418980732527781374738436) (lf 864776897073512476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 117111478853765) (lf 109957874253882) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943791) (lf 114358336749576) (lf 16040943791) (lf 16040943791)) (node (lf 109960223064118) (lf 909831590682116158) (lf 109960223064118) (lf 109960223064118))) (node (node (lf 4228128799) (lf 105557411708968) (lf 4228128799) (lf 4228128799)) (node (lf 44535388872717) (lf 8634058116775067467840) (lf 44535388872717) (lf 44535388872717)) (node (lf 3162391) (lf 6125012668180596998164) (lf 3162391) (lf 3162391)) (lf 1008918475777507404)) (node (node (lf 1333091880732508196) (lf 900814488306368556) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 186922681532436) (lf 8486511192379956658252) (lf 186922681532436) (lf 186922681532436)) (node (lf 3424599) (lf 1044931880639922198) (lf 3424599) (lf 3424599)) (lf 7895909108658213191704)))) (node (node (node (node (lf 1409359877) (lf 1080947480969150488) (lf 1409359877) (lf 1409359877)) (node (lf 792728653582860428) (lf 7822320301741961707564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843419) (lf 8855419056655101018196) (lf 1843419) (lf 1843419)) (node (lf 3162479) (lf 7674566195271317061658) (lf 3162479) (lf 3162479))) (node (node (lf 1695889) (lf 864776894657396764) (lf 1695889) (lf 1695889)) (node (lf 172627285327898) (lf 981896874993221686) (lf 172627285327898) (lf 172627285327898)) (node (lf 136905372803303) (lf 5460866824533992112136) (lf 136905372803303) (lf 136905372803303)) (node (lf 85771235917852) (lf 1044926384021225508) (lf 85771235917852) (lf 85771235917852))) (node (node (lf 1253401) (lf 8855392004271011168284) (lf 1253401) (lf 1253401)) (node (lf 127008023044291) (lf 117654455763002) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121147479) (lf 6493947545257412608012) (lf 8121147479) (lf 8121147479)) (node (lf 136348502523958) (lf 114361960628286) (lf 136348502523958) (lf 136348502523958))) (node (node (lf 53330676293657) (lf 963880277192015912) (lf 53330676293657) (lf 53330676293657)) (node (lf 14027448523) (lf 8633995070778330677320) (lf 14027448523) (lf 14027448523)) (node (lf 3309863) (lf 7305658332095684329492) (lf 3309863) (lf 3309863)) (lf 1117010364392734806))) (node (node (node (lf 13221798021) (lf 918817891968040984) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 9150539918246993887276) (lf 16040468655) (lf 16040468655)) (node (lf 12913153249393756520478) (lf 9150666041026793046100) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3506553) (lf 96767358402586) (lf 3506553) (lf 3506553))) (node (node (lf 2214731785) (lf 8486276978811053899804) (lf 2214731785) (lf 2214731785)) (node (lf 106115691389089) (lf 1117010363385823286) (lf 106115691389089) (lf 106115691389089)) (node (lf 15973834922) (lf 6125012661583527231496) (lf 15973834922) (lf 15973834922)) (node (lf 116557292929064) (lf 96768163708966) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 828746454143238280) (lf 1035913683048103964) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 128107132035269) (lf 1053968763756265530) (lf 128107132035269) (lf 128107132035269)) (node (lf 15973728446) (lf 6272631652368769122316) (lf 15973728446) (lf 15973728446)) (node (lf 900825487650652224) (lf 15570911306) (lf 900825487650652224) (lf 900825487650652224))) (node (node (lf 8265006124671624773784) (lf 1080980466318344232) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 53331750363153) (lf 8634085142770878251080) (lf 53331750363153) (lf 53331750363153)) (node (lf 3440955) (lf 108861583835156) (lf 3440955) (lf 3440955)) (lf 126450683117579))) (node (node (node (lf 110511187435657) (lf 8855337958876459368472) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783085) (lf 9150638997438796218412) (lf 106114751783085) (lf 106114751783085)) (node (lf 193520556818464) (lf 9150639020528540401750) (lf 193520556818464) (lf 193520556818464)) (node (lf 83572212285464) (lf 6493992592248802672672) (lf 83572212285464) (lf 83572212285464))) (node (node (lf 7674638256168252833928) (lf 918820090991296540) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1613893) (lf 1117021358502264886) (lf 1613893) (lf 1613893)) (node (lf 13503521126143398363182) (lf 93467615510536) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 918828891312324652) (lf 15570649130) (lf 918828891312324652) (lf 918828891312324652))) (node (node (lf 1279039888305635340) (lf 1053936877918584872) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8043708269824413548682) (lf 8855355995265201438784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3195149) (lf 7305793435686459179020) (lf 3195149) (lf 3195149)) (lf 918844284475113544)) (node (node (lf 56628540153895) (lf 1080987063388209192) (lf 56628540153895) (lf 56628540153895)) (node (lf 8855378520966094717072) (lf 8855392030659290234956) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3408201) (lf 7305631311597431685142) (lf 3408201) (lf 3408201)) (lf 1080992562758418538))) (node (node (node (lf 81000834017446539126980612) (lf 8486511163792654336024) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416491669) (lf 981890277923356726) (lf 12416491669) (lf 12416491669)) (node (lf 6778806341) (lf 1053965465221365856) (lf 6778806341) (lf 6778806341)) (node (lf 1116976279532273688) (lf 12349341728) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 117108257235077) (lf 9150449837458353291292) (lf 117108257235077) (lf 117108257235077)) (node (lf 918844288368394372) (lf 954875276826345530) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1974385) (lf 15570370568) (lf 1974385) (lf 1974385)) (node (lf 117656804573238) (lf 936856486981271620) (lf 117656804573238) (lf 117656804573238))) (node (node (lf 4228112407) (lf 119852807700520) (lf 4228112407) (lf 4228112407)) (node (lf 114912724082829) (lf 8486511185782886891584) (lf 114912724082829) (lf 114912724082829)) (node (lf 3293463) (lf 7231817312605183361044) (lf 3293463) (lf 3293463)) (lf 1035940071326973963)) (node (node (lf 90067113590792198824411146) (lf 94564711317548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641372183) (lf 1035940071327170636) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440987) (lf 7305793441184017317910) (lf 3440987) (lf 3440987)) (lf 8486204919017992585240)))) (node (node (node (node (lf 2483134469) (lf 774702705502683160) (lf 2483134469) (lf 2483134469)) (node (lf 96768634421388) (lf 8633977040986658373676) (lf 96768634421388) (lf 96768634421388)) (node (lf 1843413) (lf 8634085149367948017748) (lf 1843413) (lf 1843413)) (node (lf 3359091) (lf 6493992588950267789338) (lf 3359091) (lf 3359091))) (node (node (lf 1302663) (lf 85768618180636) (lf 1302663) (lf 1302663)) (node (lf 35738356211743) (lf 1080976068271767606) (lf 35738356211743) (lf 35738356211743)) (node (lf 136355549880550) (lf 5682263782215928414216) (lf 136355549880550) (lf 136355549880550)) (node (lf 1080949679992307723) (lf 96768029491236) (lf 1080949679992307723) (lf 1080949679992307723))) (node (node (lf 18143619751945) (lf 8486466129995403804700) (lf 18143619751945) (lf 18143619751945)) (node (lf 8486466157489772093574) (lf 119853479051322) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7986667575) (lf 7305604284502109274124) (lf 7986667575) (lf 7986667575)) (node (lf 112159514787898) (lf 111063828348996) (lf 112159514787898) (lf 112159514787898))) (node (node (lf 87046201075363972919787536) (lf 954875276826345512) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13893198023) (lf 954873078876897352) (lf 13893198023) (lf 13893198023)) (node (lf 3244331) (lf 93468420816916) (lf 3244331) (lf 3244331)) (lf 1035947767908483083))) (node (node (node (lf 188423) (lf 83569595072536) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 981879283478380588) (lf 12819226791) (lf 12819226791)) (node (lf 15101321431) (lf 1008923970986836054) (lf 15101321431) (lf 15101321431)) (node (lf 3416479) (lf 12349292570) (lf 3416479) (lf 3416479))) (node (node (lf 5436088337) (lf 85765799723036) (lf 5436088337) (lf 5436088337)) (node (lf 106115624272048) (lf 1117012562409111606) (lf 106115624272048) (lf 106115624272048)) (node (lf 876645) (lf 84671522357256) (lf 876645) (lf 876645)) (node (lf 123154362794024) (lf 104464745218086) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 50031738724379) (lf 8855473069064303984668) (lf 50031738724379) (lf 50031738724379)) (node (lf 936859236700815496) (lf 1117021358502264890) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3260675) (lf 91268860657676) (lf 3260675) (lf 3260675)) (node (lf 1008911878707740736) (lf 15973810286) (lf 1008911878707740736) (lf 1008911878707740736))) (node (node (lf 2617548835) (lf 117654455762984) (lf 2617548835) (lf 2617548835)) (node (lf 132505178595529) (lf 1053952271081832520) (lf 132505178595529) (lf 132505178595529)) (node (lf 3375425) (lf 122055723565076) (lf 3375425) (lf 3375425)) (lf 131950455947364))) (node (node (node (lf 900803497552822404) (lf 8486421091800106762264) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132504104607917) (lf 112155286782006) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025113761) (lf 8855446081551400173658) (lf 123710025113761) (lf 123710025113761)) (node (lf 900803497418096664) (lf 6494001599448057430048) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 5570224147) (lf 1008892084880883740) (lf 5570224147) (lf 5570224147)) (node (lf 46734412161093) (lf 981890277923356730) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507192090799) (lf 12349145096) (lf 132507192090799) (lf 132507192090799)) (node (lf 1008900883591462956) (lf 107763951239216) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 88521223348365) (lf 112155286749224) (lf 88521223348365) (lf 88521223348365)) (node (lf 1679437) (lf 8855392024062220468288) (lf 1679437) (lf 1679437)) (node (lf 3162383) (lf 1044943974596919308) (lf 3162383) (lf 3162383)) (lf 981894678989979720)) (node (node (lf 88859811084653856798556166) (lf 131948912345128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 8634040108973627719756) (lf 5839167571) (lf 5839167571)) (node (lf 3178833) (lf 90170020102166) (lf 3178833) (lf 3178833)) (lf 1117024658312331376))) (node (node (node (lf 112711552835717) (lf 1053925882802765848) (lf 112711552835717) (lf 112711552835717)) (node (lf 1396180759832092710) (lf 1080969471201902646) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 13208400242012121219142) (lf 8855491120846208843872) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 85770967105564) (lf 7305793446681575456800) (lf 85770967105564) (lf 85770967105564))) (node (node (lf 954848893111279748) (lf 900805694092541980) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 47834058006599) (lf 1035940071326974010) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192074417) (lf 6124985642184786214924) (lf 132507192074417) (lf 132507192074417)) (node (lf 123154631229494) (lf 127556637884486) (lf 123154631229494) (lf 123154631229494))) (node (node (lf 10805829783) (lf 131948912001064) (lf 10805829783) (lf 10805829783)) (node (lf 14027432077) (lf 1035933474257403968) (lf 14027432077) (lf 14027432077)) (node (lf 3522841) (lf 6051252713483388846100) (lf 3522841) (lf 3522841)) (lf 963886877550231636)) (node (node (lf 1053937981860438154) (lf 1008900880973905964) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14899929238) (lf 8634112166567665778764) (lf 14899929238) (lf 14899929238)) (node (lf 3342687) (lf 1044943975268007958) (lf 3342687) (lf 3342687)) (lf 83566507917336))))))
set_option maxRecDepth 524288 in
private def p23764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2c2864fc5878a143212ac22104aa07e27e1c429010d17c62f8861e8ab705ac2ad858f03360aa41534fc180e615642b680ec9f6305ac0a680171f99393e16782f68c831524289463f859e0be231ec1b30c77108c0dd463381a606d2315c421037118a615382430c4f10fc298412d819604b401380588c37088c0f380b3003e083c30d462581a60f5230ec28f1c9d186e0318fc08c2f018c7d84543871a150a0fbc06703ed15ae06d856a8c2b018c7ef461182da3fb22a9c16d0aa518260318fc2861308a47e24051807a0142029c03d00a5077602081dc80ef018c03b41f980ce07e20a0c0650281010e021830880e7018c039434d80d20d32183c043060d077e02081de821b00fc086410b807e042a084c03f021101d603180748bdf18cc2f745d98c6617622d7c6330b5d15ee319857a8b0f18fc2c3453d8c5614f22b6c62b0ad9157e31d855e8a7318ec29c45c98c76185a2e3c5c90b8d16ee2e485ba8aff17242bf46078c12181a2fcc6090bf117c630485f08bd318242f445ff8c3a18522a0c6410a8117f632086108b7b16f42ff44758bfa11d230cc5fd0c35163e30c858e8a7718f429d45918c7a1642289c6290a25187e31385128c1b189428945418c3e144a23ac60d08e9001e2a080068a7f14fc003453d8a7a001a29dc53b000d14e629c80069f9b02dc01e8fcc9ffb00f40b580b9023e07ac00b814d1f993fee11d84db04053fe6061802500b13dbe0378f6e9eb3034c7ac435780e20d5a045c06b0115021e035808686b301c41ac41e38092078a0f2c04903c9080e037820283ff01bc0ff41fd80de07f2100c06f04010c6e025831a821f011c0874115808e045202dc04500b501860228060810b01ac042408380d6020a044c06b0111044e02381128223011c088405d808a01720a1c06d0285051e0368146863b012c18e431f80960c7a18cc04b06313fde0948fce9ebf0b4c7af4f5580523d527fac58d03353fce023817f0256043a7e6cfcd00a13fc60bf8047024e043a7e5c0b91f950c8602583209fdf136c29b4f6580523d927f6c0d9023204227f5c31308011596022802900b902362b2808c9fd303547e3c39b01553ec67e380768a8700f403485431f610d6e038835a9fcf09840554fb9811a3ee4085400584f600127f2c09704d93f0e00a80769f630e1401e82cd06520c2202ac0550119158e2ef83b880ab158c2a780548ad315a4046455f8abe0232310c63f0c42144a2cbc50304d915de01e81e9003201422a9c11d016e07ac1118005807a154c2fe859703ba00140018fb08aa700f42a985771f8516062b985808ac3001c04685610a75168e2fe85a28b9b18ac2e64fe389fe09b27e3cfc7011915ae00b803d016e0534029856b01d93f867e982b29f9b3f340cd4fdf807a02bc03980531fbb153c2ac41f7851e07da7edc3e3085e10320f0c04903c13f66631834b17ed3f5e12482b28b6b18fc2da4fd584ee08722aec5a30bfa15727e4c06b018e08547e44fd38c62170a2cdc61d0b353f461f08fa28a8f151c2f441e1846607822fac63f0be916fe2b9859e8b6716cc32085be8c6318cc31845678ace02322f1c63f0bc53ea60628fa88ad715ac31e854c9f9f011c0c4810e8b3b07e404685610b39165631585949f9b16342a7c62b0a9d3f2e02081eb1f953eee32085b284ab16747dd82549ec3009c7b04fcb802e01422abc63d0aad16962d282549f9300bc0414fc580ce01040e18fc503f2164c31e859c9f8f157c31d85548bab02cc10782548a87175404685430ad13f160e181de9f87014400081089f8301cc7dfc2531f7b155c7ddc63d0b4d3ede7db808c8ae718ac2b94fb98ae618ac2b14fb78aca15d40844fa980d6057c7d4456f8c7615ba7dac04903c1160e30c858280b3011402c45d18c7617422b0c63d0ac1051603681449f67024c1324fb1821201447d7c56f0c76152a7d6c0ed0b163eae31e856a8b4b02342d2863b0abd3ea601680829f4f012411f81e080bf011402f414980da05222d8c4e10a6515262a485b09f4b126c2944fa387d614962f485250a8f151c31b4fa18326115a2dfc5bf055d3e7e28a85229f3b04fc0aa4f9b81e604d27becf7d0b65151631885450b860ab27ccc51b06020fe27cbc6070a8e17141574f9584a229427c9c2af05023e462df85ab8c8216aa7c7c49d0a093e362f1863f0c053e2e18b82d49f13040c1404f8783ae09fa7c2c3c90a113e0e2c485e58c6617927c0c0d3058915f62a3857c9eff17e430485b88be719042f94f7d8c8218b27bdc4970a513de624e85289eef15142d782808c47103428985f70c66188a7bac3f91ee717842f6c6410bd9096e131825b01553dc628f810307f53dbe11d81fc9edb148c7b5c45507bb18c4319860487a70f4c04b83dc9ed30f7c1f44f679ab2083c76f4f65808a033402c4f5185a63d421aec071073e0b4c1ae4f63812e029c0da4f5b88023d6a7b0c045019604b402d45758c3215d27afc04b073e0c627aec3a901553d6e0c1844e837b024404f81b8836f06f404981b69eb3117c7abc39b07b53d5602280cd00b93d4e022833900b93d46038839f06ad3d3e0c1845d03693d3603882d106e60e5c1ab460f8c7e183a1e6c34b081d0ef61de83cd01553d2e28b85249e9314642924f4785360a427a2c42f07c6102a7a1c1d703dd3d061d783b517e9) (q (ReplayFast.packedGroup 6 0x12ec39646918136023c373826903ea1a1e69687da8d031a04352829b208e1a1a2d7c0990e3e0452145c7a70df60a6c296828b0e7909ae1b5871b0132043c08a85af053235d47bb86bd04d604fc38f86910fae3412135c099022a0a6404d808f00d601bc036901b0e4e09ac0dc8e371c66348c70c820905561b4a393c0990532043c376c09b011e09a468a46bd9eee1c6c04c836b0b5e35d414c810f0dda1f5c68a829901320454037806d0e3e14cc69684ff0d7a1b3c38686fb03ea04fc71a46bd8136026408a82990b62079438f806f0e4e0a3c09f86bd1b3e1e8268ac2bf02560b0a3a6c1d71c611bfe035806f00da345470581531ae11bb67bb871b013204541b585af1aea0a64047871f203634b434881b90dfe04fc376829b0e9a130c36946ed80de01b436786ed0e1a06540fa8e0a9eef01ac037821b1dde354c04c81150e360dac2d78d7505321c7c299869109fe04fc0368e509e2b086c04d808f04d93bbe3968eb180de01c425d4d758d020a6c3438d750cfa354c3508d87898a1a5a6bacd751b0d367e0eb8eb09b0f13243504d75898634b434d4d5380d601bc12f821a8f4704fc3d1471f80e201b483c46e18dba105c37045af8b5e04046a5871e9a5b01c403790108e3f01c4035806f0e3e1b3c10d825f0e2a12ec25e870c8faf04a47f882c08e5b1cb426284bf0fad1cb63de84bd0f8116be2d786ed00d601bc38f86cf0436091415685c30b6f18c429345af86d61c6c080806b00de14642db8687050216b42d785b50b863d1c15682450416086c33e45b78132026c153836b0e36043c047806b0b6e1a4420b81b90de604a483d806d1c751bce035806d0e5a35d2348c6f30d2116de28c8475820216da003c475000d1c9e6a987269a0b01ac037828f1a8205446cf472d9a0a361c0a88d2c8d231c6c1b586910df61464080809b013201ac153873d05361cb41408d0505263b562da85ac9aeb35d47084d539fe641d2393c06b00da1c9c6be4d4b8a320a0429187418a9218e239ccf55058916de09f82931eee16da393ce1902a6348a392c5e90c6e3d2238fc4cd0e0d1bce7f88099021e04a41b581150df61a44393873c8c3b00540298fdd0c110dae38d8099021e0404392836b0c3a0264087809b00d601b415381a50e3d187630e81a505811876038806b00de01b40798167085210740c784bb0de61cb439c873d0c3a1d32379c07100de01b437986fb0e1a18761a58ed50c3a3c5237fc74105361bfa396c51905363e4a392c06b00da04ac094816686d70264087871b013601c40358725034a3fcc15384290a5a1df438c87530536352c1b58eee8e4b0264087806b00da1c7e07981668e371c6c3428099021e03cc38d868500d601b40b38ff30852107438f872500e201bc25d872d06963c0a690c153029a348238dc71b20fa01ac0368e3f1aa6053c73b507d8e363fc483a507789b6142283ac06b00da41d238dc099021e04a4095811501360a14153871b20fa065483b4d759aea054c68d4d05829a053c682507d80d641f46c7907f82a234d283ec06d1c3141e622284148e4f01ac83c907b05361c9a83dcd4b029e39ca393d01b0e4e065473b507980da383c71d8195053641de80d8726a0eb36a471f81511aa541ce4d9899f05c22652838c0d507b14076167901ca0df034415d8264a0db07a40df81caa0d70604055506981a2419e0c180aaa0cb3be41958f04a0c70e9c18f5061846208440fe505f8052016a79fcf3f1d9611f4799505d808e012c201505b874e14c282cc235054d415e037823b0155415621f83fea0a714ec2a64fb9807e3ee203dc25d00f6086a828c3a5063d0bf61cf82fc84df1f2422a4087818e021a133c26f012a099a827c161058141361ef83eaa097047c67142fd85a60c6a179c2f3001a0bf2824c2890a59411e142852c9fcf0a1413c4fd38bca16da7ddc3dd0a451f3631785228f93180c30285e30c620fac28785228f6f09647f3479f89d202aa3c2c5170a461dde7e982ae8e57097c14282c4852b0a543db45fb84be0b0a14ac06500d2132c25f84c50eee1f243e6841b084a136c3cf87850a66103c2fd85bb052916167dd8584852b01940338299052a1caa822c25f0a11410e0328063208306540ab503f9fb640f681b85f6a077063c16050398b6e40de318852287a30e6c1e880aaa06b0e8c27a440f87c2103a1c8c0690722157a306c06b018a02aa2c5c4810bfe18320cdc19b0b1601ca2e9c0310109155e2ab85d29f8f060c0698fc6a063007401f80b120621844819c56f0aa940c60a98072a05f3b84816c3271dbd40ae11a82b50b2d40a621e81449ea703340158f52a04f05dc13d8108a04b02d4010836f00ed408e10381c104a94086280826ca03f139c298459781aa165a80ec3310635406e21f85348317062c0875019810a109407f50179f220ab280ac4ed0a61404e0668130a023136c25c4131804e04c2807c23709fe09a2806c4210109402e05483d4a01306341534fe9846a06347f44fc3804a03347e482151f853d760c68f5c860f0b1c183500789ba02aa2c5c5570b153f3600a814f1f993d761218f5c8aeb0e6418c453f8aea14fa802c39907a9400e064816506fe02122b1c55f0ac540062dd8512826304c402c4fad9f5a06722c0c10b0b0205027ffcfc301053fb615382430a61010e16380429fbf) (ReplayFast.packedGroup 6 0x14d439887730a5214c4050809103d63f8c7744773808e012c20182b50d721cde0f58ee88e6314a429880470096100c0228cf10d2e126c35c879303ae1bda396c0a301220f6c79c4729823232b2393c727023a047c6b347279b0a046c6ea471f8146024420d83d48e2b1bac0eb86af8d7e065c357470d83ce336a375c6fd032e1baa383c7610cbe065c39b46ff8096012427084928de7075c33746ed884e10a417a46e98142024481045dd8bba332a373c21104c91b9632886b902061a9a371c6ef03ae1d922f8c51b0be23e62370c5ed0c011a5e05180910d2d1b760b981751f25030e7c882ae80b70094061805a8b9b17342ed4619874e0c6a2eece7103d639a226ac34d09aa18642ee4127824e0442086c177021916060b980dd029a04642c046db8186017236bc7770a4d1b4626084bf17f517e628b85191569143e28784b5096e0d1c0f9840b1efe0a422dcc5b90bf21032367c4230289188e09f86228d9b119c2368bf68d93138429846c3804e017a040c0810435022e018808a8d0b07bc29681f51aa6127c04d8fb503ea354c0f786850e2a1b2435687ce8d0b1a1426286c28d0b1a1426287b88d0b026c7da81ef0d0a1ab60eb8ebc8d5307d46a98731098a1ca2343c1af05811a06073904c83eb07d434086e70d0e13243ef468783ea1a0437384c30d0d1a6e0b58fcc8d2f13f41ed468183de14b233ec1af0589194e26885368c3f0b942d7c61f0bd20fa2255c34b1e8911fe232847e83eb07d426484c3099a1f0469687bc83eb07bc367867d0db614640fa426b9b0a35cc0a78d0283eb01c403785230c5e1a0436b81f50c4212ec37284ab095a3b420fac3e108361b720f7c12b050e09ac0fa81ef0b5e1b3c34d85190ca61b6c33ec4250d2d194e33e85250ca601c403680e707d60f8436e86e1082a064c21686a18f92115a34dc4290d2f3ac436b84c10dc91a0626586e28ca70a1432945af88ea1a042d78685898a1c1a2d7c4750d02026c7da82bb056a16bc035806f043a09dc1b58d868d03026c7da8d530e2a354c15a82bb0d0201ac03681670d420dae37f86f3051e0daa23ac06b00de086a0f7c1f50da21a5c095828704d61ba42d786850a32026c035806f00da3ed435685230c6a166c23a81c70436091415a82bb03de1bcc1b5827b0dda05340a88d0c8d2f07d4368868180d601bc7ea45af88ea09dc035806f00da059c15d821a83eb07d426687288acf135c30c8566851735fc0a78cfc83eb07d4095872701363ed4102808f001601bc03681d1099a1b0c34b87070b5e0a1402c828b0f3a04fc34045af80de01b470e8773056e1c7a145c099011e106420b86cd036a1bfa0fac12b0e4e026c7da8205011e01c4035800b00de07d414582b520de1a6c25c81d1201e16bc1478d55041a3a9a2d7c2050016074404d8fb500d601b42d786a90e0e072471245af8e1a08342d78e208e1b342c689827b1a351a6e386869b0e5a0dac36684250ef10dae035806d06d61bca145c20500161e643be81d105151e6639381f500e201bc25d872d8e5a106c3bcc4cf0ef11e2e08180e71ad51df6035806d041a081c68b46ff80de1bfc3be814f02a2360a3bec6ff00d601bc680814d1a511dce035806f1a6e053c72a474d827e1d3239ed03905211cb63d1869a8e4f133c21484cd0ee51c7e74c8ddd04f63a4a38dc34b08151bee2178e028ddb358c67d814f1ac91a9614c901a8d23147c7c4426b82560264047873504d61a44352813f0f4e105c20c87b50f161b341428679036a039c0c98d8e8da7147c08180e707f63dcc1f546cd80160a1407f46918d9a01ac037806d0d221b9c10d82bb04ee059a366c4750dce10a4267877c8d7b0f841f5428b80d601bc0368d111c3a082470f426b84d61a9438c809d0136023c035806f00da3ed414586e70852108c6a9821b0efa1ed43ef83d9056a0ecc7218e2d04f6373a23ac06b00de0872145c6cd08ea1a4403685af05151a46102800b03a10a2e102800b050a0744348426b801609ac10281d1051609ac14286918d9a023c035800b00de01b433c805908ea34447108dc51c3a32d410482b5056e04747064681997207a4713428b84d61c6404d806d05163ed436685af08eb07243e2428b850a0a2a135c6e704d60a1423a45af9c3609ec6e244758dce1c6404d808f00d6002c037806d0cf20a2c10b82bb00b23ed436684751c1232dc08e8dc688eb09ec65481e91b890a2e04d8fb50532052c38c806b00da09dc14582bb06d71a0413d8d631b86054c685428b8d9a023c00580590cf2026403682c3036a406c3cc81031b8e32a40f58dc884d7023c035800b00de01b4142867904360ad415d8dcd00b2384408e8cbc82570264087812b050a026438d836b04d60a2c08a871f0a5a1a9438c87a7027e0a4c2dc85f908ea143c28e840d0fa610b429884eb09c21f6c25e87de88eb1c6c145836b04d6026408a852d0d4a1c6438f84750f4d04ae145826b06d61c6c04c810f022a026c15385af02560a2435245af8a5a1a94036871f0f4e04fc71d412b825604a4379428b84d61c6c04c810f051641242d7468180d601b47048d6f02a6344a2d7c71905361d4a145c09904d6043c823871b0e320a642d7828b06d61a0409f809b00de01b468a86bd0da616c40f287d30d9a1a440eb8e268da7026408782990dda1af6038806f1aa6))) (q (ReplayFast.packedGroup 6 0x3fa325c393007605e41fb864b000302e40f582230abe3ee42a5800100a115de02587d3193e36da2a8c04b0f963bf41948f048723067c3a442ab864e3c9a0ffc42d20ba011c0228cc919de32bc22983f70f1d067e1948f3a80d30c8c0348ca9196a067c194832719723c9422d8f20833f01a46548cb5033e012c1918f2d065632e478d419f80963ccc65a8047009637f4654806919aa117c743811d016e01247618efd03fe067c2bb8cbc833f011c0258dfd08be3a1c0b6811d016e012476180a30142027c01d800f0a9615442c7819d033e052c15485971dc2088c1558f130a5e10f48148f351c9a0e440a78f2b1aba0ddc1ab4cf183e63d1a66ac04b1e6132f613b8eaa800b05dc0024cb5995201a40258045196a33a4022832319de0c946728cb9801e00241f88cb788420bd22d3c5910b4d32d6654845b0ee532ce007800906f60fc417a4cad814202441364ca9995207fc0258049195a1eac24a84e109d61ebc25e87ac995b0c04181878e99430c9c1948323014602440248f271e423b041ed8503194240b2654c1ff00d23264025804519d23bf464dc27719363aaa64cc04b00923b0a034c04b1b6e37043e98327064632640348c9e994307ac35f4c9f865236ea64dc1e90d7d32663e983291b7e116c6dd479d829e1e7264bc5230fbf150431647d3808a32923e0c18f026909be25f87ac83ff011422881ff194a114413781ff0f8207fc3e5c04519bd1f060228277199909be0ff826f0e911c363868cd48963002421480fe84df028c048832303fe12c41ed85030e2a03ec3e08049008a334c66c81e704dd1d4635181950ea11f0619180a3012210941ea44b18e2a011467741ff8e2a12c40ff44d5845a00120ffc1ff0f821c5419180fb0146024402484d507b63b1c13b8ead03d21b2a26ac4d503fe1f0438a80fb0f951f3e79086971e511f2e02482770d961f2c0f481ed1d8e140c75b47cb9d2a3ab40f585031d3d135626a804b1e6513561938f270646028c04887150b4a3cea0ffc7150646028c04881ff09aa0c9c6de8db10b4b0dec1ea44d583fe012c6dc41ff8e2a0c8c07d80a30122012c0ff8db507b601240258d971b6a140c6d181eb0d9612c67b5852683ff1c5419183271b7601a6051809107aa0f6c281869700920dec6ca8db31b4202e40f5806906ea36b2034c0491b2a11f41178395008e35a4051809107aa0d7c1ed84f70142027c01d8069059a135425484b11b3a07fc10285a50e3e05cc21481451aed1f0638a8323014602440258efd1e0a0c9c1ea837b1df11ef618187968f73003c00482f884df1b2c13786b68f3b018c00a80750ab215542a785730abe01440ea81088f271e4c70a81511a611e4e0a9814d1a3d1c5618180a3013e1e4c3ce844f06461c54025832b1e361e9e20d800f00120bda3d1c11d1ad51e8602580471bae046c6c5479986a612d23c9c7150efb01140258ce88e93011467b4715864a0ca4022871519c91cb604f842902891c56007800906460be4051809f0f3a0c0c2b3c419089d041e024804519a600ec67c8107045e159a375c6e31942325c0a78c9e8dc71b8c64d815119651b8e0a9814d19311abe82980528cbb097c16241db83b61ada07dc64701f504160f481eb0e5a0aec74f40fb81f6412408283ab0142027c048804b008e01140dd865d0ca21a9c35886c50d5e0d0c24e8dd91d1a09b4363827b1cde13ec73e852f1d21197604f9049012206ec37580fb008e14b4294865d0cbe1c1c3628dd90dc6046c13b8d8e8cbb02840488047093a126c136865d0d8a07ac6f6811d1cdd197604880a104da012432e86f30efa19d2375c0fb2092028404f809100920114669852d0a520a1c0dd8cc90e0e127424d826d19b21bcc38a87490d5d03ee82481050a5a0a1c04f809103760c8c0258049008e011400780090f3232bc6748cd319920c94672879302321bac652810305f203ec181868d0e7606543c747998096012419487991d861e4e3c98f7b0de51e76025804519ea0ca479847998096011c1948dfd023a3a1a3c9c669076a19d23bec2511d6d1b8e050809103d207ac74f86e304d91de639d82510f291b8e7bd8f790dc51d263e582510e910416296828902091cc60f381e919b1041e025804519f211f467441058c8e041439880490ef2041c7638ecb0cd2197404f80910376012473381950c9a194405180a10b2e3adc12886751ef210a41ea41078ca2028404886f303d63dec1368eeb020e3b9a3bcc655009601240238045195e33bc669827b0de6338c083852f09251cc604f8647012206ec2968047008a1b143988caf19de332408c86af0dd6329413d827719c61cb40f38cd9205633da398c09f012206ec36280470e620474357811f03d235ac13b872c8e631b1402580471bb2046c6c782770e5a07a420086e48e5b011c0228ddf199a047472d46c58092011c0228cd31bca04747334647850e14b2181c04b008e10020edc78303ae1bd2083c0a301223dec24d83da820b14b4143804b1e62012476480471c063ce43988773014200ec3bc86470d4e041c082872d0a6214a4374849b066e3ba43628f25044602e40ed83050606006c2b0472d80963cc4398872d1ef61ac418086c48ef307ac79e85971dd11bf637e87ab03ae1afa379c6510de619523b9c04519e91cc60248ec9008e012c20186b90a5a) (q (ReplayFast.packedGroup 6 0xdec650403b8646028c048810907aa0d7c002806300d2046c19480490076149c31b860702b60aac76582f506e63cdc6b0838d059a01d422c415b81460244191810907b613dc03480630236001419483270092140c0ad902d1d821f3c7e58223072a11f42a585c909ad056e19180a301221694084c303000a018c19483271e420c8c051809f02120fdc79c87a7089d042603480630236001419480e1008e01143c786650a4e04d431b818f0c0e1162083c43f08050196144879680c701a400280e1008e01140848063026a019417f808d86061992032c109008a01a4070804700c604d43218cc90092334c07880050646019413d8ce3020e023467b4107808a01a40708047026a3324002832319de0c9438a8ce50e5a19a2046c16d0092011466980d90146024401d902b19b2088c05e808d1f72163c1fb877302b60f6c34b84f7020d056e04f804508a206740a5814d205232fa032c64302da01140248cd301b20c8c0508091007618442b880651f6e02fc05880bd19de327466c837319ca0b1c011853b19ee335c281821304d10196024804519a6088c116822f19b2338c67c82b50dd207fc1c84063800a0c8c02281d919de0c94672872d01e200140ec806901b204240228cef070e0ddc050809f00c60a9c6714063808a027c04883770372018c0248cd3007608b413d81771f6e0edc1d882d90edd018e0318065193a056c65f437780920114669803b05760adc66c8ce30446030413d81770c923eda0ecc10901e20014034832306ee156414281d88ab30014048806902120ddc19180a30f3910d630385c486ef036404f8091008a0024228845f20ba33d40bc839307ee03bc3328579034e16f43468435080e051465f815108123274676837701090426022800500d20c8c08b811919920424672832519de11840ecc0a3013e02442bb83d48213011403481191992045c191809f0122003c00481090dda06d2084c3230e5901d600e806301b205b403a80b10ab215542b9853d0abe076408445518ae6042a078c04501e2337a1b9c0a301220df439683d481e3154400283271df20c8c007800906f60bda077c17907ee042a002c04b1dfa03bc3be804b0ab63b84002806901e21df217ac00f00120dcc7a6841905e903c639d80d90236005c1918c991f9615347d587b907ce03c2002c0ef0efa012c35f855b0f420adc02583230146027c048846107aa10a40da8117205e02e40258049008e37f47618f1303d6088c00247a18646028c04884610f3b0b641ea47839e3a0cac797455b8096156c79982bb0142165c191804b001e002417b86bf9e360cac796455b85760b6226ac17709a90b6604f8091085218aa077c77d00d2012c02482d91cea398c2ad8e6d01de1e0c3ce82151cb207a40488009010a012c19180a30d6a108c1ea86bf075a3a123cec04b06fe0e043ce4783812200247ff40ef809603843d080171a6202bc3c180ef0ab201cc102804b008e375c0248e63014202441328285056a195413d8e7a81df1e0c02580471bae03640248e6301c21e8400b83230ada15cc077902707ce39ec74487b920561e7673f832b1d091e0e025809f0296050c3c9455b80d21df416c804b01c2012473181eb0f42011402381350ca10b6616c87150efa156c034811f016e005c39d80d902da3eb238ac4510e291cee02580471bf90b6616c804b1e59191621382f48ab70b64034809f0096052c0a6855b0286392a2adc06902961df4195855b02a6012c6ae80910012021404f841b0289156e0a6814b0096024400487931c8a0e0404242d98efa01a408f80b7002e0c8c051809f0122012c39d83d507b60d7c64c8783084a10a420d837b028a1e4c322868b0ab60b643ce855900ea357c2818d4503d619ea3cec11f016e005c02580470076153c0288fcb0f3a37fc2818dea8f3b15cc06c861103a614f22adc0a1013e012c0238d571bee391403a80d90ab615647878573204d1e0e051809106460dfc1ea47498846193239dc77d00d2047c0708047008a108c39d81350c991cee034873b02a6012c6ae473b82960244004900c8e2b114c38a407582a601d229dc067038614ea03ac0b100e91cb60078009083e32da38fc4eb092915de21481b48963083c03b438f8b7a15e20ffc4ff1959076e2a3852680d301a40ff8323009601146d48cdf1dfa32cc1938ef880d307fc034842d20ba0c8c0518091009601240078009071e105c2108423083e0f5c17a84b101fe0a242bb871f0d92076c3c183011d851c7e034842d20ba0e3c20b8421083e108c191800f00120bd425880ff051215dc13b8049008a0f7c1f585e90c6e3d2c3bd86cb05be339476081e91d5115de3bf878d0f2e1bdc3b683e11e920b7c2a383e8871f07fc19180a301220f541bd838f0963012c0228ca51b6e0c9c6d7438f864607fc051809107aa1c7c396837506fe10a4212837b06be0eac034842d20ba011c02287cb0962045c1448285071e15dc1fb8caf064e37e22bbc78f0efe1a343cb873b0f92065422c438f809601240238045007633a46fe8ec31d0e35747958e4d02f202dc1c780dd0f3907fe034842d009615442bb87490f9607fc3be8c991e5a3a1c2298c9a83ff10b43a487cb085a4174024804703fe0ca47638e0104ee0fdc75681e90d711f2e04f809102c204bc0da47498012118c211841f025e) (ReplayFast.packedGroup 6 0x33da1cbc39707a9139626c84e5040539360c081669c97140c3744e478122028c1ea4ca39d5e33dc0f48eca8e53087410f825904051c9e3938cc70e52328a722c4d9096d30760388c1c9a8f39147668d47041a3a7a722ce45040e083c6a04e459a72082474d4265812202841324e37815238da721c23103f9355e0498d569c7702947d94e37812e099267ac18502911cde67a87371d9133b67628ced03d63b8a60ec2d100251e8e7168d8f0f4632924d8c9b103ae307271ac0d9021538ce12f821e9c5b38b4657811f1bb138b608c811b1991389e7408ec119ca3b7c6d78ffd1c8d389612f82190586388611d82029b6f337c76c81eb1d7530f66db8c3d18311b4e369835a9c37143470d85069c3f005c0294e1d859e004a70dc39d07a938561cd83d49c233acc1fb8de09c1b00143584001808200022a1c19708fb0eb422c422f851a09e20bacf051e063aec7788efd19be3c3471f822f08fa05d42a14e0b99c23b6c0f58ebc96270f7c5894e038292059a6ffc23704d937de004800f008a012c17d833e9bd70024007804500960bec1a04ddd86160d0a6ebc40103160ff26e7c4a71e151b5600286d49b9b0b3c18e4dc987960d0a61dc3e107be30ea4ddc3df1375371e0818df29b8b0a6430c4dbf887e1b226decf671d5136e6220853694570f845154db787c20f8c6094d3785ae0d021aecd3706b936d612d82c49b6700dc0e84db1874a113a6d6ca310986309a6d1ca53098632326d0c4e10d92141c7f485049b3f10a454e4a57899a12fc52b4d9d889614c26cbc3cf0a15361e26684bf1469361625f8c1e9b0711943104d75823637b252aca55097a130c25f8a509ae715fc30544d388da14742698d7183ae12026b5c42914490c3e225830f080535a618784f48bcb17942064c9981c20fba512cc991449359e5538867020630322f7c3e3085e17bc7ed4d6583ae3ada6b1c2df1e423c7c1b28d589abf09047da4d5d8a2e40fa6abc0a707a935562688d1a9a8b134414c85329a6f0e841ad45e58bee17940584d3187c610bc7b84d2985be3da229cc5390b960b9a691c3130919347e21685349a3710b42984d17885a1b22206c3e1081934563ef8f9e9a1b0924156465f800a197a1d1c35b07420e8c2984d0b812e113a682c42f18b11df6054809704d10d761ae835b0efa1012681c0a9089d340668084c1098628a2680ca57099e301a67ec1a9058533ee248848f074f0e9c18c46698cd2148a2f7c5f70bde3dc252aca55099213145274a559916133452a4cf99272133445c4cd5805a031c0414cbd809e049265cc4bf098622d2654c4bf195132de60d84cd145d32d626084bf17a128ae1f18a2a987b0f7c61e4cb385c60fa2654c4c3141d17f62fe862c99430c4c1fe4c9f878a12642824c9b878a3e3a64cc4bf1931289664d84cd0996289264dca4f099e2fe264cc4c30982288a602c02f01091f5626084bf16a51f4e26084bf17d91f3e26084bf17f91f2e06480848f7f130425f89088da70e5c369435985a60e7c1ac47bb9e2e3c4c1928f108f730f841ef8c388f4f06540c888748c23184447747a1832a1fe23cecfbb08ad1e3e14d86188f0700143b5477d814e043a3b9c23104051d667f085228e931edc284473b88da145464b472d81a60f6a38ac1d705051bb606085628dd3419466f4601897e2dd22f9c5f30c011b6e0738fd08da70e8c28446d1822a04e235fc4c516551a5e050820287bb0f74293466987ba1162324c2e31ed119160ca86198eee3d2230ac4bd191d18460c9884a8c13001434445c9800a1d620aac19502a9169628b90368b2708e41014591832a2e3a2bcc4bd097e24ea2bbc4bd097e30a2229cd8f1b76114c6df4571992a1314646456b8ad612f425f87be8ad71eec26287d48a8702ec2a142138756084a258c01f096114ee020853a85570aac799455b803241b22acc3df0da508ae08f8fb083ef08ac0fb4547823e15aa26bc0150c29049e0bf8126896700fc30843b7815e1822012c0250db50ec60169002872b08e40fe4391876611521c6c5471e9508ce11981e486ef3ebc0294373874608f425984f486a311141fe42ff85ea0bfc26384c517f10bfe17a8c8b0996301217ac4bd0da10426084907f1c310b36440886305ca21aa109c3290f0507fe066826c833f33dc0cf8f3283bb0b94171899283b30b3c2ba41cd890e18620cdc3510969056e068863c81e306fc0ee81cd00d316442c9403b80c2017c04b800d063100160518091008e0c8c002803b01e20c9c1948df91c02169401d800500d20c8c02380f1064e37e402283291c020dcc68780e102b604d46ec8153023e1d220adc0f1008e0ca42308e0081e3011c0228cae81630f841f440758c061162032c16d017a3ee2031c1530162066a01dc0050646018c1938329007601943968f2080cb00ec03480630236001402280e1008e019409a807508b603c2084c153029a348a078c323000a0c9c3968f2480eb10b41fb905d0cc90196230803b80d2018c08d800501e200ec03a842d07ee4174032866480eb001401d832300c60c9c034811b065203c40708047008a03ec33b813500ea3c8408480491d8e0aec77381eb0d95042604f8091001e00240dc82d90c8901d607d8323064e028c04883d500920b641bd82b71d823c4413d871680770c8c00280630146024408483d50076)))) (q (q (ReplayFast.packedGroup 6 0x9062448240888311047ffc4f10a61387616082bf075214ca4cdc04b1c3907760ee899b134d3ff611f9008933741cc0ee82df133507760ee9072811303140444fe39fda14d2094cf2b02523fdc667810e9fc30cd48024055845a07a402a4fdd812a0a9a754c08f013206e272fc3990805395e14281af0cb900b6062802d0109394e0db8e7686a70d4c8084cc5892e3aa2660ccc11ca633140f48e5e9ca707b40f38cc29983395c66081eb1ca53f56014805e9f9b06342d84ef389b614ca769c29b032218626a4c25f0a19137e26f90068a4b147c2924d4383221b5a69dc527024215f431b428f9de63b4c1478e40841301c41d09066840f08246a48d3b040e350a5f5cbeb0996319a7e5c25f057d33a6193832b19d13d5e06a8f569f8b337c73b4fbb87be0b941f44ecf84f200b40b290189d430e240bd855e9d3b090c835420984123b3c1068ea08413083c1048e9c9c9b061472646e784621b9a6ffc4ff1bfd010e1c3832500853ebe1678fae9f730f5c21083da9f6f0cd42ba4307864a0c1a7d9c50107b5015605d8054869b062408a42c9870a0b241a646ed801a0e9a27dc4fb0dd90cee19d80608613079c10383089f5f0cc40e64327864e33941948f20864f0c941938cee9a3321744848be517a22d4c7598afc8bfb3e7c2fe8fae84d734641354fb183da3aba7d7c46509053eb6220901e8c3b02bc30e4fab89b2123a751cea31d7a07a46704f99846608e47224da788c21892209c187082605124c5c0c906fe385216ac89d1b4d00e6139827105aa00e4009489d913a065c0c98896913b262c0c8889c9b4f203c40181950fc1329e6d38ca703d6366a505c4cd141528562658a149efb0ca41928ce69ce70ecc22c4e0787c2039c1f54d799e923df47a34109821235e26f8c4610a1935fe04d8099054e16c26b6ce73023a37c2145c28b1ad934966928e0702a235fa31dc06b00da059c04c808f051218ea7c9cdc90371341e0a88d268f271e4c6834f8f813602640fa82a69f1308747c1c0c701093dfe22285309eef032c82f4f759aa607d22e8c18d20ad172e2e885ca86fb0df42e94f73898a3dae2638bda9ecf112c80f4f3d891e125418984a69ae314746b84eb9848208cc2834e9789d612da744c18d089d216e7d384948cd721d4335826f099a132c25f84c5103a216c43c887b09d6360478986c90b620d3c0c690570f6e3e12709c32b1dbd0ea61d48e889c1f13ac2984ccf889a14d2386c3a9074212d22d3c5a70e1a333a2d3c5a703d607a475045a79d2e07b475c41cb817208840e08019040e07b412985a70395362e2988fe90a65362628b842f1ed91b3e20b86ce8b9b0b241a685cd05cd35f67b483df1ee91c6e1f1871a9a3335f47078d189b03136425a4d7d82a63462689c153029a344a6b7c23d040534be28e81d70f5134ae1cc831e9a3b34740a8814d1a5d347668e81531c25341e6b78d0699ff34ac67f4d799a1235f40a78d8e9aef35dc0a78d889adf362c0a78d789a5735bc0a78d809a3334ac0a68d189c1f05447074f3983d6379266fccdf023a37ca786cf0d19993cd66f6811d19b13cc606e810a8a7f1484253432f8a5e12520ecc32f03b10e7e49787f7032e23c2190c8cb113a075c497423984723ed2169c0cb037501061cf82d3064100fe01f8041050505de1418177007e14fa795c1290225090612081e49e5306240884eab835e10fc75584629e4b10bc22b4f2381f20fca0bbc27f050605dc0854f1f8a6211141d08356983b00dc60e4c8d991a3c762658c0682fb05f40a14055807a015278bc4db0a0d3c4e26d84b69e1f347c22b45d78bc6175a786c11d1bbd3c0e75d827b1de13be614c8d1e9dc710b422b47b38096011c6ec83f71d0d12ce15b853486ef02dc259801706ed1dbe7b4876f08b11ebe025804708061bda1f2c0d907ca0fea3d6c0050eb91eae09f8fda81bf037c06c83ea87f30f7c1fc476f85ae1d861d5833e8e7f0c9c79142918b6a0a4237ec04b008e111420246df82360464665426f8f5e09bc3d980051ef21d82137cee30f561ebc37e86df0e7e09bc12284ff0a2a148c31c85c71df109be3d7826f0a1200143b0876f0f5d1ea614d827e84df09bc3d746df8f5e1b7c137c7a909b609ba36fc6df0f5e00143b090450edf0f143d484cb0edd1bf600287610f5e1bf436f825f1dd23f1426d876f09821eb236fc6df099a1ea237ecee30f56145429186350bfe1ebc78184d109b61eb423686fd09013c0e3d78ee30f56145429186390b8e1cfc28382451df314cc14c82ac9dd3097c2834de78206379a771c7af000a1d8476cc4990dfd1ebe3d784c50f511b7616b833e80a3046402844b1816612c20b5c16b0db938d610884ba80a305b471a400380a2000c0ef4ed18052004a766c25d04ae02aa762c03501fd3ace0c88e909d6314c412185349d5b116c29844f389e614ca755d01b0c4e0a94151839d015603541624ea99b4216c2753c421153b2a7474dc4cb15953a660d88e848f3f139c3cf45258a4a4132749ce850a693a461f080e707d63e0c7ce4e8d9d0a14cc29a82c1057e3a2611b90689d0b0a9415180aa9cff06c41614e7b873a14c2738c19508ad39b67368c95098e301a736c4bd098230226d4cda919be046c6f94e63843e087412b8202805700ac02f4e59806200d40b34e55896e0e5424a42ab8556) (q (ReplayFast.packedGroup 6 0x193432c8143055a41340a68cbb1bb638a42a98dca82f3108c1374051800209bc14780e120060114023813900a214e435286f705361c8a028c539031e0abc2e186310a4618642b2843f0f5d000629c876100a200040bc85650dee148c31c85c70e460a6c15743938c7a14e40258049008e01140de8dd51cea3984663864b0eb105e6025804708060a3c21680e10d410006028876108a214e431e809f0122012c0248047008a190c0dd86551baa39d47308cc70a323d2413d879d0c720e4c0bc85c700020ac2028c7610a7218f40c781951abe33cc32686550a323d2431785e31b1a19640288d329b1b18f435e86fd0ccd357e02380450cca1a3407981328ec318f4050809f008e01147a583df0c5e178c1f580e10ec2063c09986551be60a9c39f47619e9618bc2f18f6905ae18dc3038b05009601143b084589a673db4291862f0bc61bf433380b106da10a43304d11816e02e43ac477785321dda675cf031be518f631e8d1099bb0a6c66e463d822e027c048863c960b33ac5824d2584f61862688c047008a3f12582c047008a2c12679c047008a04e2675c18f0a5a1e0c00285390dde001430c829b0e3933a6079828e991703e41474b0582723f1432f474f8dfa1d7a3a5c047008a04cc393865e8e87011c6f9873f9de2012413d8eba8a731cfc29c874e8e7f1cfc050809f054e14ca39fc4db0e9612fc3a147378092011439b471f887e4172354c04b00921c7a29cc4c50e8511be23785388b9707b466945658a2e146437b4213842633cc39f8f2e89233d547c8813288fb13044d743338922357c24640f781f20a147f3842707e6109414780f700de023c04d812b03ea172c7da8685026e3d4c24883330ac90a3e0228c8a81ef03e47f383f3084a0a142138419028e107c174904701ee307423e828e847b12d425d823d03f90a3e01b81d1094e0a3c25a8e3509da3e72147c6a9057e418414746a99c42172c7aa82b90275172e1628ce9043511f601b81d10cba3f2c23e81ad1e363854298447d8cba33a423e42e9883e03e417483f28427084c7be8cea85d3411c21282e909cb2cd42658b0488fb097c6a490450436139425142e9850a03e47f386a9006e344421282e908fa122657784cb15cd11f6244828501f23f9c35480370b963444168842505d20b5c0e38a5f0a32148c31b86071a4a2bf41d6847d1e0a063c32e83d29a4b148c317860f098a12fc23c84cb16062c042328d8115fd297e52f84cb14d134460098da11917011c09b45cb81f236cc7f34489884a2bec2658b2481ef03dc00982e91e450b1e2448e850a650a2e14d8f870e823e7a104cf5d041212d20a9c18d0a61010e021828a82a3054c0a8814f1b19054e684814d1a65010e6928153029a3442010c36f00420c9416380430b960b9a05fcc8b1896319c38d8bfa816b02d405f8d3481b70944126889081672b645c7829b16810076059801d01b5174e1c085d28aaf0c043c94229838608a40fc4307860e155c8124fc1830a050a7dec093014e0f6a7cec2bf058a06b474e44fb83ba3bea1c5c38b09f5036e06d81511f810ea629983a90a693e460c082b920b13b560b3841d19e93a4620d81469b4703541ed4a5794ae368a386c70d089d17c61f1842f0be116be7c882ae88e30b8c2d7417788e211bc0bb494383263a422f9c195027e16222eac13f1bb516de14d90171a5d16ce14d80c31a5d16366ed8ed51a5d162614d85b31bb5160646284cb119912c62588fbd0ba915e624c86fe8443064c7ce85b70b11076e20685f31ce105c60658564817b15e44a1406783b632ca032c46d1ae1014614d8f490c32352c3178639023205c406c80510b6a171c2b98f4705260ab42c68067044205342c080bd00ca10c40ce505b83023f8a82bc29b0b71414e58184cb166540fe26284c715f916e609f83e10b720a4a30bcf5108010e161b283850c2d0cee067833a8bfb14542fe4fb384da085a6edc29b05251b7e36f8dda9b0b269c26289ac90ab214c25f885496f3361460d497d92f612fc4be46018c022de2498cacd097e2b5243cc879110212fc4454879898a12f443f486390ba131443147a18f422de4498819110f121ee43d884f032a1fea2c8cc830b22251a798c4db1efd3cb6225905a8b27164c6b7848e9e37034c796463b850e18ea37fc6ff0b610b261b082c8870f03547d94307870e0c1a4c5c45b13153b4624b8faa82bf097c10c402d82be00b21bec0c906f936860228ed08dff1bfc6d04ce9818a174a0b9c1731e610c9e1938ce91e351e863d08193032e23ca3d0c7a1109940e61ee8fa0a03f0a6c3484ff581ce363a29cc46508e214e26b4c1031a75328629a8ca107fa0a8c6b4456d83520b12223c51d1f0d0f96216879c85df111c80f40ed87be145c291879d0c5e18b431b85e30bda181c8268f6907f60f9422a802302da046407680bf0ada3fd207bc0f705de0fca81bc4a7033d326616b8c98a05f039c7d1502d88ca35c2796c39d1d3935b6073900299d333a47964cdd9ada33727d9c39d1f65284625f84cd142140ae47784c511e940a62248530a02b02ac2239014a04f13ac25a459d80ce1672810c0d1037540660eb900f82060a0a2c2c13f03220a6c7ce85850525403609f8292a00f136c25a4e1d9c3a14d27c8cf9104fd400e1ef85171f45144e232851b0a2512267428ccf0f3d) (ReplayFast.packedGroup 6 0x11c7d28f79037232b433a82510de638420dcc01d0cbe03bc07c8f79195a1cdc00e865f08b6069e210841f1bed03be077800082f31a0433f415d8d5215aa07cc15d01f21b2c70686c1093a1314363415d81f214a43654135898e1ad2097c04b008a3722083c42d20b903e6000852101df00741464075809201140f681e719a500760008005003a01d4144876a80eb001400e86ef0a42146403a80f9003a03bc00280750dde146429186350b361d8c0838245000a1ac404881c70dce3d0c25f87651c8a1d9a083c005003a1ac40248045194503be002801d00ea1bbc28c852101de03e6291862f0b6a001429c8763094612fc3b38e4519e21c72077c0050ec612fc78b876680eb0074029c0050ed213143b1401d803a01461388000803b014400e80750f0e13143c040518a72014c00e80750d1601441c987890a32012402286b7087609bc0de8195198209143ac407580a6027c0488047008a03e409a841f0371014e00e800100a60a24213878880a7014c00e80510a72109c3908f4905361512029c053003a14e421386b704921b62029c2450142027c02982190d2e0a9c7794053803a14e421386b704a21e1a00ec0530846014c214805100a6007428c826f0a4618dc30380f307ce011c0228135031e11641d58df6803b01d400e80010a720a241ee87dc803b014c083839300ea014c1f38051022e000429c812f0d96092407784990fa2075c0bc87c300920f1419b877b02c605741728d3d1c5600746ca40ef80960114007800906860d041e282fa80eb01d41c9805300a2011c02280f3056204d40d386cb0296045c0028049008a03bc13282051db21f440b181d71a7e135c66942b18726014402981a701e6012c02380450f2e100c21181350146012c02386fd1eb5069e1f38519020e063c0d3826f0a4618dc3038459075605e62148df6820f03cc0238045026901d603a805300a20284048826d01df03cc29c804b0092011c0228135031e069c1378ee11d6e37b41fb827b08ae10d4158407580ea0e4c07787d10f8612fc35487d881df01d41c9864300a101d6028805300ea1e54262879080eb14640258047008a100c0bc842d008e0114137879d01e61f02029c07500a23d2431c85c700a60b6465685390092011c75b8ded04f60ab2029c07505b2014429c8047008a18ac325826f00a6063c09a80e10a4a03ba029c05100ea14e416c862b0c96014c13740ef8096011c07781070d7103be0258047020e1de2029c5390002146408b80050096012402380450c320a6c14f8655025e1a0c6cc8ec319a6379407580e51a22014c2a5856f01de042c764838d08be1b72341c047008a09ec65781eb0d55195602480471cce09ec6ec464b8a7201240238451032a06f47338d251bb118ae33d82510d3901d616c8051000201d4144862b0c87028404880490d9609b46b2462b8fba14e41eec2510d9501d616c800100ea0a243e8407580ea126c3ee84c50f8501d61f3804b008a0d0c1a083ab05ae01d41e18dea80eb0004023804504de06f409a80e107de0a242f1875100e90b661c9862b0c9601441ee862b05b110ee210864285b3012c02380451e9218bc2f1865509321dd41e2833f05ae10ec16c81348cab012c022865519320d0232ac09f0122012c02380450d2518ae1ee80510caa18ac34146939f2604d2315c539009218ac1e583c504de06f435a81950aa518ae1f3809f0122012c02380451bee0cfc16b843b0c5604d221dc0e108751a0e32a839307ba014408b80050a7202440258049008a1dec1e287c30d96075c19f8683084209bc0ca84cd198618742e98d268d07027c048862a8cab0e4c35180510a3a14e433d828b0d050f761f3835f0c8606f413780510002011c02283dd026a038414486930d3219543e84699893237aa349c04b008a1a8c34c843b093234da32ac5391e9218dc3038195098239c430c842d05323b647f787c68c973b643e84643879637da31ecef90c310f761ee80508b8710b42e0c2991fdd0f76000828906be0f9c0258049008e01146fb83cb04de06f409a80e104ee0f741a082d708761d44365855383ae399a21dc72507dd0f761e581bd04de0124022850307ba33041f6c4cb0d810f7629c819509961a4a1c6c38d1ed101460288703099610843784393851200020bcc1a71f3501460288047008a04d407081790dea011402380f9026905e61c98001209a17a431b8f4b02f10e4e028853904de011c02287af085a04d407d80e10e2e03e437a87c91ce203cc33f405184de063c02887af085a03ec38b83dd08ad0146000818f04de01440bcc2890e2d014602580451e9618bc31b85e30c0e3c9437c84190ede1bd2000c63d00020144331841f0606014431e80010cc6109c296863d00a219dc13786651e9618dc30385170a7219340ca83931ce10146022804702720a3c02880f900021bd43a1818f1b8a14e2028c0010a5a322c3c440018c7a2c1429685390096011c02280010cee01440bc828f027203840c783ed07c20f7c3d287970876100a1f6c2af009601142e085e307da0b5c19f83c30ef60b943e141798a5a000431e8677008e01140bc80f3026d05e629680010c7a19dc0de8cf280a31c5c14d8732800318f429c800100a205e432a829b0cb105e6137809f0092011c022871f0cca3d2c3c2862f0c7216d42f185c702f2))) (q (ReplayFast.packedGroup 6 0x11435b80530d721b9422c904d023e32ba007c005001238341e586c7078604d2004c0050d820024002842101210026022804b00120cfc137800f000a00040238049013e0a1409c808d031e100c21680750f39027e0028009001e012c022833f00921adc16b8053071a1ae2029c0530d6d012617680488123132c35a408d800a1adc35c851707be148c31785e31ed2188423b86c080eb146435340538dfa1a9c32886bb0a323f44073867b085201261f686b4801f001436540099c1a001600487830012003c00286ef009217247a4862f0bc6014c13784230c12381c20b875e80a7003c00480050dde3d2431b8607000a011c022809f00ea1d72024c0050012012436a8425099e1d52024c41f00020024048804904be109470d8e470946138482240498012014a007c0090cbe023402480090002011c022800f01423d2c2e4862f07be178c1f580e1050a04da050c0090f5a003c0248009000a1bbc1378001050a3d2431785e30a32172400280a10d7a1d3a050c0e10e96063c083879c8093002402483030f59012600480490cbe0236000828501f50126007826f00123d2c31785f5000a00041428ce905d218243d584190ebd003e32f800981de09bc0d38009001e145c7a5862f0bea0124046842508321984333842f1e8a0d8c7b6408d834e0124007800901de09bc7a5862f0bc6145c0518091009601143318f6905ae0cfc1a083ab1eda362421686670a62106c0de4049801e0024077826f034e3d2c31b86070c5e178c024808d013e1be437a841d02f1027e02381031be604140dc408d84de027c0488427083206d434781930f663e82024cf4b0c6e181c31685ed00020aa421783e31f423dc4076867f084e1bd2007c00907ea069c077826f0146027c02386770e2e040c00787a5089e1bea007c677083210743c480a10d4500263de81a7011a069c077826f013e024402380450012071c0078425084e0c0c04281b5028a1e3434681930e46088409f86e30236370a007c0ef04de071c00080a30092011c022800f03aa10a41ab81ed0dee15943c6876d0efe3d247e8862f0c6e038471685e30c0e36a40c780b1057611641b08cec83db075421480ef04de07b437884cb0e0507b602380451e9218dc303807583da01d47e241ed831e041c22b41d581de069c04f8091008e011400481b501fe1e8a0e3c1a701de027c04886fd083a1bdc0e381b500e9071e04f8091008e011420e81b51f89069e0008285051e038402280470272063c64580ef04de071c3c481a70f2e41342f186031e4a11643d283ab083637da0d3c001050a071c38b80471fd61f440eb81a6838f0004142828f01c201140238139031e322c077826f0096071c201842d08ae18143188f490f921bd20e3c565031e00040258049008e01146db8efd1d7637cc15c8ef10f3a09ec1fb86f6837b13f41ec41ab87be18820d3c0491d7501d6082807482bb0754150827e825f3fec2fd40ef81de0f2c0d340f98a2a1b6a077c0ef0e22131438140ef800204bc14280f901de19d40ae843d0cce06f404f80490de61b3c2118e2f0c9a04fc32c415d809205743798ec881df1c7c21680ef0cea19dc3328f490a3218d431685ff0b5614c426881ab037b1aa425e8672835719bc379848507ee0a0a077d05d01dd03e607c8001025e045c048810500ea06ac7a740758092011c02287a304ee330479a80751e1904160008047008a0aec15a86c50f4609dc0828caf04f6338a07cc12f084641740de8797083e03e20dcc047008a06e465741bda0ba00040248047008a06f40818caf1bca06e408282bb04ee1e8a0decf490c5e178c20f877f08461a3470384170f1904be097871f01f6012c02480470cca37cc75d8efd0e7e1bcc1fb832f1e1104be07d8001008e01140048da91f8a06ac20f80fe81f700040238045035e04e207cc6a30e2e0fd43c480ef014219da077c001013e01140d782850da102860238009022e03fc3c54051885a3e82000c051000100766ba8da4800303e4022801d199a01d40008cd8803b007407c81eb000204ba00ec0ef01f2007404f80490d8a3a540ad80751d6d00060de800101f602842cb81a6837b14e4077826f032e027c00e8091037603e402380450379000607780f9003a001404f8091008e011400081bb0e0e06f666487a30d8a06f40f48e5a80030074002809f01220024000842302b61a24210841f0d9e021407f810880030074022800101de001429c809f0122108c0d9868903223322000c0ef01f200040dc811b038e04bc13b8da4838f03e4000804900ea07ac74a82771b3106e602480471e7237b2097c0f900923a7c0f48eb681f703bc00e81b901f2027c0ad80fb025e06f46c88047008a1b7a0dec277000104be02480451cba332c0f48e6881f714e4077819704de064407d8423025e18220dcc0fb01de03e40028539009201140dc8fdf0a1a11842ee819108461a2207dc0ef01f2000400280a10122012c024804504da169c07d876904ee329c0dc81bd0bba11841a141bd808e011408c811f196106e607780f9003a14e404f80910092011413781bb032e177207dc53901f2094402480450142024413685a701de000413b8ca7008e011466d811b1bdd03be077801d0cda0c0c33281b904de03ec21786670836132c33041b9803a197c07783030cca03e429c804b0092) (q (ReplayFast.packedGroup 6 0x82473f833e8413098c10442c79ece0b1a104c25b067e36e2000c00104110f760008e8c87a300047ce43a980020ea21e3c0011e350f0e0008e1c877b000426f42c780020b1a1c9c00118390d8e0008e9c8073000401c435980023a4a1a9c0011d990d1e0008e848687000474c434180023aaa19fc0010f3d0cbe0008db4860f00043db430380021832176c0011f8d096e000825a8157000405542d980020ef2009c001002509be21488ab04de240a150c1d71d810a462658b9a83ef06441594179832a03be79285a50c09027e1ac8091821e1012029c0530c8e027a029c09100a603bc20d8179020d03be048841b172a03bc029809102f3136c7798531089210440bc9010813f024420d809e83b7000426d8d2d06a60a840ed902903f61edc7c2901483b70d4c0fe81bd84763bca04fc09f020e07da04fc1bd00a6027c048841703b60a4c79884db1dd23bcc132cfa7094608868138f5f0929076e69682a11e622f0c5ca8ba70a2e076c2678a1c83b7136c12f904507aa0324779821b0a460a640f982910c5d06f6029809103b606f411081070122099402942a1800202a404b80a720290a4e2668a1484cb136c29884111b0204d2110cbc3172a2d245d988ff04422e9c79880ee8443145c0ca80ef07ca136c29841078996041a0fbc0ef1729076e20e809080a7024420d80528373145c1ef85230c5e178c31084771ed1014e0dc84c500a62e620dec417012106e6048841b00a62e5204fc09108361222048c1b90c8e06e4048809f037a2e745748b45000210a447d813f0eb633145d089950b1a2a120e0c42f03b506f614982210372027c0de826503822d1c47e8ba9175a266454381950b6507560eb85ae83830f840ea81c1169629c44c188eb08ca14740eb86231aaa162a0e0c1c103ed09960008d7f198907de5da8a8d0be624020e0c3e108ca070409f81f71512250c824882883ef14740e3d0011bb5070644c88c30a3a190469741bd95de2bac56d8aed11aa06f48248834837b065470385eb097e171c57882af05323bca0dcc1b9037a09945cf41bd83720a8414982210122027c0dc81bd0382288415884c3178d07060e081f7038d0ac67798f6f1e25071e26689ee83830f841af8a1d11fe2ecc09f8a8b0a32130c0e341bd83822bba0dcc1bd013e024417481b9174612fc5cf41b98122027c0de82e908520b6415881b917550ac615882ec85d300046a9825f09b614241e483bb1d0a3bca158c2b104de0c0c17484bf10aa250c5db4303897e240a176c8ff08422ecc4a1885305d30a140008d5304be3f2c32e82a5035a3a143cf83bb0a110b66048809f15de12fc1378af085630f1c8228d49041b138425141bd837a2e7c1068265899a285a106c1bd0122027c5cf84bf04de2e8a0dec09f037a08841328293041a0a865d584cd143108361508a0b099a08344558a1b09b604fc68d81da85432d2450e8bb311fe04fc0ed842d0a62136c2618bbe852710a40484265844206f404f826501210a3e1018d6f047614ca132c26504de06e421484bf176e240c5e38b4d032a04fc0ed842d0d922f147cf87770a6909be26d80a304de14241ba8d81094509be000826109461b242d88d811c8a0e842e8426597562f0c5a48bb3085223fc09f819503b610b429a82990c322a2a110c4210121083626684bf143d06f6048809f15de2bd40de8ada838313344fe41bd88422bb421488d5032a12fc5788a5d0a3218642e1879c834f04fc7038fd30525027e0e081bd0122027c0d384210852075426289051772250c824885683ab23fc5d989432092214a0dec1c103aa06f40ea84c517622a440fbc51907c2148c31785e303db188423b80b083ab02445d58aef17862f0425e83e106be10a42108a8b11fe2ecc28c813f038f3e8c29180eb0c5e178c2fa80b1081a103c21885cc83832e942628b9e834f069c5d541bd898a2f2204fc09f15dd069e2628bb0813f1314579409180e6027c0d38091037a2e5c25f8b94837b027c03981a70122132c077409189b634b47798531054a0a8c7898f6f208a06f4215839b050e02420d3c073034e2e540508106837b00047d683d10e91069e03984cb034d06e625f8bae834f0284077417984760a9a050c4db0a623bcc0c682a704763c4a04fc073013e028209ac4a3014502865ca80a1020e047e2d884e100ea3602050cb950142041e25f8b9681431d5c26d84a31e2e0284282410588ca345207dc4a31e2d027e04f84cb1755027e265809e8147000426d85051e2e34b42988fe91de5027e04f8073173e028c077c4c1177d028e5e183e109b6028c5de86c91b0216c421683470532102c287903c8147136c1f08f9f0c5e178c2fa80b106ce346c20540a18002362a04fcaef15ea2ba41728aeb15d202c42f486371e922972048c0011c3a0a947468ecd0ad902367a8902680eb3d4442d407380a62e642628b9480a7131c2658bc080973e34738404989de14ca023cee31fdd011622283fe803f3e5c22c401b803602dc357400f803e08340e080730aba07da002c3f7060d00060008005050e14b40024009850a1a1a002c00500121b2c007826f0756011c022804900ea012c3288139031e19a2025c26f008e011466f8668809309bc03a85230c6e181c02484190d76362422a81070d71012600080750a4618dc303862f0bc609bc1428651008e) (ReplayFast.packedGroup 6 0x213440a80811042343414d8842810301b40ad884d102a1464291862f0b6a02043fc88431bb61e3c09f87a1082e21c2040c2050ce2146429186390b8e18b42d5862f0bea16d40a588430536376c3c787a91af2057414082ad02d6074c0f981f901ba0914127859f0b4202042ce85730b06163c430810b028206741a48f4482b7056c03686990d121a5c34e8ed308420bea34ec4cb08422c0234bc06d0a420a3434b469982b61464291862f0bc601b4479869d16ba381c5b78b8109961a6234ecb81099610945aa469988362d5234bc7a11ca51a3e51a8fd1148118364ee84c513cd056e036815b08461a3c26584290c191a3e63b81970d171e3c598460d97e2065c3c78b008afb1834613455b971613145c0415b80da2e0403684cb021b10a45aa406d80da043425f882a821b130c036810d02b6149c31785e3114e13044f8842513e6039c20d868a82b7043403684c3098210a44f8410d80da1a3c0ad85270c6e15f431785e30b0e08142ad84bf0982233455381911a86039c6b68d3b024a056406f810d20660eda2adc15b0d1e01b4290828d083e06dc73b81910ab5056e0368a7b02b6132c2108a7282b701b4290828d0d1e230453c81b702b51a3e03684bf098210a454d468d8326283233bc7b120861a7a242c1910c210c5e081894e85eb0c5c6eb406d890a01b421082f48ce7132c40344858a420a3424281b7097e19ca33ac21d0ee6087a242c06d08520bd223ac4cb16050d7625f84bd170508be26187e282b7064c73b406d80da12fc0ad841f082e10842608d1882b712fc0368521051a06dc339407383ae3982036cd6b084610a425f85190a42148c31685ab06ba109c1178073039e0a34242847500da056a23ac52100263c2c6eb830b062e128a0adc06b013211d40ad8166890b1464291862f0bc6038420e8cb50d7a2c7c62d848510dd01ce290828d083a01cc33a81e31d76075c408868d137d0d766b584bf0a420a3428c85230c5e178c2138b5b0e8e1a3c0e780130cee10745b683e101621cec16b8b7f08520d747c54677909619dc5b2468f8a4208be347822e8d270254130820304311a3e0b287288cdf19bc6ed468d8a420a3433b468b93e61af44fa4689927221fc7698b3085f70bec49c46879662132c580468398ca132c5f4430b9bae0c2c009467f87be1cea33dc1131c0919de0898dc68ceb21f4623901f165d19ce1c58e768ab7156c460466f829a1e3a334c85d17b634c45f2461191ea065c499438b8cd21e9c3088b7485171454145405580320152113c227071519b649884c5097a2b2a334c8ef0fea065c496455b9196065c3f242fb899624320dfd01b087e18a40c483fe80d337d46ef8ded1bca32bc11281bf00d2156a0efc03505f501a603481de89e313c41ee42e185c60b8457b466787c61882332cc0f020621a2331d05b0a690d1e299844b068d19861ef87de842b1af461c4087842a021a32fc3131bad196621282fe81230c4c22280908cab0d3409c4651887e406c15b84628c9b06bc09d439b873639ea325c1890a69190e22685308c83146428a8ac88c632c7c2178b168c5711b449b460d89962f52304cc41020621da197cf67058e024c0d4832e8bd333fc6898d071c11082629782088b3714542cd45dd8bba27dc25f89f88bbb130c2668aca8ba328446548b808b9b32e467c440785460efc285825b1f4e101a2e4c311089d170e6c38dac8b672a3c26189ee8b37145c28c8ab08acb159410c459799f60c640548fb4892714140ec84928adf06b4197436586ca118a1abc4ed06ad15b61678cfa8ad7225c4b7813f13110d861b0899287b341c47c083d8873f0e7c0c8819510ed1596602821a8abb351c448454b9dd235241e38fca87770f241dd80aa8a8b3f646424539899612fc5ff450f801a074226fcc47209a309225cc1fd0971135e25f8956872b391426c8fab1dd20e5222ac4d90a090efe1df83cf015511260cf805280fb01f476a407980f2073c10e440789c60c4424941c1827e07021b8c93b1666312c2928c66852333dc6518fb103c23baa0f6c3e103d905ce2df8172820f37d4671811d1cf903ee217862280a7014c32380fa80e71b2422485b080a7014c039810705210a4e2278fe2820f1094050810685232d24029842711fe11545d9819509ae2bba137c2631f09055e21783e30c4503ee07d8290823f0d2c08181d71bc503ee029811f099603ec20c8425172103ee08f80530526101c039826f023e014c12f842501f6041a08fc15715dd03ee08f80fa82af11545d9826f00a603dc5458419084a214c2138bab172a3d2447f813f0c5e18dc0c985870c0e11641b8815689131b247e6870c84df014c244826f08aa137c28780528a4b04fc6ae450f883210942658b9117262b9c2f98a8289bf09bc22a8bb315de065402984d788322eac09f8589151512265a484cb084a2d0a148cbc300a610941484293884a0a4a242c1970f1d09be029842711fe01cc26684bf099609bc47c445f827e17ba039c07300a5115620f805280e710940394449831a340c153436982fe04421b2c097014e06ca1b0c36908920d941b08d4c88933bd41b78d4e86d3354478083691ded10f67c78346887713d429b443599ea05242218534881b112c7ff43ed99ea333c0a440c38536065c061869087cb3f8c7268534867f031c13642098886))))) (q (q (q (ReplayFast.packedGroup 6 0x7b621283d28373338478383291dfd048682890630a6100260048647024212f45e4412382062b3a090c4bd024100866878df91bfa008470041218c8e223c4a38c59186e039c34085eb0afe2b644f58103009e048a004c121050a19f40048f55019a09e407a805c824b24f459a85b918d10486823828502023c140908bbb126a1ed45968c831e820f0c7e08e3f083604fc630412182420ed4029410187360402090cbc915b2316461b83df0a3e323c23384708203368c39682c48123304458787ab182d01462ad81250c8e01442128e6c80a3191c0dc805106863202028c647186a07b4323888d128a064c073809103720c3c08081290242363c2bf82b70c16014429a430f928a01146388943167d0246048841f012207b40dc86470fb60c3c1e182a5021d0c3e64a8425180e32041d9894508320c3c1ff8b3f082631c41ec813f1c790d0e313843f19410cb61878342812307b43238c35037202441ae41b983da191c4468c5715ae25140dc8c35083e07b4323888d128a315c56b81b9186a0cb464a41b98206039c34085590bd610b42bf8121032606e4640435d928a22343ed83c3167e0a641518fc1034e31c42228f7f206a1052048c945111a1f6c1e18b3f05320a940d3809118e10cb644689451902064c62b84250832301c6388e730dc234c2114c2990ca635c20dcc1b90a6907b68238570837f2aa44da81d7185904962ad81410249002614281af0caa00220a0d047050a373a092c55b0c8e25144f48bc7111a32540928c350282107c6404141809e0ed40c984590c0a15ec2ec8cbd065a038416b83f2824b013c0a08c07024a10846404141875e05020dcc299167e105c0d38c70833b3d8c396417b9d8a09e2092c3b50326013c07384591ae604920b5c3d31e09050616f80e7065a175c1f740c1927604fc633407791de04fc5b6406d80da0504753806d0bba01b40a08ac314fa0554467816b15961094554835f040a0654384870b0a4e1b5c31786370c72161c2f186070b8e116422b82b3071205ec11280c11d4215a42aa85df0b7a01dc53584c5027e0ee4324843882d701b40a08a9c82ab05040368d9f00da3a6c0a0c15508420502042c693010a1ca20aac06d0bba08140aa814106be01b4293862f0c6e18e425f85870c0e171c53d87010e0a2b045538429119a0654738845905660abc1c480c1044a05ec2af855500ee106c534813f15710556212814180da04f625f84c1153501b6036835d0a3204f429186390b8e01b40a0815502d624e45278c77032a3f5c4ee416b899a173452381f7140905560368d6a827b1744036c155084201b2086c06f00d63c52036c155021a08140a0806d022e06fc21281b90a32148c31c85c70c5a16ac31785e30b6a067460f8b290536376c7a387a905020abc0b5813d045205342cf904d0aa106e628c85230c5a16ac31785b512722454472829b1bb63d1c3d481b9050205ac06e82290b7e042a0dfc14102aa14645c0842516ba148c317817308362dba0b9c5e303d9056e23b862082ab050408681550a32148c31785b505f605cc0ce8bf1082e056c5f4419d8a32148c31b8607095505ce0a0810d02aa1464291862f05f616d4265817318ee105c63285d5166105ce26581950d15056e2ea8b00821b10a4211806d02b60fd40a0810d0a32148c317862d0b5616d41028117033a05cc580419d80da056c1fa8519021a148c31685ab0c5e16d41028141022e132c59881738536376c7a387a91a9605cc114415b833a1464291862f0bc605040df8bf917be3da423b815a837f1464291862f0bc606740a081bf099631247b4836d1b12107434141bf98863eec63b419d8282109c2be4155828205545aa410d828204340a0815589962e0203bc155208203ac03b4141828210840a0819d0852109428c85230c6e181c31785b5083606fc25f83f909562c942ea8c5a8957065431e8e7087f312fc49288e107c212b20dfc5190a4618bc2da84bf12262c242ea8c14833b0504214819d0a32148c31785b5083612fc4778b6d07c22b8409f84ab052d067621284bf16b505060a081bf033a1f547a486370c0e12fc26089090ae62fb20cec4270faa3d2431784c1196a107425f8be507c212b40ce435d884228920a0c14108420fe20cec4bf06b905060ce814107f215e428c85230c6e181c31784bf0b06163c58b891d03ee30fa2c7c3df095a23845928e71083618c2256c5190959160e5848b7903ee244a2bcc42907f115ce0ca8e711df21b5a256cd79095712b431043f9833a14640a085230c5e12fc1ae8d79196a130425681ab17b50d762608afc8693132c57d419d883e06720fbc1950f1d06762128427028212fc26087d30f7e2f6c0ca80ef08322f920adc519035505060a084210fa905060ad835d033a14640a085230c5a17b431785e3097e18045a48b5b1ed219fc5bf8d1707f20c947b6419d897e13042128b52828305041ae415b897e2d920a0c519028212fc3a38b6516b60f7c39d857916fd0506291862f0bea106421284bf16a62dd45b284ab16d902064cd8dd680db01b4040882d12d229f429386390b8e18dc30387090e1614841468a6b0282233c0c88d4303ee0a64112829d04a2093c56a8ea70b622b0c0db8acb207239e4265845909460e241918562828301b40408acb0996367a040c06d0a32148c31c85c702b6) (q (ReplayFast.packedGroup 6 0x3d40198019001204dc00c800920c214b408a4137857e060427a907681eb006400484db0012006407a8287026e099416141378012006407a8287056a049e2d884a2822b391425140f5858a13fc05cd061096d00ce05c8285001200640198fe701ea3dd400980f1035a06bc0d083bd096a066c1aa842a81e3197416284ff1c8612da019d047050a03c40d681af0342045401981270107128c26c80831b01049e12f81d081e30a14099865d026d020e0b8850880330aa404181410c8e12ac67b82911d5e00640938e8f04a60adc15d8f191dd608940e58ed704723b2c078827b06d23812078c0f112ba25b44b0896305c60e320afc80905c62042093c1410c8e12ac0418cf70522057c093808882bf03840898e05023a202c4049003103104e62758e54824f12bc67b4089902e1314408408384e2094a034c7fb00bb13143fa405b8a5a129a004c009041a049c02e805b1c660e243618061050e024c13180cb0286080416181091a8e0a643f188bd114e22c428c85230e821a4202ec05d0012020c2868053027208bc1e382b700ba0024093820d02be124c04185a704020224155906309ea11ec1cb817f1a8e01a44a483170ff90f1e0418009024e083402e822f09263dd40bd82bf078e0222041c009041a01740af80830927078c7d385b082bf057c6b78ee8845f0024106834d00ba3894041822f0a1910f60ee8f26845f049c004820d069a389404182c31e5208042ac800900ba0d3402982ab011213846954083841a0174004826300a6328c06b819f01060b3c6e683a70925020e0cf8f5f1e4e07741c185050dda020a06bc501027202261558399091e0c7a02ec0d70aa2049c1068201087a0aec11781eb00a6135c6a380c50112020c210837f001a00c47b1805c845f078c7da848b014a13c402984f5084208ba21ec127041a154410080d70012044c13c8fa9087a351c15f8fa71b6e25243fe8dc7129d10f60bd85030dd2014a1a6c1e11f4e0b0a0f5c34d0e6233340f58e9e869b3adc2e58e9486330ad429942d19026202c40a880f101a11b42f840d785a20c6414385510012128c029834d0586159c17985090702138c06b843c8acf00242afc3270ab7121c284434d86320a1c251834d001115661be8d471d8a1e8c7e081090fc51556330852285a3049c18c80090a060b0c7948551041a08042aa8fb7001a09cc7e082d10f4604246a387e28aab0c6414384a30012140c1618fa709fa125226bc4d712a90c66106812700120b14160827904c613fc0f080ff001a191c2518495074a0c622a8c127041a00240af8e330aa20e5c6b79044872f13d423083968aa30024712820d824e3f54106454f874e1122106c2710419152e15580528757060406983ab036908361068f0a803b12440f5801c8923366408d8de4841b09c4106422f85e60c9a106c009024e08bc3238491057e060427a820d0a1114fe193805289eb11843194491845e049c0048263057213fc1e0cf4f0a6d0eae1e0843c872f0dfc6ab434d856a16c2184ce131dcd0b461bf87ca845f09c413a800905823f041628fc9024e044c393865d021208bc3fc42179d0639246ad869b19cd04ce1428133058105f61d58052824f0a140938f0a82eb354c2a5417186ea0e5a093c285024e009e0b8802682730dec1794127850a0024823821704f2038407a8127058a0afc0d68fa71c4236dc0af80831a8e25644a790031299049e142821700123dd413c80f50026411c12f84ff0a0607841a6813903420ae40be812704b605d418a84a282eb0c9c1688174842f0a1410b82c5034209d408a4217850a0c2410b82c103420452093c127057233ac2d9434d869a1f5a184c00904be04de01981d080a3334c76183291d8d002609b8009092201447ea803b00c20ccc04a8097019a080c0f184f51dd63abc76b8f3f06123b2a256c287094d0b5e14284ad004d014600482a9092214fc2558cf700a20a4440a8969138219ec08e82d71ad114fe0048491095633dc78582771b820b5c44584c510fd12be16b8dc08957191c2534491817204de24884a6822b045409b449180120aa4290805084a7191c6e74217869a1242010c1e11f4e0afa004c4ab04a6016c00486c31faa00ac01d8061012a024c06580cd019e044c10181430212085c6a388b1115e229c3f183df097e040c39d802087573c9c67b82ab065634ac79d42d7823619ea129c2d700a60eac12982ab1ebe3cdc14784af1dad0eae21082f285af0024255825319ee014c2a783ab05ae05ec293862f0bc612fc29f43ab99ee3c9c155832b1e760f4c7de819d1a5615d41cc81111d1e00341ed8e05023a03fc064841b0755153e029854f006e0bcc17c82cf06f6067a2a7ccf71e4e0cac79d8271020114fe29f8dc1022638146b3811b1ed221b229fc0e11e560fbc6b38e0487573ef41d581450cd604243f78d890fe113c604a80a5036912b6142817084a714fc00440b9850a3c2a001c0b90446094c2d4854f0b2a000a255c285001214fc78544718426014a22bc3991b45017618c8326804f09e40138f6100ba0334162417182e21ce2099c34d026510e6179838104350e9604e84f10a620e9442d4017802e005468443f9863e0c9a1dcc035006e09e21cdcf0719c20cac77d435d8a6214cc152835c87131b0c7ea827886bb0e942b343438d8600ac1f9430f833e) (ReplayFast.packedGroup 6 0x6400480af1be2049e16180bb9f9e4152057c009050e128c6df801980120a1414380bb03de375c1af82a902ea07ac00c899b006204742538d6119ee3bac7578ecb015e083c1db82231f7d04761bd850d1f5e142200cc287050a00640ba81eb00a60aa408e84a701ea370467b819d1f7a3a3c0a1822b1ca104761438285017607bc0048127058613c47f9811c824f3f3c0b083ff0a5e141a01ac4bf097a277a00cc285003200d40a080fe80330a141438019024e06740afc4a700b5049e00c8ff1050a13c415b828703de002408ec1270a1a0bb41ff4019850e0a140a0817503d60b0c7fb8019094e014c7938e8f19ee381408e815e80330b0c7fb8287050a05d40f580bb03de002415481610a0e143412183b10776061400c41618946014c2af83c9058d050621280ba825f04bc1d683b5135904be4eb83af134902ee1398285025e0bcc0a08175058607ac7b18ff303ba18946728daf1e423c446fc8ec10176046c26a414185e60aa415b8fc11f4e389c0f581dc825f002413982851bae07bc143841907e6051c7a8899b059e05d4018821f047a08040a082c31ec63fcc18d83ff085a16c425385a7025d050615b81eb0212157209bc95f0996259a099ce8319ce04746fd400383d6128c0ee847b1bf233947608edf1d0236f408e8002825f081c44887fd12b240e44a941158a5e0ffa00cccf71c0a3a3c6b08e51023a1a6a004c0190012045407986c2822b045400c800904f23d5416281a51eed045600c8009050a1b0c03080250352033407eced505850066323800901ae0062078c42907a5006600484290012108c00c83d300b6129c00cc0190012035e213842905e5034e0d280f30265006607e80d301ae03c400c40fd81a6002421480210a5a128c02986e909fa140c08a8495058a0c546d340d384e2006600484270852006407e8279209e3e9c06940fd803207bc0a040d3994610f200cc009003209e402981611c960b1200cc6470012128c00c805301a60c9c24383190a11034e32384a3084610a420e84fd0a06355c0a480d310b6015467e817081a7108c21484270552122c7f081eb03520774713405583de00e442d816305850066323800902ca38cc2518423083a12246b54009801203dc1a180550012006407e80d3084a36cc7748d4904be0e741be821b1b4e04ba02ac055026d05d61a684f11f6904de00480d3003203dc212811301fa10641f8805302ea067c167813682eb014c1be81d91e9a355c7198333047a13d475c87a319460b4200cc01903de034c07e81418dfe05f209bc575074e141208ac4fd1f6e125207ec019050e128c0698009084a03f407b841f022a050409b8faf06b904560ec8114828307841208508826f138424a411589fa355c24a84f5069903f600c800904e60fca069c0530012006406984ad03de03f46e6819f022a004c20f82f107a50456004801901a612b407e8dcd033e0bac20f83d281fb006425680fd001a165c19940fd803207bc06984ad00260b3c1994043808607a42f440d380a600242128019050e002420f83d30229016e07a80528033002407b838900320024069827900b600841f8864701fa128c0be40fd89b2088202dc00901a6016c1f8827881a7006405c80d30a5a0e4c6c0823d0946035e0ba865c81a702e4004801901a605f41f984d901fa3ba40e840d38172002400c83f301fa074407b8425083e034c26d904480ab107c00440198012107c00480d704f20fc478580190012014c21280f701a61ba200cc00901ae09e407e801903ea004c02a82cf05d6191c02983d3206d045625380f59e4e33dc1958f3a81e3143c078854f0a0903c62ba854a81af002421280190a1e035c01b82f681af006400483f301fa0742069c5031aae13d416240b98a5a373a00cc009083e002400c80f71cc602e410c8e21040613c415e40b981ee097476740198012107c00c40838372014a00cc00901ee006412f865d1f9606042788f63036a0c0c069821b1ff6142200cc019001212840be8dcd061e014a00cc00901ee0064041865d1f96107c0c084f11ec60c0c710821a8107006402d81cf0a5a129c2c98333043601ac4cd405b8012107c02ac0550a5a129c1cd805280ab07b4004401984ae006402a8fb50ada0cca02ac00904ea0fca00cc25f00b500260048019004a015416b8fd500c238cc04a81fd1e25015600c8025055201547ea83890d8600ac01d8061050e025404980cb019a033c02984a71f6a050c75780331ac23bac084861a80ab0b5c00c40339d863b041928ec68033002400c80831e2e00640198083017203c40f7800904c6078415a80d70a0a115483183bd033e05a467b82911d5e3ccc79d8ecb1e32265c359899d060a015206bc1e101ad03c6004817b04f2014c07f83950556003418e40b98106002400c80f101720aec283850d09ba13646958da706f6152a05cc0f1010600cc00c8175017214341d582be81e302e413882c481af035c02940b98032002426d80b90011020e0198009003203c407a8137050e020a07ac0090032097c323814081e3006400484db0066002400c80f501e2066c1618f2905320a1c1a681eb0a1204540f981a10f46202c40c88010a2e1cf20d0c3b11c663dba0cdc009003203c4143825f0283390c08a40f58032002407a8141050e0aec041c4db0a12034c23080828283))) (q (ReplayFast.packedGroup 6 0x5d614d8f470f1e0ab40ca820b116905c650084c9166505be22280450c963f8a0b1cc79099229120afc29b1581053e59288e11ce22b820a0c9f709922b32099c59b098a2dc45c38b67020b0f8c082412788ca045205cc4c5099a02e4503878f13f5049628a85191592145428c84c515a103165c184c716a502e605c8195018900b60c888b280130024016411d823a13242668b82823b284c2628a0e822b0f8464b401f832e007a080c7cf1e3902be42880af11ed03f609f8c6a81eb239c58780e7108900860108a59098a294a06ace811d160cac66440c5899a131452440098012131440f40b9898a133445d4055813a015205acf89043102be0c9819116f9027626384c517f9025e43184c709962202041c17f021d02062768d9c80e30494615400380060022034cc37128e31cc2dc8b4080b730a435e8c6680ab30242658c8e806f00dc26484c7098a288a01bc03714a2133c5fd403789961334513402d8012208a013c947186e31cc5a0888f1286320a010c4c9099a323a004c4c9099a2202001c4c9099a24ec63c8b331852250c6334001800200240018287050a3f540158061004a1b0c02f80950126032c06680cf001a043c07e8143043e07f401082c3012e014c01384a3063603d4285402789c209bc78f83f31a8e042401388ac8043008400140279ac622ba010c287050a00040308093019a032c02f810f012a3ed4006809700120b0c010831b1bad00862538115091d000e01380018002000c004802d0042354c197402d804200240fa800100060cba010c003017100060008003001200840168071058a06c4163402d80b6008600080030a5a108401084a7005a382c20f82f309f500b60018009000214b401684a70842097420f82f300a900b60168001000600240fa80370cfa0afc16281a3021e100479680210a1e0c6c0d8852d074a0d8c79e40378002000c040864d0102000c0168fc9006e08d47e082b904d2024c087872704d601a2040c27500590156029839b07ae0e74313402d8002000c13c805508420204162802d043d02060008421000614b420f8003094e0bcc06a84fa80ab000c13c80010a5a015433e82bf058a008414c8f6f1f52105c20f84a71d46081c057405583ea000c13c800100120aa466a8037046a3f0415c82690126107c1a08627087e108408780ff1d8a101400681cd01aa049a01bc00120360022000c0030a5a0002008c83903262362000c055002200dc03880090002047400182c501020bf416383c9018a0e0a040c00900aa00440018037057e01c404186c8806f016c008c011006e01c6037806b043607d201bc0010006040401b40118002050402a800308ae0044005806b00e218fc1c1403780060046040815e8003050402a8003001200440008037057e0ff4041c52f04de0d1a01bc141002200040ba800880030504008814f00060024252809d000200dc0e78053042602d40994001828200440a780030012020c0008133858a3d641fe4001828200440a784a5013a000c0e8808300a600246eb8213078610e416282a3051e06b400083fc810712940418f57070e14c2041c003010502d63be8da2813b0504008814f0006002413c80b507fa0b147ab81328023002c008808f013a3dd47dc84a705f211c20a7c003029e00246eb8163035a0b1a0b1c333058a0b0427f885a829f129c1994141884a0152099c4a508910156001852d00a903d6297840481ab0784751405580aa0f4c00180d5094a1a1402980f501020e6a07ac05501aa12941e9844881ab000c02a84a706660f4c029839b0772393a05acff1080102061dc899a80ab015402dc2630012097c0fa82c680ab000c1628055035a00247ba82c680ab000c15f82c5030206d4047800900aa0ee404040558012000c15f82c5030213c40878f630c4a0c0c7d38db7008a185c3748360802b0c2466c4003802a10a400a842300060a1c0048015084e035425381628007005406b8015084e000c0a08287094e000c251855b0a7d000e00a8423002a00240018cfd0586401470a8ff30805000e6ab82b700064014064801504e6006620e8e028007152c15b801907a60a1c25184fd00aa122c7f080c904e200542138287050a355c154810f0005015602a8014803300241428015083a3d446eb4015803203d402d837906f605c415a82bb0266081412e85d303c23cec7478f1919ee35847658f37016a05bc01e8015045a0e12099c05b1b6600641398e4301ea0024142805b03de375c4cd803100320dec0b882b505760aa40a7841b07d903560f7817480b705c402d81710a960e6400c80d503de00241638fb8824f0774099821681eb05c400c80f504ee05ec1798db3006e107c12f83d3024e014a07ac17100320ad415d828500120aa40be8dd701ea0bcc20c81471ca20a447478dc1045633da0bac263058d053e0a78e5105223a3c1158dc081eb014c07a80d502e905f60bd83f105e505ee0b8805b02e2006415a800901aa152c0bad01b2009010e02186ea829f32fc6718cef193a335c6668cc9016a053c007417180320ad414384a30b62129a0b2c6731021058e1e9814082c3075c3fb414185e6016a00cc2710031049e1f98e4f033d02be3fe8951129a22440d3894a803300642108287015e129c00c82850012107c1798053024e06c47f980f51eb2397c1eb40af850a) (q (ReplayFast.packedGroup 6 0x246a0ccce311ba6075c3044157964e2c5441e81d71bcd041620c841f020a0b440bc81990386080c55b8abf15a6055c469420383ee0b44187820305a20c620fbc2d1062a273a0e1cc6913c224f46448acf042a2e120ccc2d11676260453788e915ca2cd40eb81950b5e131414c8ef3168105e612e8b2c820b00dc20f84a9040a06140828179033207dc17541998b36066416b417985d607dc0bc4105820a070c11941058b360412101c8f7124625041f182031a5d0c6609f83171712055c5b44317832a1622057c195015d0c564f289c5114a055e2328156861f31b44958b73139e075c14d8309832a16ba12ecb7d18c2276449a813f04b90c0e187830906061f32184c8d1118e0c24462430f957a131c54b430987663622182c4c515890bf617e8303060a34c449084c7120d0c163fd84c70fd50c0e2fa84c50f56132c5f042fd898a2faa17cc4c508e90bde2658d84832313140c842f1898a317a176c4c513ad0bae2cd85230c5e18dc31c85f50c0e171c17584c505ee0bb453a87ab14b50bb617882ec85ef10942c042f18f56099455a42ed83f622fa175ca77119209942628abc85af166c4b2895b1126258c0ca842f0f3908ce2658425153107de2cd81c30a4618bc2fa81f704660b5c17588ed04aa23c2175c7ab099610945a742d78f1e0a2c0ca84cb084a242a119c233099610945a842338f1e0a2c0ca892683ef166c0e185230c72171c31b860703ee08cc265842515b908ce2cd85230c72171c31b86070c5e07ec46d825511c507ee0ca8265098a03bc58d41f795be23740ca826503f62c8a0e1c59b0a4618bc31685b50b56070c0fb823316ee2d8c12ac4650ccd08ce6ed8d2f027e24ba0fbcb6b1a5e31720e1c4cb084a2bea0bcc97712de25d40bc8894833307dc291862d0c7216ac2e38233053635e43c787a9055a13140e1819904a908ce2b58d5d130d07de4c481f7113504164e389bd020a274a0c2c59b006e107c03b80010d0a03dc21282bb041a148c31785f50466061453442bb9de6136c15cc2a3054a0efc82242338a4e18bc31685f50bda083411982b705723dcc62542b99a621eac3fa42b797ca131c6334233963e2c5c698883e841b2fb42638c78829f272444f897b137e259c4e8845f102101de2cd804100ee083453d814f1581083610685230c5a16ac13f81d716fe191449b420d96ea31d41458b2480ef166c106807714f6053e4668ab902f22aba03bc5230c5a16ac119807716ca0a6c58b40778c6e181c31785f5085e3f6c0a7829b00ed08ce6318b1f1a5e2db2106c15f16e901064e4889f12f626fc29289d0806f0ae400081f5056e00dc0208425083608cc106828507860a6403884cd146e290c50488bd147a0aec52542d185a22adc28d8ad285a3147428f8c5280e331ec6268c69085e01c2106c1af097e0832119c2b903ea0adc01b800100821094119828507860a6416884cd0b86173425f8a411476281415d8a4685a30b4451f8a311472280445a82bb14890b462e684c31662319462482cf8a4a31da15dc42f0b7108ce15c8001006e0104212859b04660aec26682c38b86173425f80e710410aee291862f0bc618b415e85c2847b0aec4084041856208f424f8040857b05c415e83e10a820afc703887f08da21f215fc62b12710af643780e712490aee4d989c91c0e227a15cc22f056202e605c82b7884200de51282b1006d03ee4ec89e5130227144dc88a513d2273c23683df01f501061bc804106ea0cf2112c06d15ae2e341128944856b127c7854217842e24620d7c1af18d22cd409f893c8467166c291862f0bc608cc266823f897e1a3a119c1710b85083e11981e5047e083a148c2bb09e207942d3427b98f624f40ca8b8484eb131c42c426b80da340205cc0b9004107060e08abe845708ac4c84269930a132c4c642659ce2065421685c1055d09765638c7d0b1a2cb212bc5ab088d094e23280fa845f01b452b422d939e27644e2842f045508961128b3e8457273c4dc88a512da415c4c0422598e20854648406998e601a46828c82842f30645568c3113722c4410ac13f0b19084e25f8944841f13c4161420d990208344464091812230820d0c1a11452131c52c420d967e315c56b894508be31c20a2cbed187e31dc62d8b25041a24b2053c1450826029405382a50875083609f83e3079907ee1288758836313ac25b8e0f0a6607ec0d8420b959a22040818c4a82bf057c59242078ae212fc30a42038a92144a0eec1dd170906e626281b883db31a462681ed085e31ea0f7c94118a631b43d58c7c8373324c62c8c37191e07bc1ef81b883df251c5a080b3201a31ca0f6cb8503ba01c20dec201037a066e26d819b1de507865708b25032a23820eecb3505362b3a0ecc4c5128d073e32b864f06d6196a0e5cd1d1aee34220dcc5bb0a2506d623283df0c3d048e0918c4c8363110c15341a38316068a0d7cc7b18d2313444185ef159d01260fe8f6f0091069e67a8149030e14da034c0b300d1068e7e785348343133c2648c08816b02d425d84b7001a0d5a0cec53303374024298419198f2132c5f94175882214c20b8d04d0429058e6008c511f7630ba016c197005905062328480823b13ac7078ffd0a6502e60b881250a4618bc31c811d0b6a02e42e3816302ea05020b8c11d017205c20c2c8cd02fb2ae40bdc7ab155d) (ReplayFast.packedGroup 6 0x278203bc037000e01b42cd868501ee109420f820f00ee106412f86d3022205fc2688105029e05140ea81d9097e02d64168abb119e02d455941d98fa62b0a0eac5230c6a17fc8168538828b166c0a2813d15950516291862f0c6a18b42fa85ff0b56051412e81d509821b346b88bf683ab31243d58c64829f053c25f811f899626aa082c0ef020a047c5338a63117e209c05a8a64823f047c7a4862d097e17b45908b191a62210a0bfc001208a07bc1e783c10bf5047e58e8b29107a2c9c58a811f15f50446794811102fe17ea082c97912ea225440080b512ed03be5928b1711c220fc58f80b5832603ba03bc659000f00dc0828077082e02d469684db03b63bcc14c81ef000e056c0dacacf09962a820adc2d102b60b440be84cb17ea24446018b5903ae0c220bec9e5138a26e40da89ae82b72784644827b03aa2e12003c037016a34b426d80771de604140ed841703c612a40ec800702b607b40be41ef857200020f6c59b0532148c265862f15322a5446285e30c92014c15c8a73032a1b5a0bec4cb1525056e54d8ac1119a2b245578aa71f3e18bc31b85e30c0e3da4694836d00a6116415c819514f5001e14c859b000e05f40d584cb0a4618bc31685ab088e2f741ef815b071906ae2658523134226a40d5862e82fb05f4291862d0b56111c2658bd282fb132c4cf40078b3605f40c78f490c5e18b42f185ab04fe111c140803f03a60a5449b8bf7188e137c06f83df071a03ac31082db000d063e44f85230c5e18dc2da85e30c0e269c4df89d10d023da4826881106da19bc22c898d031e1caa0bec59b136630346128f4b0516075c3168b5b0b560a0c0be8d6683b3041405a807703b6105c0ec81ed0996235c0ec8a5f0b36078c29184cb0c5e18dc31c8afb12e22be457f85e30c0e171c0eb8681014605f41328adc83db041403b8417016a076c0ec84cb15ed076652f81e316122c944bd8b17165e23847a581d7200618dc31c80e70c0e171c051817d04ca2b820bec2851d7502d605a80770836015205ac077016a05f20e2caa7098a2aaa0bec41b046502d605a859b020a01dc20b817d0836058e291862f02c607640e2893a83b3132c48381ab12150716263890882c7148c31785e3038a0764265816317c206ae23281aa83b3148c31b86070c5a16ac31785e3041a0b5c5fd8c4b190e0e343408d2f088e0b341b68b8305321164142903a838b148c31685ab007e18bc26282d7098e3dcc5fb877107be0e348018d2f0c4203ac0728b5308de0c8c000417d883605f461484cb17ad05f626284c717a102d603b80b51666106c23a40b580ee106c81f40a3907e132c41b4077820a02d40518077029b01c40a6817d187a07640e285ad0c2607b42628ad883db0b440f681ef03f2131462c41f985a207b409f842f0c4611dc2f241ef93b231f462281d708ca120c14183f70c4507b62628c72838b0b442fa8d8303dd05f61688c3d1862308c48c8c1304a63062038c7c503da06bc038828505320f0a0a6cb35098a2d0203bc037020a02d4051814d00ee02440be41b9925e247c12a892682fb10ac1af800106460aa425482050083166c29180410c5e18b42f185f50b5606640b8817d124a24b412a891c82fb178c3dc83e9004617d407281b902fa2b020dcc15d007e178c2da83e90c420b2c17385cf0b4606e409f8297038a07e20dccc630f3611ba0cccc1b182a244c3d58c0c80ef01dc048c59b0a4618bc2fa85e30b3602442628c3b02b60fa2048c4c50122245a051c0b5020a00dc26d842b05d2028c25183c50331053605a81050b3606e4062c1fb0552148c31785e3018a085c1f582b7098a2c8c5958b1b029a03ba15bc8dd11be236c12ac42f01d9085e1f08b1283f72c245928b1f162e23841ef86310f3a3e8c0a6c14d1ab906e605a859b00ee148c31b86390c0e171c2628b231656239c0fd8ae2818b131458740b5806e108405a80c5026b000434282bb00a9048e1688c2b13c224f46448c4d159e220c0eb8681024617842d58282818b02d408280c5026a06e40e14215842e2d82062c0b50842139205ac037084204142cd80c500021a1415d849f016a148c31785e3042a13140b18c3b1b05085626281f38bc6058c60b8255182102d634280010576108409984210d0a000415d821505ae166c0a381e3056e148c317862d0b6a16ac170813f052e39040f9827101690b8649b825d050a1ab216bc9df098e269a12ec937123a40643fa42158d0a000415d8421042a1a1400082bb08420be2062c421026a0314119c13302af132c2628a9e82672b342638a9a818b04d40ab8421020a04cc0624135826a00da101c4cb098a0bdc5ab828b180104ce2cd8523026618bc31684c50536178c2d581631f0e0bda062c157006e10840628135840604d2062c59b0a4618bc31c85b50b8e031415b829b1bb60ab4060813f04a2227a0abc42102ae297a10acafd098e2cca0abc037084204140ab82f90406014c25182f305c23c9a101c4db07960666284818584b2066a0abcb09163e2b8458b8afd11c20f842d29003098e0e341b385f71666102c20784db085a05346e28536820b00dc08280010d0a109415d8055006e041407b811303c6000434284190576127c0a38425083e166c0c2815705f20c0c291862f0c5a17b417e415785da0c141788157033204fc3f983211bce)))) (q (q (ReplayFast.packedGroup 6 0x22246188941128631f2059cc010996321a04ec00700421a1424f809d00ae02cc2228535054a043c02240578106000414280570102112c650853080af0f641ee8057035a0d146ee81df027502ce0108007093e027434280a78856020e0008627203610fc12182a505b21944231834101060cb204ec419028e02748298beb1ca2030409f84cb121d027620c8147098e131481f890917ca04fc728406792f613344a54021800e008408284eb023a3cf2010c02100ce02cc6498ad91682251c4f58b8f03ae14742c6813f18e6105c2c885ae80cf019c010841b098a0442033c09d0043008405380dd06be108420d842500ce2e1c5c18b7116be1454093406781ca2b44536870f11a21c4c5628acd157a2aac28a8f9f032a0f8403387590dae18dc3ce824f048e0a7430384310ac61162072c5190a4618bc31685b50b5603940758d2f1bb603f449f40eb8a32148c31785870cee18e42e386370c0e18d42ff85e316562ce4473872f161e2c8c0ca902d07c232cc30c82b308b20a7c11340e5990e0a2c59940dd814e008405e80c594fe2b8c1018b82817b02e428c85230e82414c6978203190d02e60ab8acc814f00844c7897f12d6228c05384210836275c2f989cc814f008401bc2f713bd008600383f5004200dc053841b084a1314815864116da29ec3a28b7f16b61b6c29181d707c23e8c317862d0c4203ac07285ab02ed029e0388037804200dc12884c50c82148c31c85c7055a0acc0af81e1032a0a6c4664075898e131481f8bf705162a6a010c021098a2632010c0370042106c262897b12ce27244e885f3113d00de05c806d000e0fd42288627203610fc20b842109de3fb40a3809302d2062424f826d0aca0dcc010803700e3131c2628b52806f094476d8def1dda38e4772828d01ba102408b8437071e042a010c4c71b09001e0038021006e1b242d884e1031a01a41538f7502fd01a604a82590476159410d837f0a1100de0538037000e081c275879900a900de00380a700ea00dc10384eb204e383c29983a1054a113a01bc0a700ea00dc03484c500e1029e05e80a708360bfa05ec007014e02d62758175204d029e03a80a7016a03142fc80ef017a148c31784bf0bea31fc63787ab18a903be25f8b3c818b0dc463c40b5898a12f4632893918920b3c59840a780ea001c048c4eb096e08e41108495062214c4744853280eb001c0e0842109d6409c20b80750a6500de003865909d6409c25b8239092a10642128f508043001c010800103ea00dc36485b109c212640c6840680ef319c4408e07185101066db827103d500860038021037a391411740358932141a010c007004200d4036403794aa001c01ac0491d2d001e01b800700ee056c342803504be05fc26884e70356010405380b502460b4404884bf15ad024625f8c3518ae32441ef8090816b0b444f080fb083605f2053c041000e01dc01b815b006a1a1412f817f09ce06ac2108101024502460eb84650b1501060ad8685006e00d412f817f09ce06ac268800106460aa403b80070b36029c06280910a4618bc2fa80ef0836010405a84bf15722b040bd88cc816b02d4561404181de0d7c2cd85230c5a16ac31a85ff0c5e17d42f18205008212fc15e81988083166c0df8041205a06e46278681110903be077813d827a2a72077c59b0a4618bc31a862d0bc617fc2d580ef097e097465a806510fa1a0462340ef8b36148c31685ab0c6a17fc31785e305f606fc0a68c490d0221fa048c59b0d0a097c0bf84e70356134400081630122106c25f80ee8123024452f417f83de05fc1428fca82c72cc459b8a6b0996148c5808635078a17fc82284d12059031605380070b3600dc0ad803504be1a14000807702c6047c4be81b5031e106c1e281af208a139c06281ab850a0f420c7c59b0356063c4b341b5897e26ca0b1c59b136a27744f189c108ca1552053c0070b3600dc01a815b0d0a01dc21084171cae05fc2688209014e058c09e85230c5e18b40da85e3097e0af20dac6350c5a17fc25f85ab038e30920b1c59b1d4e148c31786350c5a178c2ff85ab037e0af40a6d02d09962ffa053c59b014e32d40d780c5023f119c23689da818b15042f084bf0479029e08f89dc8123148c31a85ff0d0e12fc0328b2e806b01dc01a81c300aa106c0a64035800e19b403b8035000e070c0ad80c5036a15dc24f859b02c6148c20d862f0c5a024405387b90bc60af4310828508da0afc720813f18c506d6003866d000e01dc01a81c3006e056c06281b50b36000419182a9040a058c1af841b012201020dacc27098a30ca062c59b03aa06d420d80c4836b06d452f41d59662131459e41c788da08a422341c3800e070621082fe837f06fc3328282836b148c31a85ff036a2cbc2658afe836b134c8294035800e00d430641af87c226ea0adc077000e01b40d7815b155a2adc5378ac711a62a040da841b038106d603681b482b7001c03b81af038601b40ad841b044a12fc038415b80da071c0ad829b03ba12fc5c641c7967e12fc59a41c380da27a44c8822d083611f20d7c06d05a2105c61e8145029f089425f8110828b01b44f489e512da26044528991139e11b409f81c6820b01b41034077800e01dc212841f0832041407b8101035d041620c841f084a01dc0038179020a1f3c112411183862cd2082c98103ee) (q (ReplayFast.packedGroup 6 0xa4163826319fa0a64000807700b6019400280730a32148c04f82570c5900a6001801100ae016c03280050b36000434285230c5e17d4154814b0052011c02a84cd010627cc5528a9315460aec217871b153901565578aa704aa2ae2023c07b158100a62cd802100021a1429186370c0e18b42f685ab0c5e0aa40a58029008e133403c8055057612fc0df40478bc601740b887b900da18844368c4708da075c2238c4905060a6408c804680bb219c60a8d31181900a603a8066804303cc0d28021050a3f9c069865d0052074202dc065026e146400880010d0a015c03b805b011a12fc4da405b936627244ee811f0229015e0328011000a127c02e800704661a1402b85190d0a000419185230c5e18d431685e30bea17fc2d5805b05f2057401f809d052a027c05384cb10be2f9c08a86bd01620f84233846b08d203a40718bff0a7a02042ed80af1eda0b2420540af885a10cc2188359015a1582053cc2f098e2f4a04fc4cb17dd02762238d452059016e31b86070c5a16ac31785e30a3200fc106809d013e131c02d8881190e075c223828305320464787409f97ee1dc45f280fd10b902766148c2517a2111c77c8390811b132c4d4812713450176008800300ba03cc0d282851fce034c16082c51f863b5202ec00700ca0014008800302960aa402e408389962a5412a8a9680f7132c54c405d8b36148c317862d0b56017203cc4cb00f22f740938bd880f30f7c0768621085e11945f3407580ea132c5f7812717c501d64328c0b1362403a036c0ed085e318c80c886e80cf30fc63a901910e90176119859b00ce1314059805d024e2faa033c59b041a019c059820b0e29019e2638f7317ca09545e84065884e000a02ec59b03e630a202aca31145a28cc5158d82806b14c46918533091a06342e44011800610a40088155004d0046050800308520154001842900da0044275811d011a1252008c035000e00440624035800e004405e40278f9e3232008c07500e1001e17b82d6800b108c001c00700060044010816f000900867b38f75058e0a14049856e800b000c003800500da008436485b109c21134153806914ad0086002806d0042109410a814f00da27944b689cf0a3a0f840a240118006001c00884451e6214d4013841b054a050c04f8414804f001c0b78011800e000c7b380110d9213846df844d00ba009c00082c704b612646cb4027800e000c00886c9089a10b427085b1006a0a341538ffd012a08d411d8e4500da08ac0138c9f00c236da013c007000600446df80350855004600180111eea004400080350006001c163808304c60f3c83b828f004e01ec13784d100ca019c06080b508ca03dc03c84cd104a28dc4a18a4280f3133452540679412133459a40658b9a019c03285dd0a321334161823e80cb190429186350b8617742ff807909860194526407998ca1b6c43f40738c82306c63a8c5b18ee11b408a406780ce03ac25f84c312a9019e03380e50a4e18d42ff84c313da280c8168a00804f00440038035014d004601a800500da085403c8421036e05e401380c103c6044410981b7051a0044057807301b9009e14681e3004d01e601a842b000a001c0018627203610fc3148663012609ac14785650a02118a002c005000500d6001841f00ba106401a405d8016023c04c809b025634b47ba8ea900b201b414682a70ea61cd438c8cdd0cf100d60018007083e3d9c02e86c90b6213842268035054e197c04a82350a12109470a40358002096c01a405d8006001c02e8001084a01dc1478a25058e000403c830a80ef0aec158405d884a0082013cae51676260453788e9032a01ca010c003000a01b40808110800b0ac40cd8ef309b601a2001ceef000e0084000800306260014142840d07860f7415281ad1f4e0b141a9849509d62952008c0ef1371001600380210002197c001c02100060a1415a40038042001c3428083041e027420d8147084a004401385270c5e18b431b85ab0c0e127c001893f122e24a449d851502e5000e2f180f500ee049402e8003000a2b1455e8943105d00162f1858702e631ac62f89cd10e6075c81c819301ce17f4141845907de00140ac405d982e30bc4db874d1555004604e841b093e001c010809d084a1a14041820f0022017207cc4670229017602e84c50169017659d898114de23a45968b11108e075c0c980e71d7a366c7348277025a0a42008c00700421a140418001013a10940a3849f041e0d7c191801101f203ec02e84c51199017602e85190a4e18b42d5803f0c5e178c2628937124a1a5407ec6bd0162045401180e308dd03ee07c8527098a049431786350c6e178c2ff8607047a03ec55c86db105503ee07d887d0e9a21ba07dc6db205e318c62d8511032635c427c845881f3071407c84c5122503e62628c2513661d3460a4011841e004407c84c511c103e62628641107e1b6c58f401192e62c2c46c8b071072004453086ad03ae40e4734842d096503d65918b0f01ea1af207bc92b114a234c48c83e10a3a075c2c540dd81ba2b1a077c9d91032250c4e740eb936a22844e5881512862752072c84316422c3459b80f911c902d649e8c7b18d230ac4a18882813b008404e80e5000e000418980eb05fe02d421540eb887e020c095840281cb001c010809d000203dc32f40dd957e250c41840c198da) (ReplayFast.packedGroup 6 0x1a624b84d91da23e64283403f964a2bb42658afb0bc6106c212806905c600fa027ca67164e1194027860f099611e457d82e3084a01a2027c1d70b3218bc0f88f9f009e2cb4824883c8097012c659406980d2306c037806d145d01be1028cb680db01b42628c2080db000c02c828916f2132c7bc8bcf000a10a402a406b90ca06543f640698c8e000a00ac01510f500e616384db04dd002e2118463007a14a4296800b07fa00e42968ff307fd019e7438cc906523a2a02cc52d0005015e0358b83131a092c5074045843a087c11881fe806b0ce40154027822e00d40d18026806b00d444e8277008a04c4809809503ca3b7475281e71d7d011608b8107031614d201acf19093600d4139904b1b5500d608b80610d86024c08780279bea04646d540158c22064c2428b7a8027000c294800304f20a240d1805700260a1c24d8497000a014c6eb840d008a0ffc82a81cd0916069c2268533006601440dd806107b61e8c0138e5900fa005401a8074804f0104406880100e604fc3f04013850e0a24009808f0132026c31d81b300b23ed4153802680af000c144805705ea001202bc49b061a0cca028c09501260a9a01cc48720c500d601a8039103500ee0c081830a6900660528018807309441248822806b092c124884e8067416411a8019812609b2002c0870016035c002800b0032121c019853302a6015a00cc001051a001424b800b003200cc02980f1064d00ce211800a806301b44d9400b84e20004146852904e6000414680051ef6002c0db80311ff2018404a8093019a087c0a181fd0212351c45d84c5116900c6000800b02260a340028273006600047bd8030806700040db8f7b0f4600cc7d3800100720a3c01a403989d60882019c53309d621e2005c00504e6002c7fc8061007600ac19d809501260334065821f028604e40fe805300ce351c45a84bf1171002e000800b048200ca005c273083e044c000828d000a3dec005803904ce0144230807680a31084000826700a6107c1798327090e14c422e87a300dd00e6000828d082e014c7bd842103620bcc1d1828f007200d633a8219018e00d201cc44109e614cc29a848708860c9c01c80c9015500ce2998ffd0a6100c60db87a3001100a60548fe48017023c04c81b301360a9c089800b01fe009e3d181ce800b09c40138427004e0d0c0138031083200a400084251aae00147f140318052009c029808d04e610941f98dcd033e106400081b70226051c0f187a30062022c028807a806300cc01880851f0641da019c21f030a19d2014c41f004f014c0468029085200641798033013e34ac013841d0a6200160028e148067108c014c05304e602440148ff900c200ec01580950126033406780cb03ca07f40a180671a8e00cc453889103ae22da014c09104e6014c000828d011a027401440519c7613fc82c8532805300040db81e30a52044c3d180a70052106c0a3806907020dec084807900a205843f24069800201a4193804106fe01e204fc121064d027604f80528123014c000828d011a024404f8529014e048404e832707020de48038728814f0bcc215812105de0c9c0138d5707aa3f74299409f811a000421082f3014e027c19340a7a0a20c7c6958364813f009c756409d86fe140c10f40919ff20184130821e81074084052808280331b0c7fc80610126032c00c408d8942021e00085290519020e068826c81030254805406f83d601ba03dc1eb00f3201440588130aae1f8203bc1eb0f4601d63fe84c9102d01ce3ff880310021f8418b880e80df205c263880680db2634408889f12f63acc4e4406b80d609247ca406b92aa09344ef40299a560c7c831802880d338dc28183f880cf072c3c9832502a2385c0a88d211af501964db89cd1146263c759897e80b70b8c180851b1ed235f42f3842d0bfe016c298405d869e12e202dc4d108fd015e20e8db10a61015626d8ef30c8601a4153404989b6189a01ed0490005006e01e801a808f0aa41cf403f963a02c45834035846a09b2017c521000500a671b8508804f0aac27e832680430124100401180de01ac047809b1f6500160498d0a8007000c20e800300220014214802e800b000c2148021004e00140148011006a008409a4035804234041588021034100a601f80908043000c21480110002000c0028021005e00a42708499006900be07981a5050a3f9c16282c11daa00bc0434029804200a401fc0110cbe0002014c00500060044010842702960244014803f097e2a7201fc5270c5a17b4154803f008e132c02a84bf17bd0156265814b097e03b42178be8808f011c13a84c7179634c45e64047982221ac6988c16807f132c25f8bf080530244293862d0bda18bc2fa82a9026600a402e803f0532352c10584c70cd100fe29a842d01da3dac05f40298a3219ac61f8c5b0a46040c1f1862d1a9617b414c8d1f07f5008600880010d0a015c03b813d0006004402b868500520b1c1318cfd053202540f2800100ee06a47b3802100b60194023803f0a32148c31685ab088e01542658be701f22ffa02ac4bf185900fe28c85230c5a16ac31785f50bc60d6c02a84471a96057401f827f052a30946318545190a037c0e983e1022a1af4058840b08e6008c0574055907e2cbc57e8b1f16122cc40eb86bd069609f408c8e64808f000c00880570d0a))) (q (ReplayFast.packedGroup 6 0x6e00c8251098e002400185290016126c0f1852d050e000400d81d71cce020c75b401b898a2fda00cc009000614b41438070802f000c296828702ce0f9420e8187029100260d180030a5a0a1c00080171ff2009c0048271043d00260048003000214b41438017004e10a41398ff9036e017410f802300360062013cff904ce3d9402240239cde37b408c8da48037000c296800b0a52005c7fc8287085206dc24d81e30002091402e821f0036399c0f38e5a80370054125802c803306dc16a8e6f003e131402b4017800614b41438429036e005c01782730f45005e001852d050e10a40db85290016126c0f18001002e006c3d18019000614b41438251098a212a00dc017048a000c29685290016126c0f18026802f000c2968273002d006600a8030802f000c00584250a5a0a1c21481b70f460d7c00685290936078c191800100560814086801b006a0e2c02d8019040a0d7c011861d002e34fc6ac8d0905ba00da011ccd319ca32946578c9d004600fa00cc0030a5a0a1c00080190052106c005807f06160a4a01fc16d2062018c0eb8046806f08141af80b70c3a151c0f48e1f0a9a00dc6878d3901b2084429d8d40806f3f247488e22806b3324733861d03d234d47e48e5a803706dc73781b70f460e2c02d8ded1b4a3adc66c8edf00e6036416e81d703a60a5400d402b800614b414381b70f4600260008008804f09dc0f5400d800614b4139800b000614a401a849b03c614b41438001004e044c01587a3010600340008041003d0036001852d050e14a4005849b004e003401a811300561e8c00081e3066e020c21484c5006e007c6258c87159a040c0eb8491195500de01b89bf187e311c5578b6517b6075c12883b31d6900de01f8c7517ee0ecc01b403f807e27445608b750206075c1288de0807f00dc1d989a715362d4c00e81d704a23342015c00d000210a404b400d8006009c0898529001600d424d81e30a5a0a1c00081b70f4600bc006802b098a00c64178553110d00ae43e855310550036001852d050e000400640278016000c29483311bad009612885b6801f068c3d1400d802a13141c5400b800614b4005805d04e6004a005c0030a521284000c00309ee000402c828900ba00fc02a849d092e001402981e31ece002c0db800d05aa012c0078e8b1cb639bc7338223004e00940158d351d020dbc258402780ce407406a400f800601641448001007e015424e8005001606dc00682d5009600bc029805d09ee0cec27e85331efe0674040823b084a332472d8e6f006239ac02684bf2045002e24e843f0c4e13f4005400d8006015400080490006016402a849703c601741448001007e06dc00681eb000601641448055093a001401f8001004a1b0c0b781470211003600180590512000401f81b700aa12740028f67092e078c029805d004e012c660833b004a017c030802b20ee0034056805102de051c147831b0f7634d472d8e19001e39aa025c00300aa00040244027800601641448055093a001401f80010716009c32784cd005a012c25f87a0804f000c02c8289000200fc0db8055092e078c24e800500ba019408c816f0092051c0f5833b004a018483b80ad00a20a3c0d180271bd2343c6ef800f1ba1019600180590512015424b81e3093a0174032824500d21b0c0f540699b26079c6cc406580060154000806500923692016c02d0fc6206c0ca881c805b00b434688a8807f00fc214800300020284512406584e6016201fc00300ba10a401f8001033606741478693043237fc294405d84e2016202dc06b1091012627f8533046a067201fc0951d62096427485090a0e116c24e8e14807300e401f805d108a012420f8838809300e401f80031ef2014c41f84bf10863dec024884100b620ea02ec039007e131c2108836807320fc03280a30072210c25f883e807301a4228841b09b63bcc2988299031a10b4036803905d20a8c02e844e80db1f9c4198195055e17143038e7080d310a40514065898a2112025cf791ece136c77985310c860c1c284898b043608ec0cd403799de380408d8dba805f00bc214816480030004143849d0a5500be044802f1ef6000a017c003102600dc02980011006022401788090fc22044025880f00ea016c405404b902212fc02d881510163cc426d880d0a620f84216804a806f3de4044402f9022132c2128806803f00dc4eb8077131e0194029802f1146065403c8817036e007c0348ff5136d01a6212812f07a63a2a00fc0e100ee263c4b58079102e0194029803713ae00bc451897f0536161400f89cd083604ba017c427005e27ac0348817051201940298037085204bc0b5406980ca014c01b89d7136e01dc4c78429135a150c16f86030bc602c420e89cc80cb00bc4f5806d085201e440b807b005e27ac03b806d084a14a4296806900c901ee01b807700f2263c4eb881712d6270c061897e80f300bc82489ea80ef00bc32389ea806f108401b40758176406a039c11b06ed00e6696803880df105c21a406d9ef200da034c817082e111420e841907fe0d444eb81b7114626dc094833501ce114a02ac5290005013e0c8820c807f2c9435f834912f201b45338429005e2cb40348b270a3a075c232803f0c26120c0a084d119362bb40008301162a013c0e4805513fd00fe0178b2d1ef200fa036c4bf1651) (q (ReplayFast.packedGroup 4 0xf4139806f034600147fc800d050e002c10f8001001e005c003801f005e09a4011810901b5001e02c8003001200f40028ff904e601bc007801703460a1c005821f0042000400380231a8e042445d80db1151003e0018059050e002422e8662800f000c02c8009007a00141438ff9000200e4139801300de005c0848014800b0024001803d00b214a40378273002600141438001000e099c01980110a660ea411b800f08460cfc017803900860052003c0090842000c294800503d6000400340158fd21f943fd80250fed00362108008800b000c02c8009007a078c1208fa50c4e0012004c00320920022005c00103fe00cc11b853280130004004804f0012000400c80b90012000404b80190012000c294800b093600040598001000614b41438019001a005400f81d70035005600a8197084e2d7a006c0010032007c004800d000614a4005849b03c614b4143801d170629fc5ab8b8705ca0a8200ec019001200041f3801f001a000c294800b0936078c00e8197059a221c150882e803b0064004800101720024000809700320024000801f000614a4005849b0036075c059401b800614a4005849b03c614b414380011cce00ec04182d303d6334c13b81a3003900660048001000e002400c801b032e000404b401b898e002400d84c51535) (ReplayFast.packedGroup 0 0xb209c402c80030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23764 : (runProg 6 (evenMask 217) (s23764,get4 s23764 0) p23764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h52 h54 h64 h84 h89 h90 h94 h108 h114 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u63 := (R u127 Z3211 127)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s23764 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4754 u84 84) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1074 u81 81) u93 93),(R (R Z5229 u93 93) u114 114),(R (R Z1074 u81 81) u93 93),(R (R Z1074 u81 81) u93 93)⟩,⟨(R (R (R Z2239 u105 105) u108 108) u123 123),Z5744,(R (R (R Z2239 u105 105) u108 108) u123 123),(R (R (R Z2239 u105 105) u108 108) u123 123)⟩,⟨Z3758,(R (R Z7283 u44 44) u108 108),Z3758,Z3758⟩⟩,⟨⟨Z293,(R Z4891 u114 114),Z293,Z293⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5441 u91 91),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R Z2635 u52 52),Z5848,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R Z4064 u91 91),(R (R Z7464 u44 44) u108 108),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨Z493,Z4997,Z493,Z493⟩,⟨Z1773,(R Z5538 u93 93),Z1773,Z1773⟩,⟨Z2914,Z6889,Z2914,Z2914⟩,⟨(R (R Z4345 u91 91) u114 114),(R Z7754 u28 28),(R (R Z4345 u91 91) u114 114),(R (R Z4345 u91 91) u114 114)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5113 u84 84) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u110 Z1968 110),(R Z5639 u114 114),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3445,Z7069,Z3445,Z3445⟩,(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z5256,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5771,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3835,Z7311,Z3835,Z3835⟩⟩,⟨⟨(R u71 Z328 71),(R Z4917 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1564,(R Z5462 u91 91),Z1564,Z1564⟩,⟨(R (R Z2715 u84 84) u114 114),Z6733,(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,⟨Z4112,(R Z7520 u52 52),Z4112,Z4112⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5026,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1817,(R Z5562 u93 93),Z1817,Z1817⟩,⟨Z3071,Z6927,Z3071,Z3071⟩,⟨(R Z4382 u93 93),(R (R Z7808 u44 44) u108 108),(R Z4382 u93 93),(R Z4382 u93 93)⟩⟩,⟨⟨Z790,(R Z5139 u84 84),Z790,Z790⟩,⟨(R u71 Z2018 71),Z5667,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3522,Z7120,Z3522,Z3522⟩,Z4632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4821 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),Z5288,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u127 Z2435 127),Z5797,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3881,(R (R Z7360 u28 28) u52 52),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z344 7),(R Z4953 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5488 u91 91) u114 114),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6779,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R (R Z4166 u84 84) u114 114),(R (R Z7608 u44 44) u108 108),(R (R Z4166 u84 84) u114 114),(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨Z621,Z5049,Z621,Z621⟩,⟨(R Z1868 u108 108),(R Z5584 u93 93),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3325,(R (R Z6978 u44 44) u108 108),Z3325,Z3325⟩,Z4444⟩,⟨⟨(R u1 Z817 1),(R Z5161 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2064,(R Z5695 u114 114),Z2064,Z2064⟩,⟨Z3615,(R (R (R Z7168 u44 44) u52 52) u108 108),Z3615,Z3615⟩,(R Z4684 u114 114)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4855,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1224,(R (R Z5421 u91 91) u93 93),Z1224,Z1224⟩,⟨(R u110 Z2495 110),Z5821,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z4006,(R Z7413 u28 28),Z4006,Z4006⟩⟩,⟨⟨Z440,(R (R Z4973 u93 93) u114 114),Z440,Z440⟩,⟨Z1724,(R (R Z5515 u93 93) u114 114),Z1724,Z1724⟩,⟨(R u127 Z2856 127),(R (R Z6846 u28 28) u52 52),(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨Z4228,(R (R Z7714 u44 44) u108 108),Z4228,Z4228⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z5092 u84 84) u91 91),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1925,Z5615,Z1925,Z1925⟩,⟨Z3384,(R (R (R Z7032 u44 44) u52 52) u108 108),Z3384,Z3384⟩,Z4486⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),(R (R Z5181 u84 84) u114 114),(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,⟨(R u57 Z2089 57),Z5722,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3707,Z7216,Z3707,Z3707⟩,(R Z4733 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4758 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,(R Z5233 u93 93),Z1079,Z1079⟩,⟨Z2310,Z5750,Z2310,Z2310⟩,⟨Z3763,Z7294,Z3763,Z3763⟩⟩,⟨⟨Z297,Z4896,Z297,Z297⟩,⟨(R u90 Z1436 90),(R Z5447 u91 91),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2646,(R Z5855 u114 114),Z2646,Z2646⟩,⟨Z4074,(R Z7472 u52 52),Z4074,Z4074⟩⟩,⟨⟨Z514,(R Z5006 u114 114),Z514,Z514⟩,⟨Z1788,(R (R Z5545 u93 93) u114 114),Z1788,Z1788⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z6897 u44 44) u108 108),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨(R Z4353 u91 91),(R (R (R Z7763 u28 28) u44 44) u108 108),(R Z4353 u91 91),(R Z4353 u91 91)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5119 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1986 7),Z5645,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3454,Z7074,Z3454,Z3454⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4801 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),Z5266,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5776 u114 114),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3841,(R Z7322 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R u71 Z332 71),Z4924,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1606,(R Z5469 u91 91),Z1606,Z1606⟩,⟨Z2719,Z6748,Z2719,Z2719⟩,⟨(R (R Z4132 u84 84) u91 91),(R (R Z7542 u44 44) u108 108),(R (R Z4132 u84 84) u91 91),(R (R Z4132 u84 84) u91 91)⟩⟩,⟨⟨Z575,Z5033,Z575,Z575⟩,⟨Z1825,(R Z5568 u93 93),Z1825,Z1825⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z6934,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩,⟨(R (R Z4400 u93 93) u114 114),(R (R Z7814 u44 44) u108 108),(R (R Z4400 u93 93) u114 114),(R (R Z4400 u93 93) u114 114)⟩⟩,⟨⟨Z798,(R Z5143 u84 84),Z798,Z798⟩,⟨(R u71 Z2023 71),Z5680,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3547,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3547,Z3547⟩,(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4828,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1193,Z5295,Z1193,Z1193⟩,⟨(R u127 Z2443 127),(R Z5803 u114 114),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨(R Z3915 u91 91),(R Z7375 u52 52),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4958 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1666 1),(R (R Z5494 u91 91) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z6789 u44 44) u108 108),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨(R Z4180 u84 84),(R (R Z7627 u44 44) u108 108),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩,⟨⟨(R (R Z651 u73 73) u93 93),(R (R Z5058 u84 84) u91 91),(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,⟨Z1873,(R Z5592 u114 114),Z1873,Z1873⟩,⟨Z3339,(R Z6990 u52 52),Z3339,Z3339⟩,Z4450⟩,⟨⟨Z877,(R (R Z5166 u84 84) u114 114),Z877,Z877⟩,⟨Z2072,Z5705,Z2072,Z2072⟩,⟨Z3620,Z7177,Z3620,Z3620⟩,Z4695⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1231 u84 84),(R (R (R Z5425 u91 91) u93 93) u114 114),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2515 57),(R Z5826 u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4022,(R Z7421 u52 52),Z4022,Z4022⟩⟩,⟨⟨Z455,(R Z4977 u93 93),Z455,Z455⟩,⟨Z1740,(R Z5522 u93 93),Z1740,Z1740⟩,⟨(R u127 Z2860 127),(R (R Z6865 u44 44) u108 108),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨(R (R Z4316 u91 91) u93 93),(R (R Z7727 u44 44) u108 108),(R (R Z4316 u91 91) u93 93),(R (R Z4316 u91 91) u93 93)⟩⟩,⟨⟨Z705,(R (R Z5098 u84 84) u91 91),Z705,Z705⟩,⟨Z1931,Z5623,Z1931,Z1931⟩,⟨Z3390,Z7045,Z3390,Z3390⟩,Z4502⟩,⟨⟨Z973,(R Z5188 u84 84),Z973,Z973⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5728,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3713,(R (R Z7234 u44 44) u108 108),Z3713,Z3713⟩,Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4762 u84 84) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z5243,Z1103,Z1103⟩,⟨(R u110 Z2323 110),Z5758,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3784,Z7298,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z319 71),(R Z4904 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z5451 u91 91),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R (R Z2663 u113 113) u123 123),Z5864,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,⟨Z4092,(R (R Z7485 u44 44) u108 108),Z4092,Z4092⟩⟩,⟨⟨(R Z541 u73 73),Z5010,(R Z541 u73 73),(R Z541 u73 73)⟩,⟨Z1797,(R Z5549 u93 93),Z1797,Z1797⟩,⟨(R u57 Z2945 57),Z6918,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4358 u91 91),(R (R Z7772 u44 44) u108 108),(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩,⟨⟨Z770,(R Z5125 u84 84),Z770,Z770⟩,⟨(R u7 Z1993 7),Z5655,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3489,(R Z7080 u52 52),Z3489,Z3489⟩,(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4811 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R Z5271 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2403,Z5781,Z2403,Z2403⟩,⟨Z3860,(R Z7330 u52 52),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z336 7),Z4928,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5476 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2735,(R Z6762 u52 52),Z2735,Z2735⟩,⟨(R Z4142 u84 84),(R Z7576 u52 52),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨Z586,Z5038,Z586,Z586⟩,⟨Z1847,(R (R Z5573 u93 93) u114 114),Z1847,Z1847⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6939,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨(R Z4412 u93 93),(R (R Z7827 u44 44) u108 108),(R Z4412 u93 93),(R Z4412 u93 93)⟩⟩,⟨⟨Z804,(R Z5150 u84 84),Z804,Z804⟩,⟨Z2043,Z5684,Z2043,Z2043⟩,⟨Z3579,(R Z7150 u52 52),Z3579,Z3579⟩,Z4663⟩⟩,⟨⟨⟨Z162,Z4836,Z162,Z162⟩,⟨Z1200,(R Z5300 u114 114),Z1200,Z1200⟩,⟨Z2454,Z5808,Z2454,Z2454⟩,⟨(R Z3978 u84 84),(R (R (R Z7393 u44 44) u52 52) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4963 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1692 65),(R Z5500 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,Z6807,Z2825,Z2825⟩,⟨(R Z4200 u93 93),(R Z7646 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨Z657,(R Z5065 u84 84),Z657,Z657⟩,⟨Z1903,Z5600,Z1903,Z1903⟩,⟨Z3355,(R Z6996 u28 28),Z3355,Z3355⟩,Z4462⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u114 114),(R (R Z5172 u84 84) u114 114),(R (R (R Z913 u81 81) u84 84) u114 114),(R (R (R Z913 u81 81) u84 84) u114 114)⟩,⟨Z2076,(R Z5711 u114 114),Z2076,Z2076⟩,⟨Z3642,(R (R Z7184 u44 44) u108 108),Z3642,Z3642⟩,Z4702⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4879,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u89 Z1316 89) 90),(R Z5431 u91 91),(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,⟨(R u57 Z2522 57),Z5833,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z4033,(R Z7442 u52 52),Z4033,Z4033⟩⟩,⟨⟨(R Z464 u26 26),Z4986,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1756,(R Z5528 u93 93),Z1756,Z1756⟩,⟨(R u127 Z2868 127),Z6875,(R u127 Z2868 127),(R u127 Z2868 127)⟩,⟨(R Z4326 u91 91),(R (R (R Z7737 u28 28) u44 44) u108 108),(R Z4326 u91 91),(R Z4326 u91 91)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5104 u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u54 Z1940 54),Z5629,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3424,Z7056,Z3424,Z3424⟩,(R Z4531 u114 114)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5211 u91 91),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u110 Z2180 110),Z5734,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3722,(R Z7248 u28 28),Z3722,Z3722⟩,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4766 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5250,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z5766,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3823,(R (R Z7303 u44 44) u108 108),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z324 71),(R Z4909 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,(R Z5457 u91 91),Z1553,Z1553⟩,⟨Z2698,Z6715,Z2698,Z2698⟩,⟨Z4102,Z7503,Z4102,Z4102⟩⟩,⟨⟨Z547,Z5019,Z547,Z547⟩,⟨Z1813,(R Z5555 u93 93),Z1813,Z1813⟩,⟨(R u57 Z3022 57),(R Z6922 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4364 u91 91),(R (R (R Z7792 u44 44) u52 52) u108 108),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩,⟨⟨Z778,(R Z5130 u84 84),Z778,Z778⟩,⟨(R u71 Z2010 71),Z5660,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3509,(R (R Z7103 u44 44) u108 108),Z3509,Z3509⟩,Z4616⟩⟩,⟨⟨⟨Z87,(R Z4816 u93 93),Z87,Z87⟩,⟨(R u71 Z1167 71),(R Z5279 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2427 u63 63),(R Z5790 u114 114),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3864,(R Z7351 u52 52),Z3864,Z3864⟩⟩,⟨⟨(R u7 Z340 7),Z4933,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1640,(R (R Z5482 u91 91) u114 114),Z1640,Z1640⟩,⟨(R (R Z2769 u118 118) u125 125),Z6767,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨(R Z4154 u84 84),(R Z7586 u52 52),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩,⟨⟨(R Z597 u108 108),(R Z5043 u114 114),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1860,(R Z5578 u93 93),Z1860,Z1860⟩,⟨Z3317,(R (R Z6955 u44 44) u108 108),Z3317,Z3317⟩,⟨Z4428,(R (R Z7843 u44 44) u108 108),Z4428,Z4428⟩⟩,⟨⟨Z808,(R Z5155 u84 84),Z808,Z808⟩,⟨Z2053,Z5690,Z2053,Z2053⟩,⟨Z3595,(R Z7156 u52 52),Z3595,Z3595⟩,(R Z4676 u114 114)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4849,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1212,Z5310,Z1212,Z1212⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5814,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨(R Z3994 u93 93),Z7404,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4969 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1714,(R Z5506 u91 91),Z1714,Z1714⟩,⟨Z2852,(R (R Z6835 u44 44) u108 108),Z2852,Z2852⟩,⟨Z4214,(R (R (R Z7693 u28 28) u44 44) u108 108),Z4214,Z4214⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5071 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1920,Z5606,Z1920,Z1920⟩,⟨Z3375,(R (R Z7012 u44 44) u108 108),Z3375,Z3375⟩,Z4474⟩,⟨⟨Z928,(R Z5176 u84 84),Z928,Z928⟩,⟨Z2080,Z5717,Z2080,Z2080⟩,⟨Z3654,(R (R Z7198 u44 44) u108 108),Z3654,Z3654⟩,Z4714⟩⟩,⟨⟨⟨Z285,Z4885,Z285,Z285⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5436 u91 91),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5840 u114 114),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z4044,(R (R Z7451 u28 28) u52 52),Z4044,Z4044⟩⟩,⟨⟨(R u90 Z482 90),Z4991,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R Z1762 u114 114),(R Z5533 u93 93),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u54 Z2881 54),(R (R Z6880 u44 44) u108 108),(R u54 Z2881 54),(R u54 Z2881 54)⟩,⟨(R Z4338 u91 91),(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5108 u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u110 Z1955 110),Z5634,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3430,Z7061,Z3430,Z3430⟩,Z4540⟩,⟨⟨Z1046,(R Z5218 u91 91),Z1046,Z1046⟩,⟨(R Z2210 u44 44),(R Z5739 u114 114),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3739,(R (R Z7268 u44 44) u108 108),Z3739,Z3739⟩,Z4747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4755 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1075 u81 81) u93 93),(R Z5230 u93 93),(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5745,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3759,(R (R Z7287 u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨Z294,(R Z4892 u114 114),Z294,Z294⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5443 u91 91),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2637 u52 52),Z5850,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z4066 u93 93),(R Z7466 u52 52),(R Z4066 u93 93),(R Z4066 u93 93)⟩⟩,⟨⟨Z503,Z4998,Z503,Z503⟩,⟨Z1779,(R Z5539 u93 93),Z1779,Z1779⟩,⟨Z2923,(R Z6891 u28 28),Z2923,Z2923⟩,⟨(R (R Z4346 u91 91) u114 114),(R (R (R Z7755 u28 28) u44 44) u108 108),(R (R Z4346 u91 91) u114 114),(R (R Z4346 u91 91) u114 114)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5115 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1973 u118 118),(R Z5640 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3446,Z7070,Z3446,Z3446⟩,Z4570⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4781,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R Z5262 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5772,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3837,(R (R Z7316 u44 44) u108 108),Z3837,Z3837⟩⟩,⟨⟨(R u71 Z329 71),(R Z4918 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u127 Z1588 127),(R Z5464 u91 91),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6738 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z4114,(R (R Z7529 u28 28) u52 52),Z4114,Z4114⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5027,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1818,(R Z5563 u93 93),Z1818,Z1818⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z6928 u44 44) u108 108),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z4386 u93 93),(R Z7810 u52 52),(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩,⟨⟨Z794,(R Z5140 u84 84),Z794,Z794⟩,⟨(R u71 Z2019 71),Z5668,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3524,Z7121,Z3524,Z3524⟩,Z4636⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4822 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),Z5290,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u127 Z2437 127),Z5798,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3895,Z7365,Z3895,Z3895⟩⟩,⟨⟨(R u71 Z361 71),(R Z4954 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5490 u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6780,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R (R Z4168 u84 84) u114 114),(R (R Z7614 u44 44) u108 108),(R (R Z4168 u84 84) u114 114),(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨(R (R Z646 u73 73) u93 93),Z5051,(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨(R Z1869 u108 108),Z5587,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3328,(R Z6980 u52 52),Z3328,Z3328⟩,(R Z4446 u114 114)⟩,⟨⟨(R u1 Z823 1),(R Z5162 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2067,(R Z5696 u114 114),Z2067,Z2067⟩,⟨Z3616,Z7173,Z3616,Z3616⟩,(R Z4686 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4856,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1228,(R (R Z5422 u91 91) u93 93),Z1228,Z1228⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5823 u114 114),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z4010,Z7416,Z4010,Z4010⟩⟩,⟨⟨Z444,(R Z4974 u93 93),Z444,Z444⟩,⟨Z1726,(R Z5518 u93 93),Z1726,Z1726⟩,⟨Z2857,(R (R Z6852 u44 44) u108 108),Z2857,Z2857⟩,⟨(R Z4232 u114 114),(R (R Z7719 u44 44) u108 108),(R Z4232 u114 114),(R Z4232 u114 114)⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z5093 u84 84) u91 91),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u54 Z1927 54),Z5618,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3385,Z7037,Z3385,Z3385⟩,(R Z4490 u114 114)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R Z5183 u84 84),(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,⟨(R u57 Z2095 57),Z5725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3708,Z7221,Z3708,Z3708⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4759 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u54 Z1080 54),Z5235,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5754,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3764,Z7295,Z3764,Z3764⟩⟩,⟨⟨Z298,Z4898,Z298,Z298⟩,⟨Z1439,(R (R Z5448 u91 91) u114 114),Z1439,Z1439⟩,⟨Z2649,(R Z5857 u114 114),Z2649,Z2649⟩,⟨Z4082,(R (R Z7479 u44 44) u108 108),Z4082,Z4082⟩⟩,⟨⟨Z515,Z5007,Z515,Z515⟩,⟨Z1793,(R Z5546 u93 93),Z1793,Z1793⟩,⟨(R Z2929 u128 128),Z6901,(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨(R Z4355 u91 91),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R Z4355 u91 91),(R Z4355 u91 91)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5120 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1987 7),Z5647,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3470,Z7075,Z3470,Z3470⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4807 u91 91) u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),Z5268,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z2396 110),(R Z5777 u114 114),(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3854,Z7324,Z3854,Z3854⟩⟩,⟨⟨(R u71 Z333 71),Z4925,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1614,(R Z5470 u91 91),Z1614,Z1614⟩,⟨(R u54 Z2725 54),Z6751,(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨(R (R Z4134 u84 84) u93 93),(R (R Z7548 u44 44) u108 108),(R (R Z4134 u84 84) u93 93),(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨Z578,Z5034,Z578,Z578⟩,⟨Z1831,(R Z5569 u93 93),Z1831,Z1831⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),(R Z6936 u28 28),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩,⟨(R Z4403 u93 93),(R (R Z7819 u44 44) u108 108),(R Z4403 u93 93),(R Z4403 u93 93)⟩⟩,⟨⟨Z800,(R Z5144 u84 84),Z800,Z800⟩,⟨Z2030,(R Z5681 u114 114),Z2030,Z2030⟩,⟨Z3572,(R (R Z7141 u44 44) u108 108),Z3572,Z3572⟩,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4832 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1195,Z5296,Z1195,Z1195⟩,⟨(R u127 Z2444 127),(R Z5804 u114 114),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3939,Z7378,Z3939,Z3939⟩⟩,⟨⟨(R u71 Z365 71),(R Z4959 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u1 Z1669 1),(R (R Z5495 u91 91) u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6791 u52 52),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R Z4182 u84 84),(R (R (R Z7628 u44 44) u52 52) u108 108),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨Z652,(R (R Z5059 u84 84) u93 93),Z652,Z652⟩,⟨Z1879,Z5593,Z1879,Z1879⟩,⟨Z3351,(R Z6992 u28 28),Z3351,Z3351⟩,Z4454⟩,⟨⟨(R Z885 u26 26),(R Z5168 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2073,Z5708,Z2073,Z2073⟩,⟨Z3632,(R Z7178 u28 28),Z3632,Z3632⟩,Z4698⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4865,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1232,(R (R Z5427 u91 91) u93 93),Z1232,Z1232⟩,⟨(R u57 Z2516 57),Z5829,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z4024,(R (R Z7430 u44 44) u108 108),Z4024,Z4024⟩⟩,⟨⟨Z458,Z4979,Z458,Z458⟩,⟨Z1743,(R Z5524 u93 93),Z1743,Z1743⟩,⟨(R u127 Z2862 127),(R Z6867 u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R Z4318 u91 91),(R (R (R Z7728 u44 44) u52 52) u108 108),(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5099 u84 84) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u54 Z1934 54),Z5625,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3413,(R (R Z7049 u44 44) u108 108),Z3413,Z3413⟩,Z4506⟩,⟨⟨Z976,(R Z5190 u84 84),Z976,Z976⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5729,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3715,Z7241,Z3715,Z3715⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R Z4763 u84 84),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1105,Z5244,Z1105,Z1105⟩,⟨(R u110 Z2325 110),Z5759,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3786,Z7299,Z3786,Z3786⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4906 u84 84) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z5454 u91 91),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R Z2664 u123 123),Z5866,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨(R Z4098 u114 114),Z7489,(R Z4098 u114 114),(R Z4098 u114 114)⟩⟩,⟨⟨(R (R Z543 u73 73) u91 91),(R Z5015 u114 114),(R (R Z543 u73 73) u91 91),(R (R Z543 u73 73) u91 91)⟩,⟨Z1799,(R Z5551 u93 93),Z1799,Z1799⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z6919,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨(R Z4359 u91 91),(R (R Z7778 u44 44) u108 108),(R Z4359 u91 91),(R Z4359 u91 91)⟩⟩,⟨⟨Z771,(R Z5127 u84 84),Z771,Z771⟩,⟨(R u7 Z1995 7),Z5656,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3500,(R (R Z7091 u44 44) u108 108),Z3500,Z3500⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4813 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),Z5272,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2405,Z5783,Z2405,Z2405⟩,⟨Z3861,(R (R Z7339 u44 44) u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z337 7),Z4930,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5477 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2761,Z6764,Z2761,Z2761⟩,⟨(R Z4143 u84 84),Z7581,(R Z4143 u84 84),(R Z4143 u84 84)⟩⟩,⟨⟨Z593,Z5039,Z593,Z593⟩,⟨Z1848,(R (R Z5574 u93 93) u114 114),Z1848,Z1848⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6941,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨(R Z4414 u93 93),(R (R (R Z7828 u44 44) u52 52) u108 108),(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩,⟨⟨Z805,(R (R Z5151 u84 84) u114 114),Z805,Z805⟩,⟨Z2044,(R Z5687 u114 114),Z2044,Z2044⟩,⟨Z3589,Z7151,Z3589,Z3589⟩,Z4666⟩⟩,⟨⟨⟨Z163,(R Z4843 u114 114),Z163,Z163⟩,⟨Z1203,(R Z5301 u114 114),Z1203,Z1203⟩,⟨Z2463,Z5809,Z2463,Z2463⟩,⟨Z3984,Z7398,Z3984,Z3984⟩⟩,⟨⟨(R u71 Z369 71),(R Z4964 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1698 65),(R Z5501 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2826,(R (R Z6814 u44 44) u108 108),Z2826,Z2826⟩,⟨Z4204,(R (R Z7650 u28 28) u52 52),Z4204,Z4204⟩⟩,⟨⟨Z663,(R Z5066 u84 84),Z663,Z663⟩,⟨Z1905,(R Z5602 u114 114),Z1905,Z1905⟩,⟨Z3357,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3357,Z3357⟩,Z4464⟩,⟨⟨Z919,(R Z5173 u84 84),Z919,Z919⟩,⟨Z2077,Z5712,Z2077,Z2077⟩,⟨Z3644,(R Z7186 u52 52),Z3644,Z3644⟩,Z4704⟩⟩,⟨⟨⟨Z268,Z4880,Z268,Z268⟩,⟨(R u90 (R u89 Z1317 89) 90),(R Z5432 u91 91),(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,⟨(R u57 Z2524 57),Z5835,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4034,(R Z7444 u28 28),Z4034,Z4034⟩⟩,⟨⟨(R u90 Z478 90),Z4987,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R Z1759 u114 114),(R Z5529 u93 93),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u127 Z2869 127),(R Z6876 u52 52),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨(R Z4328 u91 91),(R (R Z7739 u28 28) u52 52),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5105 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1951,Z5630,Z1951,Z1951⟩,⟨Z3425,(R Z7058 u28 28),Z3425,Z3425⟩,(R Z4532 u114 114)⟩,⟨⟨Z1023,(R Z5212 u91 91),Z1023,Z1023⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z5735,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3733,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3733,Z3733⟩,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4771,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5251,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5768 u114 114),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3824,Z7307,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z325 71),(R Z4913 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1554,(R (R Z5458 u91 91) u114 114),Z1554,Z1554⟩,⟨Z2700,Z6716,Z2700,Z2700⟩,⟨Z4108,(R (R Z7508 u44 44) u108 108),Z4108,Z4108⟩⟩,⟨⟨Z548,Z5022,Z548,Z548⟩,⟨Z1814,(R Z5556 u93 93),Z1814,Z1814⟩,⟨(R u57 Z3032 57),Z6923,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4372 u93 93),(R (R Z7799 u44 44) u108 108),(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩,⟨⟨Z779,(R (R Z5132 u84 84) u114 114),Z779,Z779⟩,⟨(R u71 Z2012 71),Z5661,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3512,(R Z7105 u52 52),Z3512,Z3512⟩,(R Z4627 u114 114)⟩⟩,⟨⟨⟨Z88,(R Z4817 u93 93),Z88,Z88⟩,⟨(R u71 Z1169 71),Z5281,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2428,Z5793,Z2428,Z2428⟩,⟨Z3866,(R Z7353 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u7 Z341 7),Z4934,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1649,(R Z5484 u91 91),Z1649,Z1649⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),(R Z6769 u28 28),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,⟨(R Z4158 u84 84),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩,⟨⟨(R Z598 u108 108),(R Z5044 u114 114),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1863,(R Z5579 u93 93),Z1863,Z1863⟩,⟨Z3319,(R Z6957 u52 52),Z3319,Z3319⟩,⟨Z4434,(R (R (R Z7844 u44 44) u52 52) u108 108),Z4434,Z4434⟩⟩,⟨⟨Z809,(R Z5157 u84 84),Z809,Z809⟩,⟨Z2059,Z5691,Z2059,Z2059⟩,⟨Z3596,(R (R Z7163 u44 44) u108 108),Z3596,Z3596⟩,(R Z4678 u114 114)⟩⟩,⟨⟨⟨Z189,Z4852,Z189,Z189⟩,⟨Z1217,(R (R Z5418 u91 91) u93 93),Z1217,Z1217⟩,⟨(R u110 Z2482 110),(R Z5817 u114 114),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨(R Z3996 u93 93),(R (R Z7407 u44 44) u108 108),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4970 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1717,(R Z5509 u93 93),Z1717,Z1717⟩,⟨(R u127 Z2853 127),(R Z6837 u52 52),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨Z4216,(R (R Z7695 u28 28) u52 52),Z4216,Z4216⟩⟩,⟨⟨Z680,(R (R Z5089 u84 84) u91 91),Z680,Z680⟩,⟨Z1921,(R Z5611 u114 114),Z1921,Z1921⟩,⟨Z3376,(R Z7014 u52 52),Z3376,Z3376⟩,Z4476⟩,⟨⟨Z932,(R (R Z5178 u84 84) u114 114),Z932,Z932⟩,⟨Z2081,(R Z5719 u114 114),Z2081,Z2081⟩,⟨Z3665,(R Z7200 u52 52),Z3665,Z3665⟩,Z4716⟩⟩,⟨⟨⟨Z289,Z4886,Z289,Z289⟩,⟨Z1358,(R (R Z5437 u91 91) u114 114),Z1358,Z1358⟩,⟨Z2613,(R Z5841 u114 114),Z2613,Z2613⟩,⟨(R Z4050 u84 84),Z7454,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u90 Z485 90),Z4992,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1763 u114 114),(R Z5535 u93 93),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2888,Z6884,Z2888,Z2888⟩,⟨(R Z4340 u91 91),(R (R Z7746 u28 28) u52 52),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5109 u84 84) u93 93) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u110 Z1961 110),Z5635,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3434,Z7063,Z3434,Z3434⟩,Z4546⟩,⟨⟨Z1053,(R Z5219 u91 91),Z1053,Z1053⟩,⟨(R Z2212 u44 44),(R Z5740 u114 114),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3741,(R Z7270 u52 52),Z3741,Z3741⟩,Z4748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4756 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5231 u93 93),Z1076,Z1076⟩,⟨(R (R Z2241 u105 105) u123 123),Z5747,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3760,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3760,Z3760⟩⟩,⟨⟨Z295,Z4894,Z295,Z295⟩,⟨(R u90 Z1432 90),(R Z5444 u91 91),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R Z2638 u52 52),(R Z5853 u114 114),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨(R Z4068 u93 93),Z7469,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨Z509,Z4999,Z509,Z509⟩,⟨Z1782,(R Z5540 u93 93),Z1782,Z1782⟩,⟨(R (R Z2925 u118 118) u128 128),Z6892,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,⟨(R (R Z4347 u91 91) u114 114),(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R Z4347 u91 91) u114 114),(R (R Z4347 u91 91) u114 114)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5116 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1981 7),(R Z5641 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3451,(R Z7072 u28 28),Z3451,Z3451⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4782,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1137 7),Z5264,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z5774 u114 114),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3839,(R Z7318 u52 52),Z3839,Z3839⟩⟩,⟨⟨(R u71 Z330 71),(R Z4919 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u127 Z1589 127),(R Z5465 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2717 u84 84),(R (R Z6744 u44 44) u108 108),(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z4116,(R (R Z7535 u44 44) u108 108),Z4116,Z4116⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5030 u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1819,(R (R Z5566 u93 93) u114 114),Z1819,Z1819⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6932,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨(R Z4392 u93 93),(R (R Z7812 u44 44) u108 108),(R Z4392 u93 93),(R Z4392 u93 93)⟩⟩,⟨⟨Z796,(R Z5141 u84 84),Z796,Z796⟩,⟨(R u71 Z2021 71),Z5669,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3545,(R (R Z7124 u44 44) u108 108),Z3545,Z3545⟩,Z4642⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4823 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R Z5292 u114 114),Z1182,Z1182⟩,⟨(R u127 Z2439 127),Z5800,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3899,Z7370,Z3899,Z3899⟩⟩,⟨⟨(R u71 Z362 71),(R Z4955 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5491 u91 91),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6782,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨(R Z4170 u84 84),(R (R Z7619 u44 44) u108 108),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨(R Z649 u93 93),Z5052,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1870 u108 108),Z5588,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3333,Z6985,Z3333,Z3333⟩,(R Z4447 u114 114)⟩,⟨⟨(R u1 Z830 1),(R Z5163 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2068,Z5698,Z2068,Z2068⟩,⟨Z3618,Z7174,Z3618,Z3618⟩,(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5423 u91 91) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2509 57),(R Z5824 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4014,Z7417,Z4014,Z4014⟩⟩,⟨⟨Z447,(R Z4975 u93 93),Z447,Z447⟩,⟨Z1729,(R Z5519 u93 93),Z1729,Z1729⟩,⟨Z2858,(R (R Z6859 u44 44) u108 108),Z2858,Z2858⟩,⟨Z4240,(R Z7721 u52 52),Z4240,Z4240⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z5094 u84 84) u91 91),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1928,(R Z5619 u114 114),Z1928,Z1928⟩,⟨Z3386,Z7038,Z3386,Z3386⟩,Z4494⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5185 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u57 Z2099 57),(R Z5726 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3710,(R (R Z7223 u44 44) u108 108),Z3710,Z3710⟩,(R Z4736 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4760 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5755 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3773,Z7296,Z3773,Z3773⟩⟩,⟨⟨(R u7 Z317 7),Z4899,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5449 u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R (R Z2660 u113 113) u123 123),(R Z5858 u114 114),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,⟨Z4086,(R (R Z7483 u44 44) u108 108),Z4086,Z4086⟩⟩,⟨⟨Z519,Z5008,Z519,Z519⟩,⟨Z1794,(R Z5547 u93 93),Z1794,Z1794⟩,⟨(R (R Z2930 u118 118) u128 128),Z6902,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,⟨(R Z4356 u91 91),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z4356 u91 91),(R Z4356 u91 91)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5121 u84 84) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1990 7),Z5648,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3471,Z7077,Z3471,Z3471⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4809 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),Z5269,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2401,Z5779,Z2401,Z2401⟩,⟨Z3858,Z7327,Z3858,Z3858⟩⟩,⟨⟨Z334,Z4926,Z334,Z334⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5471 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2726 54),(R Z6754 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨(R (R Z4136 u84 84) u93 93),(R (R Z7557 u44 44) u108 108),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨Z583,(R Z5036 u114 114),Z583,Z583⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5570 u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z6937,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩,⟨(R Z4408 u93 93),(R (R Z7823 u44 44) u108 108),(R Z4408 u93 93),(R Z4408 u93 93)⟩⟩,⟨⟨Z801,(R Z5145 u84 84),Z801,Z801⟩,⟨Z2041,Z5682,Z2041,Z2041⟩,⟨Z3574,Z7146,Z3574,Z3574⟩,Z4658⟩⟩,⟨⟨⟨Z159,Z4834,Z159,Z159⟩,⟨Z1197,(R Z5298 u114 114),Z1197,Z1197⟩,⟨(R u127 Z2446 127),(R Z5805 u114 114),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3974,(R (R Z7379 u44 44) u108 108),Z3974,Z3974⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4960 u91 91) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1672 1),(R (R Z5496 u91 91) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6802 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4184 u84 84),(R (R Z7639 u44 44) u108 108),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨Z653,(R Z5063 u84 84),Z653,Z653⟩,⟨Z1894,Z5594,Z1894,Z1894⟩,⟨Z3352,(R Z6993 u28 28),Z3352,Z3352⟩,Z4456⟩,⟨⟨(R Z888 u26 26),(R Z5169 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2074,Z5709,Z2074,Z2074⟩,⟨Z3635,Z7179,Z3635,Z3635⟩,Z4699⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4870 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1233 u84 84),(R (R Z5428 u91 91) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u57 Z2518 57),Z5830,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4026 u114 114),Z7437,(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩,⟨⟨(R Z461 u26 26),Z4982,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1749,(R Z5525 u93 93),Z1749,Z1749⟩,⟨(R u127 Z2865 127),(R (R Z6870 u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R Z4320 u91 91),(R Z7730 u52 52),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5100 u84 84) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u54 Z1936 54),(R Z5626 u114 114),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3415,Z7054,Z3415,Z3415⟩,Z4518⟩,⟨⟨Z982,(R (R Z5208 u91 91) u93 93),Z982,Z982⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5732 u114 114),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3716,(R (R Z7244 u44 44) u108 108),Z3716,Z3716⟩,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4764 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5247,Z1114,Z1114⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z5762 u114 114),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3789,Z7300,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4907 u84 84) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5455 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2665 u113 113) u123 123),Z5869,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,⟨(R Z4099 u114 114),(R (R Z7497 u44 44) u108 108),(R Z4099 u114 114),(R Z4099 u114 114)⟩⟩,⟨⟨(R (R Z545 u73 73) u91 91),Z5017,(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,⟨Z1803,(R Z5552 u93 93),Z1803,Z1803⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4360 u91 91),(R (R Z7783 u44 44) u108 108),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩,⟨⟨Z774,(R Z5128 u84 84),Z774,Z774⟩,⟨(R u7 Z1996 7),(R Z5657 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3501,Z7099,Z3501,Z3501⟩,Z4610⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4814 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z5273,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2423,Z5784,Z2423,Z2423⟩,⟨Z3862,(R Z7341 u52 52),Z3862,Z3862⟩⟩,⟨⟨(R u7 Z338 7),(R Z4931 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1637,(R Z5478 u91 91),Z1637,Z1637⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),Z6765,(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,⟨(R Z4146 u84 84),Z7583,(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨(R Z594 u108 108),Z5040,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1850,(R (R Z5575 u93 93) u114 114),Z1850,Z1850⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z6942 u44 44) u108 108),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨(R Z4416 u93 93),(R (R Z7829 u44 44) u108 108),(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩,⟨⟨Z806,(R Z5153 u84 84),Z806,Z806⟩,⟨Z2047,Z5688,Z2047,Z2047⟩,⟨Z3591,Z7153,Z3591,Z3591⟩,Z4668⟩⟩,⟨⟨⟨Z164,Z4845,Z164,Z164⟩,⟨Z1205,Z5307,Z1205,Z1205⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5811,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨(R Z3990 u91 91),Z7399,(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4967 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z5503 u91 91),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2848,(R Z6816 u52 52),Z2848,Z2848⟩,⟨Z4206,(R (R Z7674 u44 44) u108 108),Z4206,Z4206⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5067 u84 84) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1914,Z5604,Z1914,Z1914⟩,⟨Z3372,(R Z7007 u52 52),Z3372,Z3372⟩,Z4470⟩,⟨⟨Z922,(R Z5174 u84 84),Z922,Z922⟩,⟨Z2078,Z5713,Z2078,Z2078⟩,⟨Z3651,(R Z7192 u28 28),Z3651,Z3651⟩,Z4710⟩⟩,⟨⟨⟨Z269,(R Z4883 u114 114),Z269,Z269⟩,⟨(R u90 (R u89 Z1322 89) 90),(R Z5434 u91 91),(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,⟨Z2530,(R Z5838 u114 114),Z2530,Z2530⟩,⟨Z4038,(R Z7446 u28 28),Z4038,Z4038⟩⟩,⟨⟨(R u90 Z480 90),Z4988,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1760,(R Z5530 u93 93),Z1760,Z1760⟩,⟨Z2874,(R (R Z6878 u44 44) u108 108),Z2874,Z2874⟩,⟨(R Z4330 u91 91),(R Z7742 u28 28),(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5106 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u110 Z1952 110),(R Z5632 u114 114),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3427,Z7059,Z3427,Z3427⟩,Z4534⟩,⟨⟨Z1032,(R Z5214 u91 91),Z1032,Z1032⟩,⟨Z2189,Z5736,Z2189,Z2189⟩,⟨Z3735,(R (R Z7261 u44 44) u108 108),Z3735,Z3735⟩,(R Z4745 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4777,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5252 u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5769,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3830,Z7308,Z3830,Z3830⟩⟩,⟨⟨(R u71 Z326 71),(R Z4914 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1556,(R Z5460 u91 91),Z1556,Z1556⟩,⟨Z2709,(R (R Z6727 u44 44) u108 108),Z2709,Z2709⟩,⟨Z4110,(R Z7510 u52 52),Z4110,Z4110⟩⟩,⟨⟨Z551,(R Z5023 u114 114),Z551,Z551⟩,⟨Z1815,(R Z5559 u93 93),Z1815,Z1815⟩,⟨(R u57 Z3033 57),Z6924,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4374 u93 93),(R Z7801 u52 52),(R Z4374 u93 93),(R Z4374 u93 93)⟩⟩,⟨⟨Z780,(R Z5133 u84 84),Z780,Z780⟩,⟨(R u71 Z2013 71),Z5664,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3519,Z7110,Z3519,Z3519⟩,(R Z4628 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4819 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),Z5283,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u127 Z2430 127),Z5794,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3868,(R Z7357 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u7 Z342 7),Z4935,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1653 u94 94),(R Z5485 u91 91),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6770,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨(R Z4160 u84 84),(R (R Z7595 u28 28) u52 52),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩,⟨⟨Z605,(R Z5045 u114 114),Z605,Z605⟩,⟨(R Z1865 u108 108),(R Z5581 u93 93),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3321,Z6963,Z3321,Z3321⟩,⟨Z4440,(R (R (R Z7849 u44 44) u52 52) u108 108),Z4440,Z4440⟩⟩,⟨⟨Z810,(R Z5158 u84 84),Z810,Z810⟩,⟨Z2061,(R Z5693 u114 114),Z2061,Z2061⟩,⟨Z3613,(R Z7165 u52 52),Z3613,Z3613⟩,(R Z4680 u114 114)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4853 u114 114),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1222,(R (R Z5419 u91 91) u93 93),Z1222,Z1222⟩,⟨(R u110 Z2484 110),Z5818,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3998,(R Z7409 u52 52),Z3998,Z3998⟩⟩,⟨⟨(R u1 Z398 1),(R Z4971 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1720,(R Z5510 u93 93),Z1720,Z1720⟩,⟨Z2854,(R Z6839 u28 28),Z2854,Z2854⟩,⟨Z4224,(R (R Z7701 u44 44) u108 108),Z4224,Z4224⟩⟩,⟨⟨(R u110 Z682 110),(R (R Z5090 u84 84) u91 91),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1923,Z5613,Z1923,Z1923⟩,⟨Z3378,(R (R Z7018 u44 44) u108 108),Z3378,Z3378⟩,Z4478⟩,⟨⟨Z938,(R (R Z5179 u84 84) u114 114),Z938,Z938⟩,⟨Z2082,Z5720,Z2082,Z2082⟩,⟨Z3668,Z7203,Z3668,Z3668⟩,Z4722⟩⟩,⟨⟨⟨Z290,(R Z4889 u114 114),Z290,Z290⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5439 u91 91),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2632,Z5845,Z2632,Z2632⟩,⟨Z4056,(R (R Z7457 u44 44) u108 108),Z4056,Z4056⟩⟩,⟨⟨(R u90 Z486 90),Z4994,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1764 u114 114),(R (R Z5536 u93 93) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2910,Z6887,Z2910,Z2910⟩,⟨(R Z4342 u91 91),(R (R (R Z7750 u28 28) u44 44) u108 108),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5111 u84 84) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1963,Z5636,Z1963,Z1963⟩,⟨Z3437,(R (R Z7064 u44 44) u108 108),Z3437,Z3437⟩,Z4548⟩,⟨⟨(R (R Z1070 u81 81) u93 93),(R Z5223 u93 93),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨(R (R (R Z2236 u105 105) u108 108) u123 123),(R Z5741 u114 114),(R (R (R Z2236 u105 105) u108 108) u123 123),(R (R (R Z2236 u105 105) u108 108) u123 123)⟩,⟨Z3756,(R (R Z7274 u44 44) u108 108),Z3756,Z3756⟩,(R Z4751 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4757 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R Z5232 u93 93),Z1077,Z1077⟩,⟨Z2295,Z5748,Z2295,Z2295⟩,⟨Z3762,Z7293,Z3762,Z3762⟩⟩,⟨⟨Z296,Z4895,Z296,Z296⟩,⟨(R u90 Z1433 90),(R Z5446 u91 91),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2645,(R Z5854 u114 114),Z2645,Z2645⟩,⟨Z4072,(R (R Z7470 u44 44) u108 108),Z4072,Z4072⟩⟩,⟨⟨Z512,Z5003,Z512,Z512⟩,⟨Z1787,(R Z5544 u93 93),Z1787,Z1787⟩,⟨(R (R Z2926 u118 118) u128 128),Z6894,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,⟨(R (R Z4348 u91 91) u114 114),(R (R Z7761 u28 28) u52 52),(R (R Z4348 u91 91) u114 114),(R (R Z4348 u91 91) u114 114)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5118 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1984 7),Z5644,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3452,Z7073,Z3452,Z3452⟩,Z4578⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4799 u91 91) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),Z5265,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5775 u114 114),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3840,Z7320,Z3840,Z3840⟩⟩,⟨⟨(R u71 Z331 71),(R Z4922 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z5467 u91 91) u114 114),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R (R Z2718 u84 84) u114 114),(R Z6746 u52 52),(R (R Z2718 u84 84) u114 114),(R (R Z2718 u84 84) u114 114)⟩,⟨(R (R Z4130 u84 84) u91 91),(R Z7537 u52 52),(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨Z573,Z5031,Z573,Z573⟩,⟨Z1822,(R Z5567 u93 93),Z1822,Z1822⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6933,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨(R Z4396 u93 93),(R (R (R Z7813 u44 44) u52 52) u108 108),(R Z4396 u93 93),(R Z4396 u93 93)⟩⟩,⟨⟨Z797,(R (R Z5142 u84 84) u114 114),Z797,Z797⟩,⟨(R u71 Z2022 71),(R Z5674 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3546,(R Z7126 u52 52),Z3546,Z3546⟩,Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4824 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1187,Z5294,Z1187,Z1187⟩,⟨(R u127 Z2441 127),(R Z5802 u114 114),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨(R Z3903 u84 84),(R (R Z7373 u44 44) u108 108),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4957 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1663 1),(R Z5492 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z6783 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨(R Z4178 u84 84),(R (R Z7623 u44 44) u108 108),(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩,⟨⟨(R (R Z650 u73 73) u93 93),Z5054,(R (R Z650 u73 73) u93 93),(R (R Z650 u73 73) u93 93)⟩,⟨Z1871,Z5590,Z1871,Z1871⟩,⟨Z3337,(R (R Z6988 u44 44) u108 108),Z3337,Z3337⟩,(R Z4448 u114 114)⟩,⟨⟨Z864,(R Z5165 u84 84),Z864,Z864⟩,⟨Z2070,Z5703,Z2070,Z2070⟩,⟨Z3619,Z7175,Z3619,Z3619⟩,Z4694⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4862 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1230 u84 84),(R (R Z5424 u91 91) u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2512 57),(R Z5825 u114 114),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4018,(R (R Z7419 u44 44) u108 108),Z4018,Z4018⟩⟩,⟨⟨Z453,(R Z4976 u93 93),Z453,Z453⟩,⟨Z1735,(R Z5521 u93 93),Z1735,Z1735⟩,⟨(R u127 Z2859 127),(R Z6861 u52 52),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨Z4248,(R (R Z7723 u44 44) u108 108),Z4248,Z4248⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5096 u84 84) u91 91) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u54 Z1930 54),Z5622,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3388,(R Z7043 u28 28),Z3388,Z3388⟩,Z4498⟩,⟨⟨Z971,(R Z5187 u84 84),Z971,Z971⟩,⟨Z2136,Z5727,Z2136,Z2136⟩,⟨Z3712,(R Z7225 u52 52),Z3712,Z3712⟩,(R Z4737 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4761 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5241 u114 114),Z1088,Z1088⟩,⟨(R (R Z2320 u46 46) u61 61),Z5757,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3776,(R Z7297 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z318 71),Z4901,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1461,(R Z5450 u91 91),Z1461,Z1461⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z5860 u114 114),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,⟨Z4090,(R (R (R Z7484 u44 44) u52 52) u108 108),Z4090,Z4090⟩⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z5009,(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,⟨Z1796,(R Z5548 u93 93),Z1796,Z1796⟩,⟨(R u57 Z2940 57),(R (R Z6913 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4357 u91 91),Z7769,(R Z4357 u91 91),(R Z4357 u91 91)⟩⟩,⟨⟨Z758,(R Z5124 u84 84),Z758,Z758⟩,⟨(R u7 Z1992 7),Z5650,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3472,(R (R Z7078 u44 44) u108 108),Z3472,Z3472⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4810 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z5270,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2402,Z5780,Z2402,Z2402⟩,⟨Z3859,(R (R Z7328 u44 44) u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z335 7),Z4927,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5475 u91 91) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2729 54),(R (R Z6760 u44 44) u108 108),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨(R Z4138 u84 84),(R (R (R Z7562 u44 44) u52 52) u108 108),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨Z584,Z5037,Z584,Z584⟩,⟨Z1845,(R (R Z5572 u93 93) u114 114),Z1845,Z1845⟩,⟨(R u127 Z3257 127),Z6938,(R u127 Z3257 127),(R u127 Z3257 127)⟩,⟨(R Z4409 u93 93),(R Z7825 u52 52),(R Z4409 u93 93),(R Z4409 u93 93)⟩⟩,⟨⟨Z803,(R Z5146 u84 84),Z803,Z803⟩,⟨Z2042,Z5683,Z2042,Z2042⟩,⟨Z3575,(R (R Z7148 u44 44) u108 108),Z3575,Z3575⟩,Z4662⟩⟩,⟨⟨⟨Z161,Z4835,Z161,Z161⟩,⟨Z1199,(R Z5299 u114 114),Z1199,Z1199⟩,⟨Z2449,Z5807,Z2449,Z2449⟩,⟨Z3976,(R (R Z7384 u44 44) u108 108),Z3976,Z3976⟩⟩,⟨⟨(R u71 Z367 71),(R Z4962 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1689 65),(R (R Z5497 u91 91) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6804 u52 52),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R Z4196 u91 91),(R Z7641 u52 52),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩,⟨⟨Z654,(R Z5064 u84 84),Z654,Z654⟩,⟨Z1900,Z5599,Z1900,Z1900⟩,⟨Z3353,(R Z6995 u28 28),Z3353,Z3353⟩,Z4458⟩,⟨⟨(R u90 Z907 90),(R Z5170 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2075,Z5710,Z2075,Z2075⟩,⟨Z3639,Z7183,Z3639,Z3639⟩,Z4700⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4877 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1234 u84 84),(R (R Z5429 u91 91) u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u57 Z2521 57),Z5832,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z4030,(R (R Z7440 u44 44) u108 108),Z4030,Z4030⟩⟩,⟨⟨Z462,(R Z4985 u114 114),Z462,Z462⟩,⟨Z1753,(R (R Z5526 u93 93) u114 114),Z1753,Z1753⟩,⟨(R u127 Z2866 127),(R (R Z6874 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R Z4322 u91 91),(R Z7735 u28 28),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5102 u84 84) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1937,Z5628,Z1937,Z1937⟩,⟨Z3422,Z7055,Z3422,Z3422⟩,Z4526⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5210 u91 91),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5733,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3719,(R Z7246 u52 52),Z3719,Z3719⟩,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4765 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1123 u94 94),Z5248,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5765,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3818,Z7302,Z3818,Z3818⟩⟩,⟨⟨(R u71 Z322 71),(R Z4908 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z5456 u91 91),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2697,Z6713,Z2697,Z2697⟩,⟨(R Z4100 u114 114),(R Z7499 u52 52),(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩,⟨⟨Z546,Z5018,Z546,Z546⟩,⟨Z1805,(R (R Z5553 u93 93) u114 114),Z1805,Z1805⟩,⟨(R u57 Z3021 57),Z6921,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4362 u91 91),(R (R Z7787 u44 44) u108 108),(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩,⟨⟨Z777,(R Z5129 u84 84),Z777,Z777⟩,⟨(R u71 Z2007 71),Z5659,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3505,Z7100,Z3505,Z3505⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4815 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z5275,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2424 u63 63),Z5786,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3863,(R (R Z7349 u44 44) u108 108),Z3863,Z3863⟩⟩,⟨⟨(R u7 Z339 7),Z4932,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1638,(R Z5479 u91 91),Z1638,Z1638⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),Z6766,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,⟨(R Z4150 u84 84),(R (R Z7584 u44 44) u108 108),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨(R Z596 u108 108),(R Z5042 u114 114),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1856,(R Z5577 u93 93),Z1856,Z1856⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6947,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨Z4422,(R (R (R Z7838 u44 44) u52 52) u108 108),Z4422,Z4422⟩⟩,⟨⟨Z807,(R Z5154 u84 84),Z807,Z807⟩,⟨Z2048,Z5689,Z2048,Z2048⟩,⟨Z3593,(R (R Z7154 u44 44) u108 108),Z3593,Z3593⟩,(R Z4675 u114 114)⟩⟩,⟨⟨⟨Z185,Z4846,Z185,Z185⟩,⟨Z1210,Z5308,Z1210,Z1210⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5812,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨(R Z3992 u91 91),Z7400,(R Z3992 u91 91),(R Z3992 u91 91)⟩⟩,⟨⟨Z386,(R Z4968 u93 93),Z386,Z386⟩,⟨Z1712,(R Z5504 u91 91),Z1712,Z1712⟩,⟨(R Z2850 u63 63),(R (R Z6825 u44 44) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4212,(R (R (R Z7683 u44 44) u52 52) u108 108),Z4212,Z4212⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5069 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1919,Z5605,Z1919,Z1919⟩,⟨Z3373,Z7009,Z3373,Z3373⟩,Z4472⟩,⟨⟨Z926,(R Z5175 u84 84),Z926,Z926⟩,⟨Z2079,Z5714,Z2079,Z2079⟩,⟨Z3653,Z7195,Z3653,Z3653⟩,Z4712⟩⟩,⟨⟨⟨Z270,Z4884,Z270,Z270⟩,⟨(R u90 Z1328 90),(R Z5435 u91 91),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u54 Z2566 54),(R Z5839 u114 114),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z4042,(R (R (R Z7449 u28 28) u44 44) u108 108),Z4042,Z4042⟩⟩,⟨⟨Z481,Z4989,Z481,Z481⟩,⟨(R Z1761 u114 114),(R Z5532 u93 93),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2878,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2878,Z2878⟩,⟨(R Z4334 u91 91),(R Z7743 u28 28),(R Z4334 u91 91),(R Z4334 u91 91)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5107 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1954,Z5633,Z1954,Z1954⟩,⟨Z3428,Z7060,Z3428,Z3428⟩,Z4535⟩,⟨⟨Z1044,(R (R Z5216 u91 91) u114 114),Z1044,Z1044⟩,⟨Z2207,(R Z5738 u114 114),Z2207,Z2207⟩,⟨Z3737,Z7265,Z3737,Z3737⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4778 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5254,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z5770,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3833,Z7309,Z3833,Z3833⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4915 u84 84) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1559,(R Z5461 u91 91),Z1559,Z1559⟩,⟨(R (R Z2714 u84 84) u114 114),Z6732,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z4111,(R (R Z7518 u44 44) u108 108),Z4111,Z4111⟩⟩,⟨⟨Z557,Z5024,Z557,Z557⟩,⟨Z1816,(R (R Z5560 u93 93) u114 114),Z1816,Z1816⟩,⟨(R u57 Z3034 57),Z6925,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4380 u93 93),(R (R Z7804 u44 44) u108 108),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩,⟨⟨Z783,(R Z5138 u84 84),Z783,Z783⟩,⟨(R u71 Z2016 71),(R Z5666 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3521,(R (R Z7114 u44 44) u108 108),Z3521,Z3521⟩,Z4631⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4820 u93 93) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5286 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u127 Z2433 127),(R Z5796 u114 114),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3875,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3875,Z3875⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4952 u91 91) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5486 u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6775 u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4162 u84 84),(R (R Z7601 u44 44) u108 108),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨Z609,Z5048,Z609,Z609⟩,⟨(R Z1866 u108 108),(R Z5582 u93 93),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3323,(R (R Z6967 u44 44) u108 108),Z3323,Z3323⟩,⟨Z4442,(R (R (R Z7851 u44 44) u52 52) u108 108),Z4442,Z4442⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5159 u84 84) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2062,(R Z5694 u114 114),Z2062,Z2062⟩,⟨Z3614,(R (R Z7167 u44 44) u108 108),Z3614,Z3614⟩,(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4854,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1223,(R (R Z5420 u91 91) u93 93),Z1223,Z1223⟩,⟨Z2489,Z5820,Z2489,Z2489⟩,⟨Z4002,Z7412,Z4002,Z4002⟩⟩,⟨⟨(R u1 Z402 1),(R Z4972 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1723,(R Z5513 u93 93),Z1723,Z1723⟩,⟨Z2855,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2855,Z2855⟩,⟨Z4226,(R (R Z7708 u44 44) u108 108),Z4226,Z4226⟩⟩,⟨⟨Z689,(R (R Z5091 u84 84) u91 91),Z689,Z689⟩,⟨Z1924,Z5614,Z1924,Z1924⟩,⟨Z3382,(R Z7020 u52 52),Z3382,Z3382⟩,Z4482⟩,⟨⟨Z940,(R (R Z5180 u84 84) u114 114),Z940,Z940⟩,⟨(R u57 Z2086 57),Z5721,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3689,(R (R Z7211 u44 44) u108 108),Z3689,Z3689⟩,Z4724⟩⟩,⟨⟨⟨Z292,(R Z4890 u114 114),Z292,Z292⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5440 u91 91),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R Z2634 u52 52),Z5847,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z4062 u91 91),Z7461,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨(R Z488 u73 73),(R Z4996 u114 114),(R Z488 u73 73),(R Z488 u73 73)⟩,⟨Z1770,(R Z5537 u93 93),Z1770,Z1770⟩,⟨Z2911,Z6888,Z2911,Z2911⟩,⟨(R Z4344 u91 91),(R (R Z7752 u28 28) u52 52),(R Z4344 u91 91),(R Z4344 u91 91)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5112 u84 84) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u110 Z1965 110),(R Z5638 u114 114),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3439,Z7068,Z3439,Z3439⟩,Z4554⟩,⟨⟨(R Z1073 u93 93),(R Z5228 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R (R Z2238 u105 105) u108 108) u123 123),Z5743,(R (R (R Z2238 u105 105) u108 108) u123 123),(R (R (R Z2238 u105 105) u108 108) u123 123)⟩,⟨Z3757,(R Z7276 u52 52),Z3757,Z3757⟩,(R (R Z4753 u84 84) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23764 ok23764)
