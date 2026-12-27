import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s37067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 1071939182069088278) (lf 57349)) (node (lf 18143888236565) (lf 702645110525100056) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179870104141854) (lf 112162668986444) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 120410684874907) (lf 13289062470) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 352267) (lf 810731504870522904) (lf 118759604551716) (lf 352267)) (node (lf 8264866511433774596240) (lf 10201251864) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 1612345848116068390) (lf 972852292208590856) (lf 1612345848116068390) (lf 1612345848116068390))) (node (node (lf 14026940557) (lf 102266796335158) (lf 104465953521726) (lf 14026940557)) (node (lf 26941055082509) (lf 9150611967044938924060) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495239061920104460) (lf 14227783764) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 747674510937079820) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 1080980467862077524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 20669964308) (lf 105565196386356) (lf 20669964308) (lf 20669964308)) (node (lf 8855446076609772716176) (lf 9150666047623862812768) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3424537) (lf 855765300040679444) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597573) (lf 3424597) (lf 7674755346455666966554) (lf 1597573)) (node (lf 87971467526284) (lf 810731501582188568) (lf 87971467526284) (lf 87971467526284)) (node (lf 1581121) (lf 136354073100408) (lf 1581121) (lf 1581121)) (node (lf 123160269373598) (lf 6124949611188743929864) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 112711552868493) (lf 10200743947) (lf 7969849215037097885734) (lf 112711552868493)) (node (lf 55528894341157) (lf 126454038577176) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 128656282927176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642343) (lf 972878683709308936) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161207443) (lf 14631256075) (lf 1071978769453793374) (lf 14161207443)) (node (lf 4228243499) (lf 119859251085356) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 15705210964) (lf 6375989319) (lf 6375989319)) (node (lf 16712130745) (lf 972878683977744396) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330573015638421454868) (lf 704523) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015777091735) (lf 1080983769416859700) (lf 105015777091735) (lf 105015777091735)) (node (lf 118761551708308) (lf 131956831289446) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309861) (lf 828750302432985110) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 8191147090228696973344) (lf 2483134469)) (node (lf 10671579287) (lf 981890282084106264) (lf 10671579287) (lf 10671579287)) (node (lf 177026338701379) (lf 8412616123096857378880) (lf 177026338701379) (lf 177026338701379)) (node (lf 123710025179297) (lf 7969660047360073564168) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 385055) (lf 10470088732) (lf 7305703380186586021930) (lf 385055)) (node (lf 127005875364007) (lf 98966515908636) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098123534344) (lf 9150620998433449492552) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1071985919098699946) (lf 936823496263729160) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117108257235091) (lf 1026926277485690944) (lf 7674755370644922777670) (lf 117108257235091)) (node (lf 62126769446959) (lf 1053954474534076460) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 15301640278) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293443) (lf 972854492306014220) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 1117015861950873696) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719541) (lf 981890284097372214) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882121) (lf 9395535884) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244337) (lf 8191102048734865047574) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3424633) (lf 891800694129475616) (lf 1630343)) (node (lf 87045020344130017658339344) (lf 9150503878454858579992) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295867593) (lf 1008926176184107072) (lf 14295867593) (lf 14295867593)) (node (lf 15772442819) (lf 7674539163777948139528) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695919) (lf 102266661404683) (lf 999900284157935664) (lf 1695919)) (node (lf 102815948431523) (lf 116558702215196) (lf 102815948431523) (lf 102815948431523)) (node (lf 113813212455107) (lf 9150593979034708475980) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317645164718) (lf 675616916899020812) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7822230220957885309074) (lf 13422362635) (lf 972891875701358672) (lf 7822230220957885309074)) (node (lf 12953460881) (lf 123156845821996) (lf 12953460881) (lf 12953460881)) (node (lf 132505178595529) (lf 1080990369036763238) (lf 132505178595529) (lf 132505178595529)) (node (lf 3162383) (lf 8191075026037589147668) (lf 3162383) (lf 3162383))) (node (node (lf 87421711769747) (lf 15436144742) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526425) (lf 8855464076158700388406) (lf 12953526425) (lf 12953526425)) (node (lf 136903762026697) (lf 108861718052886) (lf 136903762026697) (lf 136903762026697)) (node (lf 3350935) (lf 7305766419586253045782) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3293515) (lf 8191102050933888303130) (lf 548869)) (node (lf 1279039888305635348) (lf 8855139800492854706200) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405487) (lf 13691732044) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410617757850) (lf 114361960628286) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1400971) (lf 900803497418096664) (lf 972886377069330468) (lf 1400971)) (node (lf 8265006124671490523280) (lf 8486511163792654336024) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 56630687899719) (lf 1053954476413124680) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 7674593206973476683784) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879587985) (lf 100064618528822) (lf 999907981276201030) (lf 11879587985)) (node (lf 1351106279510409228) (lf 126454307012636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082829) (lf 8486511196778003169364) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859763) (lf 7305676342096147333132) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 14227767307) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12349513906) (lf 112162266251316) (lf 12349513906) (lf 12349513906)) (node (lf 14698569923) (lf 8855473108646722584676) (lf 14698569923) (lf 14698569923)) (node (lf 3195163) (lf 891794097059708948) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3359063) (lf 936836688792289312) (lf 1597575)) (node (lf 4228128799) (lf 8855247886883911794712) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 128658162794596) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 7453115184498247565320) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 102265051471900) (lf 7969885243834116915238) (lf 112711552966797)) (node (lf 1368103) (lf 9150666008041444212760) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 128657491820616) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 7674701293364533772296) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220629) (lf 126456320548966) (lf 7969885257028256448574) (lf 1220629)) (node (lf 11879702699) (lf 7822284272944942678060) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 15705260118) (lf 14027448519) (lf 14027448519)) (node (lf 2040049) (lf 7453376395475658784780) (lf 2040049) (lf 2040049))) (node (node (lf 88520954929301) (lf 15705260043) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802102669463) (lf 8486529193584326639668) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 16644915320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 720658410730946582) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122437) (lf 3457383) (lf 936849888300892192) (lf 1122437)) (node (lf 14966579351) (lf 1053947876122034200) (lf 14966579351) (lf 14966579351)) (node (lf 1859779) (lf 112163071557696) (lf 1859779) (lf 1859779)) (node (lf 15101272273) (lf 6124994647185017716744) (lf 15101272273) (lf 15101272273))) (node (node (lf 1187975) (lf 900814492534374444) (lf 972878685991010346) (lf 1187975)) (node (lf 12416508041) (lf 8486367050803601473564) (lf 12416508041) (lf 12416508041)) (node (lf 13490512009) (lf 15705112648) (lf 13490512009) (lf 13490512009)) (node (lf 13503521126143398363182) (lf 999873891047030792) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 86321931657349) (lf 12885426187) (lf 7969930297422576746566) (lf 86321931657349)) (node (lf 11216124826914795126800) (lf 1053958872580653100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395921) (lf 1917014) (lf 53331750395921) (lf 53331750395921)) (node (lf 3482023) (lf 6124994653782087483412) (lf 3482023) (lf 3482023))) (node (node (lf 119307817394313) (lf 1035953267681312868) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526455) (lf 109963377180726) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 114358605185036) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391797) (lf 7305676347593705472022) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 8191291205416773091360) (lf 9740205138888510980100)) (node (lf 88521357631641) (lf 8412670144302153367576) (lf 88521357631641) (lf 88521357631641)) (node (lf 14295834757) (lf 14631305280) (lf 14295834757) (lf 14295834757)) (node (lf 23891607653) (lf 828750301493461000) (lf 23891607653) (lf 23891607653))) (node (node (lf 2214731789) (lf 98965106901044) (lf 7969849220534656024624) (lf 2214731789)) (node (lf 129204361715875) (lf 10469687324) (lf 129204361715875) (lf 129204361715875)) (node (lf 129206375243971) (lf 1053968770332934220) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856913457) (lf 7674539165976971395084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 1026932871938015243) (lf 1071978764487688286) (lf 1237015)) (node (lf 12282405043) (lf 9150620983040286703660) (lf 12282405043) (lf 12282405043)) (node (lf 114912724066449) (lf 1917146) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293455) (lf 8191102047635353419796) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 136355146457208) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276715) (lf 9150666024534118629430) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622395033) (lf 91270202834976) (lf 123709622395033) (lf 123709622395033)) (node (lf 3506497) (lf 7674737329858134196246) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 7674638252865355120666) (lf 286739)) (node (lf 88521223397525) (lf 7379472332187444281368) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309487) (lf 14228602964) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690001951) (lf 118760812511306) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 80999653353768227677749252) (lf 119856968171531) (lf 118754235842596) (lf 80999653353768227677749252)) (node (lf 2886000675) (lf 123155503644696) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 8265096218100487585864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 6494019600652427411464) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1812111379) (lf 12214919222) (lf 111063023288394) (lf 1812111379)) (node (lf 96768634470540) (lf 131951865233436) (lf 96768634470540) (lf 96768634470540)) (node (lf 1695823) (lf 123159530176596) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 8191120057635816423436) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346069) (lf 125353386082390) (lf 48929945346069) (lf 48929945346069)) (node (lf 12349513876) (lf 8855392017465150701620) (lf 12349513876) (lf 12349513876)) (node (lf 22817734741) (lf 1117021365750136932) (lf 22817734741) (lf 22817734741)) (node (lf 3440925) (lf 8191327227616722354196) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3342687) (lf 7305658338692754096160) (lf 1335443)) (node (lf 6375596059) (lf 7822239225953552613400) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 128658297012326) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332287299617) (lf 8781280757807751200776) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046286980976582794) (lf 119857236639755) (lf 909818391173873702) (lf 7527046286980976582794)) (node (lf 10847144912193109417990) (lf 7379472334386467536924) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57730333745223) (lf 9150593976835685220424) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962059) (lf 7674737322161552801800) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 29138736029701) (lf 1523719) (lf 7969903271426765963326) (lf 29138736029701)) (node (lf 11745452199) (lf 8412580083304722071596) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 128657893621846) (lf 14966972619) (lf 14966972619)) (node (lf 1974465) (lf 891789699013197836) (lf 1974465) (lf 1974465))) (node (node (lf 88520954929289) (lf 1785863) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322663) (lf 9150620987438333214772) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 12349145096) (lf 1777753) (lf 1777753)) (node (lf 3260715) (lf 792716001010810902) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3309935) (lf 1071957877122252832) (lf 1105927)) (node (lf 35736342749209) (lf 7822320290746845429784) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161633475) (lf 1053958873922830400) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 7305586267904576503816) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1302667) (lf 1008900880973791243) (lf 7674737340853250474026) (lf 1302667)) (node (lf 11812520072) (lf 8855337961075482624028) (lf 11812520072) (lf 11812520072)) (node (lf 14564335817) (lf 1053958874728136780) (lf 14564335817) (lf 14564335817)) (node (lf 132507192058063) (lf 675616912335618060) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235077) (lf 119860189790219) (lf 972886378143219782) (lf 117108257235077)) (node (lf 132503030849709) (lf 1008900880974135340) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 128657894621280) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211529) (lf 8191029990041315360788) (lf 3211529) (lf 3211529))) (node (node (lf 7969822190145161576596) (lf 1080989262411497483) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622839) (lf 116560447045686) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865689) (lf 82473304375316) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522869) (lf 855785094336987158) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13490004101) (lf 3383707) (lf 8781623044573571514400) (lf 13490004101)) (node (lf 88521223381137) (lf 9150539907251877609496) (lf 88521223381137) (lf 88521223381137)) (node (lf 15369609349) (lf 8855446067257749012544) (lf 15369609349) (lf 15369609349)) (node (lf 195720049893412) (lf 7674566185375712411656) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 3288473609) (lf 1080962874132037643) (lf 909823888732012592) (lf 3288473609)) (node (lf 8633859947400709554314) (lf 8412724189696705167388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 9150666036628746534988) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662138928) (lf 7453205258689818394636) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 84022336846697872777953286) (lf 119860995612756) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550856883) (lf 131952938975276) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353737) (lf 1053967672163467360) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293461) (lf 792714905257377812) (lf 3293461) (lf 3293461))) (node (node (lf 120409073901723) (lf 16107233392) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454634) (lf 105565599219776) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008925627771322520) (lf 114359947362336) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3162439) (lf 8781541974282720559126) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 101165405372442) (lf 1106053)) (node (lf 720662262378037388) (lf 9150359763266782461976) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144299327646) (lf 136351925076054) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025195727) (lf 5534653800828964536328) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 95117487743109) (lf 128653062103064) (lf 999900283486847014) (lf 95117487743109)) (node (lf 12013887651) (lf 9150611964845915668504) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 9150539933640156676168) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 855785093397463048) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 12013707411) (lf 116560715898964) (lf 999917876880851032) (lf 12013707411)) (node (lf 3288719399) (lf 98967589650476) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 1053968770869805140) (lf 7449747535) (lf 7449747535)) (node (lf 206716307046488) (lf 7969786150348663422988) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 18143619751945) (lf 131950455947350) (lf 18143619751945) (lf 18143619751945)) (node (lf 170428463505430) (lf 1026919677798563892) (lf 170428463505430) (lf 170428463505430)) (node (lf 186922882998292) (lf 136354743648356) (lf 186922882998292) (lf 186922882998292)) (node (lf 3244321) (lf 6125012669280108625942) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3490145) (lf 828755800662294560) (lf 872488965)) (node (lf 10805829787) (lf 954865385785163800) (lf 10805829787) (lf 10805829787)) (node (lf 12953526449) (lf 16107651184) (lf 12953526449) (lf 12953526449)) (node (lf 12986944728738332016672) (lf 828743704423596040) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 647185) (lf 1035913685262712860) (lf 972868785957175334) (lf 647185)) (node (lf 12282355879) (lf 94568469331996) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852041) (lf 8855464086054305038408) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139978) (lf 7674755336560062316552) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46732801187861) (lf 900825487650652224) (lf 8191327250706466537534) (lf 46732801187861)) (node (lf 16040452263) (lf 900814489246040108) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1035953265466703958) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 909804097522712588) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007063) (lf 1026943869403299936) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 131953475846196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 9127657480) (lf 48934106603545) (lf 48934106603545)) (node (lf 3506477) (lf 828753600967917590) (lf 3506477) (lf 3506477)))) (node (node (node (lf 581639) (lf 3482023) (lf 855771897110446112) (lf 581639)) (node (lf 35736342700049) (lf 1053952274168610840) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369576643) (lf 1026926274868330560) (lf 15369576643) (lf 15369576643)) (node (lf 15369789603) (lf 675614717875765256) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433735) (lf 1080958476085461003) (lf 891813893100847152) (lf 1433735)) (node (lf 1400875) (lf 8412670146501176623132) (lf 1400875) (lf 1400875)) (node (lf 972891882211819656) (lf 13690912844) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1080995317913796814) (lf 828744804203675660) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117110136348821) (lf 1080973870792310856) (lf 8191291228506517274698) (lf 117110136348821)) (node (lf 11879686289) (lf 128657491591212) (lf 11879686289) (lf 11879686289)) (node (lf 114912858317001) (lf 1080989269525135460) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178765) (lf 6125039689778361270292) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 15301640203) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 8412724203990356328502) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426767385) (lf 114359142055956) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522871) (lf 972878684648833046) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7379382255801213173892) (lf 116557292929035) (lf 972870983906312228) (lf 7379382255801213173892)) (node (lf 123705863938193) (lf 1035911484024733720) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026932878649868420) (lf 1053968769527627840) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 61029942616103) (lf 8781370829800298774536) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436219409) (lf 12080021515) (lf 891817192172601406) (lf 5436219409)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 8634058124478226456714) (lf 1026937269984608340) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175194289) (lf 972854491231846412) (lf 16175194289) (lf 16175194289))) (node (node (lf 87421443301523) (lf 1026937269984591883) (lf 87421443301523) (lf 87421443301523)) (node (lf 12550824083) (lf 128655344173108) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 8855473106447699329120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3277079) (lf 972878684514615316) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539944263818) (lf 16643981323) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 954873084648259656) (lf 1564735) (lf 1564735)) (node (lf 9150593986187708924056) (lf 1507364) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3293511) (lf 8191327228716233981974) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 828750302701420570) (lf 90117)) (node (lf 18143888236557) (lf 8412417942723020161048) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 1035940076964331596) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244874) (lf 13960151120) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 614411) (lf 819738704125280280) (lf 12348882980) (lf 614411)) (node (lf 8265006124671624773784) (lf 1080983767537811480) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 47833655337027) (lf 136352327729216) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 828753600028393480) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715081) (lf 864791193073483830) (lf 1071961177267748926) (lf 10805715081)) (node (lf 1351106279510458404) (lf 125354795368476) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 182524098199564) (lf 128657491918932) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023635) (lf 6494019602851450667020) (lf 2023635) (lf 2023635))) (node (node (lf 711652314142883974) (lf 1080980466318344203) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 169328347742228) (lf 900818887292551220) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698586323) (lf 131956428636256) (lf 14698586323) (lf 14698586323)) (node (lf 3490073) (lf 7674737328758622568468) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1138823) (lf 3473749) (lf 909811794104107034) (lf 1138823)) (node (lf 1302559) (lf 8264952076524132401176) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 1786042) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 6272523563778688778248) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 95118293049477) (lf 774704900767711243) (lf 855775195645329446) (lf 95118293049477)) (node (lf 55528894275589) (lf 1080992563630833688) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035937878814244998) (lf 1080973869248593992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454243913) (lf 999900281473581064) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013756563) (lf 14631256203) (lf 130854232637544) (lf 12013756563)) (node (lf 4228243495) (lf 128655344107564) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 131955623329876) (lf 7449731143) (lf 7449731143)) (node (lf 136905775325369) (lf 999900281742016524) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573011789929414664) (lf 125358956404836) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505339063) (lf 14631206964) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232775721031) (lf 136354877866086) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162407) (lf 7305631311597431685142) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 855785095008075808) (lf 2483200005)) (node (lf 12819095707) (lf 8265006119719660945432) (lf 12819095707) (lf 12819095707)) (node (lf 1630403) (lf 1053952276852965440) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 8191020976244990836744) (lf 15101321425) (lf 15101321425))) (node (node (lf 647215) (lf 10469212171) (lf 7969786166841337839658) (lf 647215)) (node (lf 8486322024707295297670) (lf 128655343976476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098593320968) (lf 126457259802696) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1957999) (lf 8191327221019652587528) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 1035933476472012864) (lf 7969903275824812474438) (lf 99516339626131)) (node (lf 35737416605713) (lf 112161729380396) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 128658296324182) (lf 53331750395977) (lf 53331750395977)) (node (lf 3318163) (lf 999876090070286348) (lf 3318163) (lf 3318163))) (node (node (lf 119307280490633) (lf 15033491552) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639157) (lf 8265006136212335362102) (lf 12416639157) (lf 12416639157)) (node (lf 48934106505241) (lf 96766418878476) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309873) (lf 747680008495218710) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3449251) (lf 7969903254934091546656) (lf 1122313)) (node (lf 87046200935750735069642768) (lf 112160387203096) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369609417) (lf 1026940574693621824) (lf 15369609417) (lf 15369609417)) (node (lf 15772442787) (lf 6125039683181291503624) (lf 15772442787) (lf 15772442787))) (node (node (lf 7600842271574581133446) (lf 900818886352863243) (lf 101166881767472) (lf 7600842271574581133446)) (node (lf 129204227498147) (lf 1026906483659030556) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410416455883) (lf 123158993305676) (lf 120410416455883) (lf 120410416455883)) (node (lf 1076488969238724782) (lf 6272586616372495335436) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7822230218758660702340) (lf 13422911560) (lf 999913473465630800) (lf 7822230218758660702340)) (node (lf 16174817457) (lf 1053967668673806380) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353743) (lf 15436824678) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211535) (lf 720657311219318804) (lf 3211535) (lf 3211535))) (node (node (lf 102815008792731) (lf 15435874315) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711688377) (lf 125356540198966) (lf 16711688377) (lf 16711688377)) (node (lf 119311307448473) (lf 114359276273686) (lf 119311307448473) (lf 119311307448473)) (node (lf 3375425) (lf 7969849206241004863510) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 828755800259641370) (lf 155659)) (node (lf 1279039888305635340) (lf 9150287705672744402968) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405471) (lf 116560715497556) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 130854635290686) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1663115) (lf 954846692946640920) (lf 999907975236206628) (lf 1663115)) (node (lf 1335331) (lf 1053965468308340760) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 9150503904843137646664) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 7969741112153366380552) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027071633) (lf 1008906381149601846) (lf 108864000032838) (lf 14027071633)) (node (lf 97318390292621) (lf 1080992563899269148) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980237) (lf 1053965472334872660) (lf 13758980237) (lf 13758980237)) (node (lf 1728691) (lf 7453250294686092181516) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 14630838358) (lf 1253401) (lf 1253401)) (node (lf 101167217918100) (lf 954862082821095476) (lf 101167217918100) (lf 101167217918100)) (node (lf 14698569875) (lf 9150621013826612281444) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 909808495569223700) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3162463) (lf 972865486348124192) (lf 1204363)) (node (lf 6375612447) (lf 9150395792063801491480) (lf 6375612447) (lf 6375612447)) (node (lf 175926222913568) (lf 1080989267377651812) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018385) (lf 7674476113383164837896) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 6346382602072256233604) (lf 102265050595339) (lf 8191246172719034187814) (lf 6346382602072256233604)) (node (lf 30239724199971) (lf 131951596797976) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933703852103) (lf 14631370824) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500738633) (lf 7969849198544423469064) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004465171) (lf 15704997899) (lf 8191246185913173721150) (lf 29139004465171)) (node (lf 11879702695) (lf 864785692227010604) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 131956025983062) (lf 14966989007) (lf 14966989007)) (node (lf 2040033) (lf 7674737324360576057356) (lf 2040033) (lf 2040033))) (node (node (lf 84122774184073) (lf 15705260171) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 8855464075059188760628) (lf 105015642841255) (lf 105015642841255)) (node (lf 1540282755513507862) (lf 136355548954736) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3162411) (lf 8781370837496880168982) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 972878685319921696) (lf 10000375941)) (node (lf 14966841503) (lf 8855301930079440338968) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 954868679890862144) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 6272568599774962565128) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1302673) (lf 918828887084204043) (lf 999900283755282474) (lf 1302673)) (node (lf 12416589961) (lf 1053947876390469660) (lf 12416589961) (lf 12416589961)) (node (lf 119311039013063) (lf 9150666034429723279432) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507192090855) (lf 828743704692031500) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516339658901) (lf 954873081225707592) (lf 8191291226307494019142) (lf 99516339658901)) (node (lf 11216124835161333678096) (lf 8855392013067104190508) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192777) (lf 1117024657037197398) (lf 62128917192777) (lf 62128917192777)) (node (lf 3514795) (lf 828744804740546580) (lf 3514795) (lf 3514795))) (node (node (lf 119309428072601) (lf 1035953267949748324) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115288719513) (lf 112162400469046) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 118756651761676) (lf 53332287332377) (lf 53332287332377)) (node (lf 3424565) (lf 7305703369191469744150) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143287027277830) (lf 3187075) (lf 936836690403262496) (lf 9740205143287027277830)) (node (lf 106113677910173) (lf 8486457120597125791768) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369576581) (lf 8412724209487914467392) (lf 15369576581) (lf 15369576581)) (node (lf 195720049893412) (lf 7010483398720960593928) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 3288473613) (lf 119858847449099) (lf 7674737344151785357360) (lf 3288473613)) (node (lf 129205167055019) (lf 128657491460124) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314784459) (lf 126457528238156) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856716849) (lf 7969687071156861091852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830433718291) (lf 13690830855) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550840499) (lf 126455380754476) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 1117024663613931632) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178773) (lf 747678908983590932) (lf 3178773) (lf 3178773))) (node (node (lf 120409073885339) (lf 1916935) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276699) (lf 131953610063926) (lf 105015911276699) (lf 105015911276699)) (node (lf 136904298930329) (lf 96767761055776) (lf 136904298930329) (lf 136904298930329)) (node (lf 3522881) (lf 7969885235038023893014) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 909828290133966874) (lf 548883)) (node (lf 88521223397517) (lf 7822194189957278826520) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 125356808634454) (lf 105015911309471) (lf 105015911309471)) (node (lf 1576312652513787934) (lf 118761215164496) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 81000833945388945089052676) (lf 1008889888475185176) (lf 891813892429758502) (lf 81000833945388945089052676)) (node (lf 11476983971) (lf 8486529178191163850776) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 8412670170690432434248) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720846502) (lf 7674611221371986198536) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1812127763) (lf 109963645616139) (lf 972891881070067792) (lf 1812127763)) (node (lf 11611226252) (lf 136349911810076) (lf 11611226252) (lf 11611226252)) (node (lf 5436465227) (lf 8486529211176512684116) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 765688909446594572) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 125351037157387) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 9150539922645040398388) (lf 1499191) (lf 1499191)) (node (lf 186922882998292) (lf 15705342052) (lf 186922882998292) (lf 186922882998292)) (node (lf 3473693) (lf 972858890352525332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3408225) (lf 7969741125347505913888) (lf 1597587)) (node (lf 4228112407) (lf 819738700836945944) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 15436562534) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 5534689829625983565832) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046286980775231620) (lf 1008892087498440732) (lf 8191291208715307974694) (lf 7527046286980775231620)) (node (lf 11745419427) (lf 7822194192156302082076) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964745) (lf 123158724870216) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962027) (lf 7969885227341442498568) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46732801155093) (lf 1523847) (lf 909831585313407038) (lf 46732801155093)) (node (lf 12819226795) (lf 1053947877464211500) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 1080987063388209238) (lf 16040714443) (lf 16040714443)) (node (lf 1843393) (lf 8781541968785162420236) (lf 1843393) (lf 1843393))) (node (node (lf 101715631349911) (lf 1785991) (lf 101715631349911) (lf 101715631349911)) (node (lf 135801968320663) (lf 126455917625396) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 108860778528776) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391789) (lf 891795194289356822) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3408241) (lf 7674701306558673305632) (lf 73735)) (node (lf 35736342732825) (lf 900803494129762328) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 8855392024062220468288) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 7674521149379438624776) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433739) (lf 1026915279751708683) (lf 891806191687614506) (lf 1433739)) (node (lf 12349390984) (lf 109961632350236) (lf 12349390984) (lf 12349390984)) (node (lf 14027399305) (lf 116561923440716) (lf 14027399305) (lf 14027399305)) (node (lf 132507192058031) (lf 6124994649384040972300) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136316053) (lf 1008916276754251848) (lf 8781623065464292442182) (lf 117110136316053)) (node (lf 12953460911) (lf 1026915279752052780) (lf 12953460911) (lf 12953460911)) (node (lf 101553901350691461298487312) (lf 15034171488) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227913) (lf 675621314945531924) (lf 3227913) (lf 3227913))) (node (node (lf 7969822186296669536392) (lf 1117018060974129252) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614297241) (lf 1116992771199778870) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526963769417) (lf 87970862596116) (lf 66526963769417) (lf 66526963769417)) (node (lf 3359031) (lf 891813891356016662) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10268844169) (lf 83571943604235) (lf 999887085186564128) (lf 10268844169)) (node (lf 106113677893785) (lf 116558433779736) (lf 106113677893785) (lf 106113677893785)) (node (lf 15369674885) (lf 123158187999296) (lf 15369674885) (lf 15369674885)) (node (lf 1876194) (lf 7969714090555602108424) (lf 1876194) (lf 1876194))) (node (node (lf 5435957257) (lf 1116991672695062580) (lf 7969930285327948841008) (lf 5435957257)) (node (lf 8633913991695816810634) (lf 8486511165991677591580) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 131955086458956) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792661942320) (lf 7969714092754625363980) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517438318590189256710) (lf 119860995194891) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 136350985551916) (lf 12282388643) (lf 12282388643)) (node (lf 123709085524113) (lf 8855464099248444571744) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162391) (lf 891813891221798932) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 16107044875) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454618) (lf 1026926280639807552) (lf 104466155454618) (lf 104466155454618)) (node (lf 1117015867454554264) (lf 118757993938976) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211591) (lf 7969930271034297679894) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1071957876719599642) (lf 1138821)) (node (lf 87971467575444) (lf 94568200896536) (lf 87971467575444) (lf 87971467575444)) (node (lf 864796144299262110) (lf 1523798) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195679) (lf 5682227753418909384712) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112709673787525) (lf 1080947482513244184) (lf 101166210678822) (lf 112709673787525)) (node (lf 15235113123) (lf 125354526933016) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 116561655005256) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243941) (lf 891813890416492552) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161191059) (lf 116560715481099) (lf 118759604682840) (lf 14161191059)) (node (lf 4228259887) (lf 837769597792206892) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 8855473099850629562452) (lf 5302214727) (lf 5302214727)) (node (lf 25233924200) (lf 792710507210866700) (lf 25233924200) (lf 25233924200))) (node (node (lf 48930482233365) (lf 131948912230411) (lf 48930482233365) (lf 48930482233365)) (node (lf 170427993604118) (lf 1080962874132316212) (lf 170427993604118) (lf 170427993604118)) (node (lf 14564368595) (lf 1080992568865325158) (lf 14564368595) (lf 14564368595)) (node (lf 3277089) (lf 7305604289999667413014) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 828759099197227040) (lf 1409359877)) (node (lf 10805829783) (lf 128655343943704) (lf 10805829783) (lf 10805829783)) (node (lf 12953526433) (lf 16644522104) (lf 12953526433) (lf 12953526433)) (node (lf 1585320401054597152) (lf 7305577260705321746440) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 253963) (lf 128653329661963) (lf 999890383721447462) (lf 253963)) (node (lf 15503581351) (lf 8412526031313100505116) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874249) (lf 9150611991234194735176) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857656139946) (lf 909801898499457032) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 83418980732527781374738436) (lf 954868683179196480) (lf 972881980096708670) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 8265042159511796252716) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 128658162090070) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195139) (lf 8781559983183671934988) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 1026943867054456843) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076626847213796245654) (lf 136351522422836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 81373255860236) (lf 53332287348809) (lf 53332287348809)) (node (lf 3522861) (lf 7305658333195195957270) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122439) (lf 3252619) (lf 7674737335355692335136) (lf 1122439)) (node (lf 53328528744465) (lf 9150485864056349065240) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295867587) (lf 128655746056256) (lf 14295867587) (lf 14295867587)) (node (lf 15772475619) (lf 8781325793804024987656) (lf 15772475619) (lf 15772475619))) (node (node (lf 1695879) (lf 11543830572) (lf 909828291610361904) (lf 1695879)) (node (lf 10994466657705893576714) (lf 1053958871506911260) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 128657491853388) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796782) (lf 7305586270103599759372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283269) (lf 1117002667811340360) (lf 936859780147445834) (lf 117110136283269)) (node (lf 16174686381) (lf 14631141420) (lf 16174686381) (lf 16174686381)) (node (lf 123709085573325) (lf 1117018066544164964) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195149) (lf 828750302298767380) (lf 3195149) (lf 3195149))) (node (node (lf 10404098780955983101962) (lf 15301959780) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416622745) (lf 9150593966940080570422) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493385) (lf 118757188632596) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162431) (lf 999900282413105174) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1138699) (lf 9060401163) (lf 93465468026916) (lf 1138699)) (node (lf 123708011454621) (lf 128653061701656) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276696379524) (lf 126456722931776) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 57731273252903) (lf 765686706262540296) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9731940489) (lf 12080734260) (lf 909831590682116158) (lf 9731940489)) (node (lf 26941055131685) (lf 8486529180390187106332) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058123378647646346) (lf 128657088233556) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507191877809) (lf 76972793561100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615582834835) (lf 1035944471588290644) (lf 100615582834835) (lf 100615582834835)) (node (lf 6863008549520194945170) (lf 1080966177230815284) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855378520966094717072) (lf 126458870415456) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293463) (lf 999900282278887444) (lf 3293463) (lf 3293463))) (node (node (lf 8043618171440365453450) (lf 6346382606463792283672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356211759) (lf 109963645730888) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 12349390886) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342663) (lf 972859989864153110) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 7969714100451206758426) (lf 155653)) (node (lf 15944730714125) (lf 8486204919017992585240) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432179319744348190) (lf 128656552181836) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 122060489244826) (lf 14497022040) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1155211) (lf 102264783036440) (lf 972881979022753828) (lf 1155211)) (node (lf 8265006124671624773776) (lf 14630977560) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56629748359235) (lf 918844280918343752) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526567) (lf 7305658325498614562824) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456905) (lf 900819990092513334) (lf 936857586492899398) (lf 11879456905)) (node (lf 1351106279510458380) (lf 1053968767111708700) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 182524299550732) (lf 14631469140) (lf 182524299550732) (lf 182524299550732)) (node (lf 2023603) (lf 828755799320117260) (lf 2023603) (lf 2023603))) (node (node (lf 819738705199775878) (lf 1117009264881107028) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 169328347742228) (lf 8265042163909842763828) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916739) (lf 136354475212896) (lf 14295916739) (lf 14295916739)) (node (lf 3522841) (lf 7969885233938512265236) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1204359) (lf 3490133) (lf 936833391868379162) (lf 1204359)) (node (lf 2214846491) (lf 8412526029114077249560) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028272) (lf 1080987068354396256) (lf 175926223028272) (lf 175926223028272)) (node (lf 123160269275294) (lf 6493884492663606050824) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 112710479093893) (lf 810733703893778460) (lf 8781505954281794551846) (lf 112710479093893)) (node (lf 10773132750418740527108) (lf 1117021360649863192) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035941177416278150) (lf 1117002666804428872) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755017) (lf 101164197412872) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161240211) (lf 125356808921188) (lf 7453376422963449479230) (lf 14161240211)) (node (lf 7449468967) (lf 1116994973712973868) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 136353669906516) (lf 7449862223) (lf 7449862223)) (node (lf 16711884985) (lf 101164465848332) (lf 16711884985) (lf 16711884985))) (node (node (lf 10330573015638421454856) (lf 125358956118027) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 101717107859607) (lf 8855446060660679245876) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 1117024664687673456) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227943) (lf 7969714098252183502870) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9463472261) (lf 3539301) (lf 891813892027105312) (lf 9463472261)) (node (lf 14966579355) (lf 8412580072309605793816) (lf 14966579355) (lf 14966579355)) (node (lf 1663171) (lf 109964048269376) (lf 1663171) (lf 1663171)) (node (lf 123710025113761) (lf 666607518621007880) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81605370723245044590002182) (lf 810742494416699403) (lf 792726999885283370) (lf 81605370723245044590002182)) (node (lf 12416589991) (lf 12483526684) (lf 12416589991) (lf 12416589991)) (node (lf 14027399367) (lf 1080992566852059208) (lf 14027399367) (lf 14027399367)) (node (lf 62129856897071) (lf 972852293282758664) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108525670547) (lf 1116998269764829248) (lf 8191264204709729747014) (lf 117108525670547)) (node (lf 62126769446957) (lf 954857684774584364) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 15435874390) (lf 62127843418185) (lf 62127843418185)) (node (lf 3326211) (lf 1071933684510949388) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007061) (lf 15033171979) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974297) (lf 8412580088802280210486) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426882073) (lf 12349177868) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326257) (lf 6494019608349008805910) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 909815092638990368) (lf 9739988966106397196292)) (node (lf 87046201075363972919820304) (lf 954846689658306584) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13758963845) (lf 128657491755072) (lf 13758963845) (lf 13758963845)) (node (lf 8634112179769926238370) (lf 6272613635771236352008) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1187857) (lf 954862086109429812) (lf 1071957878195994672) (lf 1187857)) (node (lf 129205167038635) (lf 128653330137116) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206509478091) (lf 1053967670821290060) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974385) (lf 828747003226963980) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 954875276826345483) (lf 999917871512141912) (lf 7822230220957683957892)) (node (lf 16174686353) (lf 125355869110316) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556937) (lf 131957100593264) (lf 123709085556937) (lf 123709085556937)) (node (lf 3244303) (lf 792714901499183124) (lf 3244303) (lf 3244303))) (node (node (lf 120407194837147) (lf 15436177510) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 126456051843126) (lf 16711622809) (lf 16711622809)) (node (lf 136903762026649) (lf 118757322850326) (lf 136903762026649) (lf 136903762026649)) (node (lf 3408193) (lf 8191210135125922136086) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 7674611231267590848538) (lf 286731)) (node (lf 1279038238836817932) (lf 85772107743256) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691372719) (lf 128657089052756) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 114362497499206) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 83571944112152) (lf 108858631045156) (lf 1155085)) (node (lf 2617548835) (lf 8855446045267516456984) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 112163608428616) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407143297191) (lf 8191102041038283653128) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 1035927978913873974) (lf 1071965575314260038) (lf 14027202705)) (node (lf 11812577450) (lf 15704752156) (lf 11812577450) (lf 11812577450)) (node (lf 14027432077) (lf 8855446078252865290324) (lf 14027432077) (lf 14027432077)) (node (lf 135255098540210) (lf 7674611223571009454092) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619768341) (lf 123154362794070) (lf 18143619768341) (lf 18143619768341)) (node (lf 101167217918100) (lf 8265096207105371308084) (lf 101167217918100) (lf 101167217918100)) (node (lf 981901281160872082) (lf 126459138850916) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293467) (lf 7969930269934786052116) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335435) (lf 3277151) (lf 87967909838880) (lf 1335435)) (node (lf 2080595991) (lf 98966247473176) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 1117018064396681316) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018337) (lf 7969624018563054534664) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7526974222789667537028) (lf 954848891969896476) (lf 891803992664358950) (lf 7526974222789667537028)) (node (lf 10846928735012479320070) (lf 136349643374616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874311) (lf 8412724213885960978504) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 8191210127429340741640) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 29139004497941) (lf 15704998027) (lf 891817186803892286) (lf 29139004497941)) (node (lf 12819243183) (lf 981890283426283564) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 1785942) (lf 16040730831) (lf 16040730831)) (node (lf 2040001) (lf 7969885229540465754124) (lf 2040001) (lf 2040001))) (node (node (lf 101715094462613) (lf 131956025982987) (lf 101715094462613) (lf 101715094462613)) (node (lf 100617327796375) (lf 125356405981236) (lf 100617327796375) (lf 100617327796375)) (node (lf 1540279456911376406) (lf 82472499068936) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3195179) (lf 747680004066017302) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1155205) (lf 3342697) (lf 999900283084193824) (lf 1155205)) (node (lf 8191210140627843104918) (lf 105563317338136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 981901279884902464) (lf 14161600707) (lf 14161600707)) (node (lf 15101272225) (lf 6493929528659879837704) (lf 15101272225) (lf 15101272225))) (node (node (lf 1433745) (lf 954857684640038923) (lf 101166479114282) (lf 1433745)) (node (lf 101166882275464) (lf 8855301932278463594524) (lf 101166882275464) (lf 101166882275464)) (node (lf 114912455614601) (lf 131954818023496) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090831) (lf 7969660049559096819724) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108525703317) (lf 109960223178824) (lf 936857581124190278) (lf 117108525703317)) (node (lf 11879702701) (lf 9150539918246993887276) (lf 11879702701) (lf 11879702701)) (node (lf 53331750363153) (lf 16107044950) (lf 53331750363153) (lf 53331750363153)) (node (lf 3547567) (lf 7305586274501646270484) (lf 3547567) (lf 3547567))) (node (node (lf 6789122479188201341064) (lf 128658162089995) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184567) (lf 954863182332723254) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 122055186694156) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473717) (lf 7969786155846221561878) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9731907717) (lf 3219847) (lf 8191327234213792120864) (lf 9731907717)) (node (lf 123705863954589) (lf 1053958871238475800) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674957) (lf 8486511185782886891584) (lf 15369674957) (lf 15369674957)) (node (lf 195720049893412) (lf 7305631303900850290696) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 5435957261) (lf 1026919680147488820) (lf 7969885249331675054128) (lf 5435957261)) (node (lf 129205167022243) (lf 1080983767806246940) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410416439491) (lf 1080992567120494668) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129454063665) (lf 6272613637970259607564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830836387863) (lf 13690830859) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170915) (lf 15704883244) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 16107913328) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195157) (lf 828755799856988180) (lf 3195157) (lf 3195157))) (node (node (lf 102815008776339) (lf 1916939) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 136351656640566) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903761928345) (lf 12349341728) (lf 136903761928345) (lf 136903761928345)) (node (lf 3547567) (lf 8191246163922941165590) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 936849887898239002) (lf 548899)) (node (lf 86322065875085) (lf 774702704563159064) (lf 86322065875085) (lf 86322065875085)) (node (lf 7084410014100092207262) (lf 15704997974) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913153249393488019486) (lf 122059750096976) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 81000834017446539126980612) (lf 1026904286984699928) (lf 936849888703545382) (lf 81000834017446539126980612)) (node (lf 12013854883) (lf 1053967667331629080) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 1053958874459701320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071983720075411622) (lf 828759097586614280) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10134659219) (lf 112162668904459) (lf 999913478834339920) (lf 10134659219)) (node (lf 11812577420) (lf 7379508371979579588652) (lf 11812577420) (lf 11812577420)) (node (lf 5436465223) (lf 1053967671358160980) (lf 5436465223) (lf 5436465223)) (node (lf 136356019617974) (lf 828759097855049740) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 48930482233367) (lf 125353654517846) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 116560312827956) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922882998292) (lf 9150666049822886068324) (lf 186922882998292) (lf 186922882998292)) (node (lf 3178785) (lf 999880488116797460) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3440993) (lf 8191102054232423186464) (lf 1597603)) (node (lf 6375596055) (lf 9150404799263056248856) (lf 6375596055) (lf 6375596055)) (node (lf 12953575585) (lf 1917114) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457315872) (lf 5903624711100845686792) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 139275) (lf 1026906483658555403) (lf 936839988938145830) (lf 139275)) (node (lf 12282290339) (lf 1053936881274028060) (lf 12282290339) (lf 12282290339)) (node (lf 57729259986953) (lf 8486529204579442917448) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411765419) (lf 8191246156226359771144) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 29139004465157) (lf 1523723) (lf 7969930293024530235454) (lf 29139004465157)) (node (lf 16040452267) (lf 105564659515436) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 1117015860944044118) (lf 14966972615) (lf 14966972615)) (node (lf 136355549806784) (lf 7674755338759085572108) (lf 136355549806784) (lf 136355549806784))) (node (node (lf 119307817394327) (lf 1785867) (lf 119307817394327) (lf 119307817394327)) (node (lf 7010591510958326464662) (lf 15704948788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 118756383326216) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440941) (lf 972859988789985302) (lf 3440941) (lf 3440941)))) (node (node (node (lf 188423) (lf 3441009) (lf 7969849211738563002400) (lf 188423)) (node (lf 53328528777241) (lf 8265042148516679974936) (lf 53328528777241) (lf 53328528777241)) (node (lf 13758963907) (lf 116561118134336) (lf 13758963907) (lf 13758963907)) (node (lf 15772459235) (lf 7969669054559328321544) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695883) (lf 1026915282369413164) (lf 936842187961401386) (lf 1695883)) (node (lf 101166882275464) (lf 1053954473460334620) (lf 101166882275464) (lf 101166882275464)) (node (lf 14564270217) (lf 1008918473160179788) (lf 14564270217) (lf 14564270217)) (node (lf 131407411994831) (lf 6272568601973985820684) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 99516339626117) (lf 1026930675263766600) (lf 999907975907491910) (lf 99516339626117)) (node (lf 16174686383) (lf 1116987273641639980) (lf 16174686383) (lf 16174686383)) (node (lf 101553901350691461298454544) (lf 1035953273251348580) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293449) (lf 828747003763834900) (lf 3293449) (lf 3293449))) (node (node (lf 7969822190145161576584) (lf 15301640199) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526453) (lf 12214517814) (lf 12953526453) (lf 12953526453)) (node (lf 53332287234073) (lf 12349243412) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408183) (lf 909828289865531414) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13490069641) (lf 85770966892555) (lf 1071944679627227168) (lf 13490069641)) (node (lf 123705863938201) (lf 1008889885857857560) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026937276964864194) (lf 1053967670015983680) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 1892455) (lf 8191075019440519381000) (lf 1892455) (lf 1892455))) (node (node (lf 3288604689) (lf 12080021511) (lf 936845486496284720) (lf 3288604689)) (node (lf 8633913990596238000266) (lf 1053965468576776220) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8043708269824413548682) (lf 136353133035596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657386792259289136) (lf 720652913172807692) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 84023517546408279848181766) (lf 1008922873824018516) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388627) (lf 100067638165556) (lf 12282388627) (lf 12282388627)) (node (lf 132505178546321) (lf 125359358771296) (lf 132505178546321) (lf 132505178546321)) (node (lf 3211543) (lf 909828289731313684) (lf 3211543) (lf 3211543))) (node (node (lf 6862900449933387776138) (lf 16107266160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155389082) (lf 128655746875456) (lf 104466155389082) (lf 104466155389082)) (node (lf 1117012018828214424) (lf 10738270240) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3227975) (lf 8191291199919214952470) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 7674737332057157451802) (lf 1204357)) (node (lf 87971467575436) (lf 7379508360984463310872) (lf 87971467575436) (lf 87971467575436)) (node (lf 864796144030826654) (lf 15705260218) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269373646) (lf 5903588682303826657288) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 95118293082253) (lf 1116976279532273688) (lf 1071957877524906022) (lf 95118293082253)) (node (lf 1017911383730471075) (lf 1053968766843273240) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 127007486173379) (lf 1008916274136924232) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 909828288926007304) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 12483354710) (lf 1071975470918910040) (lf 10403111059)) (node (lf 7449485359) (lf 100067101294636) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 126458065109076) (lf 6375989323) (lf 6375989323)) (node (lf 25233924184) (lf 891813890684928012) (lf 25233924184) (lf 25233924184))) (node (node (lf 48929945329673) (lf 136348502523990) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091763) (lf 12080300084) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916693) (lf 15705358438) (lf 14295916693) (lf 14295916693)) (node (lf 3326241) (lf 6125039690877872898070) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 7305703374689027883040) (lf 2483101701)) (node (lf 12819112095) (lf 1080966175351767064) (lf 12819112095) (lf 12819112095)) (node (lf 869299194036617376) (lf 7822320312737077985344) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025179345) (lf 7453151213295266594824) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 385035) (lf 1080949679992307723) (lf 8781650069469870669862) (lf 385035)) (node (lf 15503646887) (lf 8855247889082935050268) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745161) (lf 125357748158536) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857655943338) (lf 7969930263337716285448) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 86321931657363) (lf 105562176667712) (lf 8781623061066245931070) (lf 86321931657363)) (node (lf 1450033) (lf 1053952275510788140) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1080989262411497558) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 8191291194421656813580) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349909) (lf 1026943869671735392) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 918836590779400246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 82472767504396) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178801) (lf 7674593214670058078230) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1237127) (lf 3375481) (lf 7969885240535582031904) (lf 1237127)) (node (lf 53330676293657) (lf 109961363914776) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369609411) (lf 1116998268757917760) (lf 15369609411) (lf 15369609411)) (node (lf 15504007363) (lf 5903651732698609958920) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433759) (lf 11543085067) (lf 936849889374634032) (lf 1433759)) (node (lf 102816082665643) (lf 8855392004271011168284) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 14631403596) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8855513644349823500462) (lf 7453160222693544607756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6641530511650192507012) (lf 13422362631) (lf 972888577166475338) (lf 6641530511650192507012)) (node (lf 106114751766673) (lf 1053965469650518060) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178595533) (lf 15302606948) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244301) (lf 7305631310497920057364) (lf 3244301) (lf 3244301))) (node (node (lf 10404098780955983101962) (lf 1080990363466727526) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622837) (lf 123157516910646) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930389) (lf 87970996813846) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277119) (lf 101165136936982) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106507) (lf 1105931) (lf 972874282441244708) (lf 106507)) (node (lf 123708011454617) (lf 1080947480969527320) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276964814980) (lf 15705047104) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 61029808136231) (lf 792708304429416456) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10805715085) (lf 102266795638791) (lf 936853188446388286) (lf 10805715085)) (node (lf 26941055131661) (lf 1053967667600064540) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 1080980466318360660) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16174948529) (lf 7305658327697637818380) (lf 16174948529) (lf 16174948529))) (node (node (lf 100615985504407) (lf 128657088217099) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 12483723316) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 1080992568462671968) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3326231) (lf 101165002719252) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539877081226) (lf 7379400274593406222360) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356211743) (lf 1117002671233892424) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 111062083518506) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424585) (lf 8781623039076013375510) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 7305658335394219212826) (lf 286725)) (node (lf 18143888187405) (lf 1053928084912439320) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 1080976073238118476) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060489179290) (lf 1507432) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1269899) (lf 102264783069208) (lf 936857579513495588) (lf 1269899)) (node (lf 8265006124671624741008) (lf 8412724187497681911832) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 47834058006599) (lf 8265060189303468556360) (lf 47834058006599) (lf 47834058006599)) (node (lf 127008828350631) (lf 7453232278088559411208) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940553) (lf 954863185621057590) (lf 972886383511928902) (lf 14026940553)) (node (lf 1351104630041640972) (lf 8855473069064303984668) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027432139) (lf 8412724220483030745172) (lf 14027432139) (lf 14027432139)) (node (lf 1859795) (lf 7010528436916257636364) (lf 1859795) (lf 1859795))) (node (node (lf 819742003801809030) (lf 14228185172) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 101716973740181) (lf 109963242962996) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 1053968771943546980) (lf 14295916691) (lf 14295916691)) (node (lf 3162395) (lf 8191246162823429537812) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3539285) (lf 8781587012478017601562) (lf 1335431)) (node (lf 2214846487) (lf 8486313005409049673752) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028256) (lf 15033909344) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610177917086) (lf 828739306377019400) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 112711552835717) (lf 819740903148535836) (lf 7674737338654227218470) (lf 112711552835717)) (node (lf 10773348923200854310916) (lf 15704719384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 13422477384) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 1071957875511640072) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 125356808634379) (lf 7674737351848366751806) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 12483657772) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 125358956118102) (lf 14027448523) (lf 14027448523)) (node (lf 136905708208312) (lf 7969849200743446724620) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10330573015638421438472) (lf 126458468032614) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 135802102669479) (lf 123157382692916) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 16108044400) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260711) (lf 8191075027137100775446) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000343173) (lf 3359079) (lf 909828290536620064) (lf 10000343173)) (node (lf 12819095703) (lf 8486367048604578218008) (lf 12819095703) (lf 12819095703)) (node (lf 1728707) (lf 1053954475876253760) (lf 1728707) (lf 1728707)) (node (lf 15101321377) (lf 5903633718300100444168) (lf 15101321377) (lf 15101321377))) (node (node (lf 1187979) (lf 102266124468235) (lf 936849888971980842) (lf 1187979)) (node (lf 11879637129) (lf 8412580074508629049372) (lf 11879637129) (lf 11879637129)) (node (lf 14564270279) (lf 1117021363871088712) (lf 14564270279) (lf 14564270279)) (node (lf 13503521126143398363182) (lf 8781623031379431981064) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117110136283283) (lf 12886007872) (lf 909835983359918150) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 8265096202707324796972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192781) (lf 131957099724886) (lf 62128917192781) (lf 62128917192781)) (node (lf 3449251) (lf 5903633724897170210836) (lf 3449251) (lf 3449251))) (node (node (lf 101715631349897) (lf 15033524320) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297269) (lf 105565330604086) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332425) (lf 108861046964236) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375413) (lf 828755799991205910) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 7969930276531855818784) (lf 79791760533807327459983364)) (node (lf 87046201075363972919787536) (lf 8265096191712208519192) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369674953) (lf 1080983770222166080) (lf 15369674953) (lf 15369674953)) (node (lf 1876069) (lf 6493974564656153624584) (lf 1876069) (lf 1876069))) (node (node (lf 1140957193) (lf 954862082686615563) (lf 7305766433879904206896) (lf 1140957193)) (node (lf 102816082649251) (lf 1116978477548617756) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 125358016593996) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913489) (lf 7453178237092054122508) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957885309060) (lf 119860458258443) (lf 1071975465952804952) (lf 7822230220957885309060)) (node (lf 8855301943827497320592) (lf 8855473077860397006892) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178579145) (lf 136355147104376) (lf 132505178579145) (lf 132505178579145)) (node (lf 3260687) (lf 7305658332095684329492) (lf 3260687) (lf 3260687))) (node (node (lf 102814874558611) (lf 131957099724811) (lf 102814874558611) (lf 102814874558611)) (node (lf 9150449853405433594008) (lf 15704965174) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 136904298930377) (lf 10067181590) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440961) (lf 855766399552307222) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 828759098794573850) (lf 548875)) (node (lf 1279039888305586188) (lf 6641602569237720039448) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691372703) (lf 1080980471284629588) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001999) (lf 118760544075846) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 42334217805837) (lf 119856969080856) (lf 114356189265956) (lf 42334217805837)) (node (lf 2885984291) (lf 9150593950447406153752) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 954873077937373256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 747672311913824264) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 972888582535184458) (lf 1543675923)) (node (lf 96768634470540) (lf 9150666010240467468316) (lf 96768634470540) (lf 96768634470540)) (node (lf 114362968260748) (lf 9150593983432754987092) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130791) (lf 7969759128750899150860) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 123151745466379) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148162708) (lf 8412670159695316156468) (lf 12148162708) (lf 12148162708)) (node (lf 1744981) (lf 1080992568731107428) (lf 1744981) (lf 1744981)) (node (lf 3391773) (lf 936830093333495828) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3318163) (lf 828753601639006240) (lf 1597579)) (node (lf 4228112411) (lf 837769596450029592) (lf 4228112411) (lf 4228112411)) (node (lf 12953575609) (lf 15302344804) (lf 12953575609) (lf 12953575609)) (node (lf 53332689952801) (lf 630578721601978376) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046280383705464964) (lf 85770967367708) (lf 7674755353052736733222) (lf 7527046280383705464964)) (node (lf 10847144907794593103878) (lf 6641602571436743295004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 1053965471529566280) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196226605860044872) (lf 855758702970912776) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 46731190542357) (lf 131953878499339) (lf 8781541996272953114686) (lf 46731190542357)) (node (lf 16040468655) (lf 8265006130714777223212) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1026943867054456918) (lf 13893198023) (lf 13893198023)) (node (lf 1974497) (lf 8191246158425383026700) (lf 1974497) (lf 1974497))) (node (node (lf 119307280507029) (lf 136354072682616) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642742935) (lf 8855473082258443518004) (lf 105015642742935) (lf 105015642742935)) (node (lf 12617996333166656798742) (lf 87970057289736) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3244331) (lf 765694402843934742) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1220741) (lf 3285391) (lf 101165808025632) (lf 1220741)) (node (lf 1318945) (lf 7527172385566955733016) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8412670166292385923136) (lf 15235342531) (lf 15235342531)) (node (lf 15101206689) (lf 828744803935240200) (lf 15101206689) (lf 15101206689))) (node (node (lf 1695889) (lf 119858310512651) (lf 7453376411968333201450) (lf 1695889)) (node (lf 12349472934) (lf 105563585773596) (lf 12349472934) (lf 12349472934)) (node (lf 119310502125705) (lf 136352864600136) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192090799) (lf 666609717644263436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190661) (lf 119860190306376) (lf 8191327255104513048646) (lf 99516071190661)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 16643981398) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761))) (node (node (lf 7969714099905612644488) (lf 1080989263955099748) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416639129) (lf 9150539923744552026166) (lf 12416639129) (lf 12416639129)) (node (lf 48933972287513) (lf 9396092940) (lf 48933972287513) (lf 48933972287513)) (node (lf 3506485) (lf 792716004769005590) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10268778629) (lf 3416479) (lf 972865487422292000) (lf 10268778629)) (node (lf 106113677910169) (lf 8855392002071987912728) (lf 106113677910169) (lf 106113677910169)) (node (lf 14295867525) (lf 1053965470992695360) (lf 14295867525) (lf 14295867525)) (node (lf 23891583012) (lf 7453205256490795139080) (lf 23891583012) (lf 23891583012))) (node (node (lf 2214731785) (lf 1026919677798285323) (lf 891809490222497840) (lf 2214731785)) (node (lf 6862972516324592599178) (lf 14631010332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509461699) (lf 15705145420) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657386792662138960) (lf 828750301761896460) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47832447000599) (lf 116557292945492) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 9150666019036560490540) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 16644784248) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227925) (lf 828759098391920660) (lf 3227925) (lf 3227925))) (node (node (lf 120407194820755) (lf 1917067) (lf 120407194820755) (lf 120407194820755)) (node (lf 102816351084699) (lf 954868686601748544) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117015867454554312) (lf 108862389141536) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3457347) (lf 891795196571336726) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 972878684917268506) (lf 77978150488493595035746308)) (node (lf 88521223348365) (lf 8264916047727113371672) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299327662) (lf 131953878499414) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1576312102153994270) (lf 130856380121176) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 81000834017453136196747268) (lf 1035911486239457304) (lf 972878685722574886) (lf 81000834017453136196747268)) (node (lf 15235080355) (lf 8855464059666025971736) (lf 15235080355) (lf 15235080355)) (node (lf 113812943986883) (lf 8855392028460266979400) (lf 113812943986883) (lf 113812943986883)) (node (lf 1108012517094375590) (lf 7969786148149640167432) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403094675) (lf 112162669420620) (lf 114361558171728) (lf 10403094675)) (node (lf 3288719403) (lf 7822230229749414133804) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 125358553464916) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 7305703363693911605260) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 126452897726550) (lf 48929945346057) (lf 48929945346057)) (node (lf 170428463505446) (lf 1008905279020646452) (lf 170428463505446) (lf 170428463505446)) (node (lf 22817710100) (lf 131956697071716) (lf 22817710100) (lf 22817710100)) (node (lf 3211553) (lf 1071938082557460500) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 747685506053357600) (lf 7158066364012550996100)) (node (lf 6375858207) (lf 918836588766134296) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 1117024661466447984) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457250336) (lf 6124985639985762959368) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 385041) (lf 1026906486276390940) (lf 8191327237512327004198) (lf 385041)) (node (lf 15503515811) (lf 9150359765465805717532) (lf 15503515811) (lf 15503515811)) (node (lf 57730333810761) (lf 1053967670552854600) (lf 57730333810761) (lf 57730333810761)) (node (lf 129207851638955) (lf 891787499989942280) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46731190509573) (lf 1523851) (lf 8191291221909447508030) (lf 46731190509573)) (node (lf 12819226791) (lf 7822320301741961707564) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 15033172054) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 8191264172823892541452) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507017) (lf 1785995) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 9150666023434607001652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 122054918258696) (lf 66526426882133) (lf 66526426882133)) (node (lf 3457325) (lf 82470351699990) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3457393) (lf 8191210140623480274976) (lf 319495)) (node (lf 53330676293661) (lf 8412616101106624823320) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295834819) (lf 119859653034048) (lf 14295834819) (lf 14295834819)) (node (lf 15369789635) (lf 8191029983444245594120) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302663) (lf 128654403534859) (lf 972870984980430890) (lf 1302663)) (node (lf 12349472904) (lf 112160655638556) (lf 12349472904) (lf 12349472904)) (node (lf 119311039013001) (lf 1117004865827684428) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407411994799) (lf 6493929530858903093260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108525670533) (lf 128656283328584) (lf 8781650087062056714310) (lf 117108525670533)) (node (lf 12953460909) (lf 11543429164) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461164236816) (lf 128658163056740) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3326217) (lf 7969687075554907602964) (lf 3326217) (lf 3326217))) (node (node (lf 7969822190145161560200) (lf 15301927012) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288703129) (lf 14631223350) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526963769369) (lf 108861583835156) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424567) (lf 936849887629803542) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490135177) (lf 12483354635) (lf 101166478606372) (lf 13490135177)) (node (lf 106113677893777) (lf 1026904284635775000) (lf 106113677893777) (lf 106113677893777)) (node (lf 954875284611940484) (lf 125357211287616) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 61029942616135) (lf 720650714149552136) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436088337) (lf 12080701492) (lf 972874283515314224) (lf 5436088337)) (node (lf 8633913991695749628042) (lf 8855446047466539712540) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 1008922871206690900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194321) (lf 936825693676011532) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517546408279781031942) (lf 1026937272333533268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 864793395116638260) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966728) (lf 1053968771675111520) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3227927) (lf 936849887495585812) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 16644104312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 102816283967642) (lf 12886425664) (lf 102816283967642) (lf 102816283967642)) (node (lf 1117015867454455960) (lf 130852622024736) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3260743) (lf 936831192845123606) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 891797395594592282) (lf 1335429)) (node (lf 86321998758028) (lf 7822230218754297856024) (lf 86321998758028) (lf 86321998758028)) (node (lf 860289795624386718) (lf 131956026589296) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708908190) (lf 630578717038575624) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 112710479126669) (lf 10201653272) (lf 7305766428382346068006) (lf 112710479126669)) (node (lf 55528894275619) (lf 8855473066865280729112) (lf 55528894275619) (lf 55528894275619)) (node (lf 927851487757353094) (lf 1026930672914841672) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273498697) (lf 936849886690279432) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013723795) (lf 12482953227) (lf 122058139566174) (lf 12013723795)) (node (lf 3154468903) (lf 918836590108311596) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1080992567657365588) (lf 7449731147) (lf 7449731147)) (node (lf 206716307046488) (lf 909828289194442764) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48930482233353) (lf 1106006) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091751) (lf 128657491656756) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368533) (lf 9150666050922397696102) (lf 14564368533) (lf 14564368533)) (node (lf 3227941) (lf 6493974572352735019030) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 7969786161343779700768) (lf 1409392645)) (node (lf 14966595743) (lf 12483493912) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 900825484362317888) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 7674512142180183867400) (lf 15101321433) (lf 15101321433))) (node (node (lf 647179) (lf 1116978478555529244) (lf 828759099868315690) (lf 647179)) (node (lf 127005875298467) (lf 9150395794262824747036) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101532535098593321030) (lf 8855473093253559795784) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 129207784521898) (lf 8191291192222633558024) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 99516071190675) (lf 1008911878976176192) (lf 1071961172301643838) (lf 99516071190675)) (node (lf 35737416622125) (lf 109962706092076) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 1117018059967332438) (lf 53331750412365) (lf 53331750412365)) (node (lf 3252619) (lf 936825695286984716) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394325) (lf 1080987063388209163) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076653868811560468630) (lf 12483739702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 87970325725196) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211569) (lf 7969741119849947774998) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1368199) (lf 3408249) (lf 8191246169420499304480) (lf 1368199)) (node (lf 53330676293649) (lf 918817892639277080) (lf 53330676293649) (lf 53330676293649)) (node (lf 15369674947) (lf 12885606464) (lf 15369674947) (lf 15369674947)) (node (lf 15504007331) (lf 828747002958528520) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695903) (lf 819754097288069172) (lf 972878686393663536) (lf 1695903)) (node (lf 129204361732267) (lf 9150539909450900865052) (lf 129204361732267) (lf 129204361732267)) (node (lf 1486230763019452426) (lf 1053965471798001740) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1080995317913600174) (lf 7969669056758351577100) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7822122132367603810436) (lf 13422878792) (lf 8191327260602071187536) (lf 7822122132367603810436)) (node (lf 132503030833297) (lf 9150593961442522431532) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085573321) (lf 128658297274470) (lf 123709085573321) (lf 123709085573321)) (node (lf 3326221) (lf 7969714097152671875092) (lf 3326221) (lf 3326221))) (node (node (lf 1270031589404983306) (lf 1117019160485757030) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 136901614280857) (lf 8486529194683838267446) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622493337) (lf 12349259798) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309887) (lf 1071957876451164182) (lf 3309887) (lf 3309887)))) (node (node (node (lf 221195) (lf 702645113813434392) (lf 96764002959396) (lf 221195)) (node (lf 7084274890716363292816) (lf 1116976278525362200) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1026937276964864132) (lf 9150666030031676768320) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 1612349146718330950) (lf 936823494652755976) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 11879456909) (lf 102266795638795) (lf 972881985465417790) (lf 11879456909)) (node (lf 24741897609229) (lf 8855464061865049227292) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 1117009263874195540) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 8191102043237306908684) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 100615985488019) (lf 128657088667732) (lf 100615985488019) (lf 100615985488019)) (node (lf 20669964324) (lf 8412580087702768582708) (lf 20669964324) (lf 20669964324)) (node (lf 8855446076609906933904) (lf 15705309280) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3408153) (lf 1071957876316946452) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 7822122132363240767512) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 13423296584) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 118759067680816) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457353) (lf 999881587628425238) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p37067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22417b42ef81120bba178c08905e10bce04482f2a30b02248c242f581120bd2250c0610941060602e8180831301740c4407980b601e2056c085015902ae04280aa81630214058418380ba060a8bbc08722ed07de04381f683eb021c0fa41fb810e07ea251c0610945129603084a4a34b112c8d25199809246628b7c05f22dd4a260d69284a50f198401b5285822a061602e81848f6f21643db521b81e2486a941c23b030f01740c3528181fa0a04399827ea4a3494420244a780c2129a93fc64124fb08fc312527ba3621892405c10b0af51f7e41787de8f531f84405478790d61e1a3a0c0170e821ea293cc10f031a05c293bc03308f949ae043824524d549d608b8036a4e708ec071527182f6049a8c5c049231549be19a86e28ecf0c040759206855f015c15740c58ece0312936c10d0a52038a935c10d24d314ac071526786a6038a932c35501c51e563ca874ea4c70f3c1db47a38f460312904c31f24111fce3f9880590da2012910c0890652038a27cc08b09f11d8602980c50ec221ac3a78069000e482a3fac35f01c51d96062922102e5002606287610eca21ac42d874f0fea0024247526181fe497a27ec08b09f9497e02f832b01c500260048068a4bb0e54008525b807202523d7c7530f5d1cfe07885210cf61cfa409c8130aa14966062876110d61d3c034525780a6064c0b9473f896a014c39f52558ec20312905d20b055d494692880c4a4a705bc60d522b80a648aa3e0c7530f8101ae029806aa45700f40325213832603bc18c8010931f18bc4c7477b88460d2a008c0530ef620bc3d482ad0022001c909477b80a61d543bd922a8f471e8c15852518ece1f7642787dc8ff703842bf41db845e01fc0ed478d8fc21fea0edc3ff03b61f7c417878c8ec71d8c062524fa48610aa926c7530eb9492e1219249865a106a16dc08105b5491e11c8220a48b16c40e7524390c21f9a920d241025a04cc56d524194da04e45034741905e1d023a5c74b104916062c0863490c3218c43047698ed2031240fc86f103d48fe0c68380a47b1a74614523b8486107a91cc52d01c548de29c86228e8703ec3a141c7838e10b4081827e8f5721ac3d547a590b61e9290fc7990ea7216c3a9521b80ae486a0bbc055018a48840bb51fd8216192c14347bfa3fa1c6a3d6c7ad0f7e0d228d6c0472359486e01d80648eb721b43ad5205a40a0d223d1d21f0f491d0e042804501551ce63d187a90e721d0c3a787f9243548d63b280c48e7f03143b087650e721cfc3a787f52437486c034523390b61fd2918c24700ba0e840c3522f887e16a424a522d82264872915c065000a05c2914c091068e1d6c3dfc86d0f7d489e04592258a4e038a911d2210189487690e80c48eef216c3bb52218eee487e42d8764a43b1d9c8d581708f871d0c3e1521b801212423b9c86b0ee5486602a803d01de064c42bc065018a215c3a7478b909e1e2a90bc4c508f1483e90787a2a42b08b40b847f190d61e8a3c4c86d0f111e5643587f084c303d413080c510ae1e520fcc08703f11de63bc884f0f4d484e0b8806524231dcc907c86b0e9d1db6436876ca347022c8d1520d8e861ea2905c7a9018a1d0c3b441fd810e07f2904c291055907f608e81fca40f0d1c902c0c50f7a215e43587608e931d2442b4a11942a17045084419810e07f220bc41901ba105a3ecc5d30a961ab48e3474d8e9a1f6214bc295052e1c32901cff11f7619e47f7474b8e96219a900c2550c6947fe09481cea3fb217c3e4c86f0f911d1e43087470fce10928fdc33d084947e60858284a3ef0da41c551f58496106c8f9c0e10c4947c61e98726a3df20e43a591ed8fd2109a8f3c14b23cd47ae12e8426a3d30e643f1c7e30fa721c43e951e786d60f7c1c551e5903e21bc41951e384ae109a8efc3db23bd478603b84d8a3bf0dac0a9838aa3bb05bc1cc51db8f22208643188208f071d2c3c1482990e220a28ecc3f307ea0ddc17851d7a3a61c328eac7910f97218c3e551d3806200cc33251d1813e09e410e51cf85360cd417851cd84ee027c10e51cb86660bba8e4c33105e1471e38c91c58c6616064308863106915de2bb80cf0b01470e2da8590a38300740198476a31b112c8c651bf811614bc22584fca37b0f541c451bb822a05728dcd1b920ba12b483351b9896e12c482d51b7a36e3af42568eb2a36f46bc76084b11d610006003800106320abc8dac34923671e8c43587bc8fb721ac3ed51b1819e037c14051af896e12ac75b449f80c2127a8d6c05b020606ec03c51ab909e1de28d4c36b0711469e06a80db006d4696030852f093d468e29884fca34314e4071519f823616328cec70f0e4d466e081823b03620a028ccc10300b6072426a8078905721ac41542898192035c14242838512032c14151978c8a4656295857ea3270374142519182120d9a8c7c32f0dc14636045852f09e946260458445231118862948061098a110c250461d8c42037c30e518b80b6041c2698078a313141c29384f4a30f175c38e518585260bba8c1c71b230319ac8bfc85f107b21bc41e517d8e161c0c1e782bd077545ee08d81250435157e2af857301c545e62e2871ca2ef04940fb5175a2ea34342db8d32a2eb16f42e48cfca2e716142c38036a2e30d1437a516f85260cc4161516d868a0c0a670c5450a9633828b5c489097d) (ReplayFast.packedGroup 6 0x21a29cdc57f0a1d4e66042808704ea08729cbc02b01a206229cac74b0b2546068c08718a727081477953919ef2405c1028f20a71f0134057538d85320a6c386431781020c5c3b4538b8c4a032c2be53898a3610fc24a84df8fe6137a9c3c10d0af94e1602b828d0e6d147e28f843f0cfa12529c1c0830a3a200a9c0c0eb01ea38729bfc28d05494df60a78390a6f7012c07f830b015d4de612183ed03e94dde084823d01c54dd611f80e2997f1aac3538cbe99731a84352869d19714dce8b390b90cfa45429b8c6a723054dbe8b782d0a6db4d9c071808707ed4dae378874910c94da69268090a56f039c01c92ad0c8a15e40ff92b6a6cf022419980e2a6cb1cec3a8476580aa1d9216dc29105b54d8e08181c900f14d8632e935f8e261c329aec35d01420c429adc241023a062223fc52f08fd488e113922302e94d6612183ed066610523c9c08f0a0a1e4c10653578f961f9a9aac40706e20fc29a9c0a904414d462d98592a69f20f43354167822e07d20b0c167003a05829a6c33308394d2e30c84f6a693177499e53478a721b829a2c1010af911fe22584a088eb11d4010847ea68704040575341809a142c2228476a67f1f441bf533d8b06168299dc36b07ed4ce641e8668a66f207c2c8533587ae0e42999c0a9266307ac10f532f8e0e19ca996c2e507ed4cae2db9321a642164a994c6550d714c9e2758602a64b07ac30253238cb200da990c82510ce1c7298fc33308354c7612e863aa637196432b8036a63316f438e53178b92164298ac5830c051fd61a887f4a6271c74988d243084d4c3e13c826d01c54c362d8871ca61705641c75309829a1682983c34506094c1609c820ca6070fe4213530185ca1aea97fc1c504354bf632a8672a5f70b941f852f9810601f428052f7a41a1e42280c5470a0148ee03f807d0417095c105520d90c21c72407c33307da48ea3c9c80f0f251fe602b87f92466483491a800d055d4bd6041851f10054bce04280fd01c547368e680e3010a0872978c443098e127a977c04d01594bb622284fca55b042c95652eb887e12d43cac4910f2a01a2974c7730eb14b9e32d86b8a5cb011405652e3848204740fa52e18bfa45da96fc65b0dbd4b76091836b03e94b6e396872b05094b661e78188a5af08cc1ca8170a5ab045c11c821103e91eb60fa81f9024a180a147c2fb051e1eb2969c74f00d14b4632782828e831d041575295847a0a1a943c2470305456637092950dbd45163319286a28314ac31246898d12145c29091408d13456428a91448d071a0c344870ca59f0cb41b352cd847a09fa227c44f089a1c32907d20f055d4b2e9098476a59314a4250422f8fba08ba963c28d2456483c15652c586d20e22961c74f0a2e200a960c05d048e038a95fc645050d4af60d6815ca57709240c052b9865e1be41b352aba556106a939c05d24e54ade27f8092a56b039c01c8064a56703842bc52b182124abe3278578a55b191414252ab883a4aa61b883f68817102c07151a184964682953c15f02ce04641c452a58dc21b7c951c65b0d7d1b3636680e2a54304540c4479784c6024c3ad8796a53f484c23d529d855e0054248529b8a724a028d0c33b23414a6629a84a4a52f195435f476f8ede1d7294ac65b0d2d487e90f8262a433110c3a9c535093d019e3a9876f0eee486403352938a524a32948c529093d4a3e1bf87c90fca1092946c443093d4a2e01a84789027200c409528186761b8293cc443094d1ebe3d782daa4db091c0c3525b8ea601a292bc247242b04540c047ad862e1eb416d5209a4121de490a52558ea60192917c1010a1a02ba914c44308f5486609d85b502e548469088064a4271124223870c846308c4401520b867610723e3c3970fa61f1a8d7c31910d703ac020830110d521c6085857890df04540c1486d8e9e1e1c0ee43ff842e4a021dec3ff0f4d0ed61da870507790ffe3ee83fe90d701f4914476780fa1d9a431c05724151e8e02b87a28e7f0c6439f473980b21ce242dc22724311dee18d877a90b314749174851844e49e2427c06124d9213611392569097089c909484980fa496a41fc4b9235d01a6029806880cb014c032406780a6019a156c0570559025603e8094812f01f404b41dd80fe07720efc07f03bd124602c8490812301f4048448f80b2123a24ac0590929124e02c84928563015c158417380aa05ca0bac05502e905c602a817089bb020c26e409380fa024a26fc08309bd1ff643187fc8faf218c3eb478190c61e0241dc863107d2036437880c8f6721bc3d9478f90de1e3a39ec85b0e791e7e42d879e8edf216c3b7480390d6495239bc86b0e6d1fb643588028fd71fb43f547d18fda1f423ddc7ed0f751e163f68784907320ec41c482590762092408c83b1021200641d880088832164220484790b22122407c859101d1ffe42c87fe90832164420483190e2211a3f0c7e1109920be3f0883090371f8440d482d905e21423f7c82f10951e8641787a08f37213c4164745909e1e6a39dc86d0e7511063f78440802f1d1400b473d8e7a005a39dc73b002d1cde39b8016845f08bc19083fea413015c90452158226015490a41c7847a071a8e7c089239d472604491c8a39702248e551978216465a27ac08b09e902ce04280b2815f021405744f7811613da27dc08b09f50b0e02f82c285ef)) (q (ReplayFast.packedGroup 6 0x35c39680c92816062c14387c10b6250a449c81990bc224eca08881d0b2950a606d80d700ba18947d34795802a001c3ca49039206017402d8dac92071cb4a05890302de24f44c694252851240e06b872d0192502c0c5828701b6016c481942b8c4a39d2481d0b701ae1cb4064940b03160a1c3e08025003224e448185e11f6b3ed40b183d1277542de06b83d901b6189485b542780c2017402d8e59095a3942a0ec06100b639dc2568e6ca8170f64a05941ba84a42daa05c95f0f8217b444f53bb80ba016ca0e50b780c2016c85b915509763ad285bc4af095a3b22815c1330b311f063e083d920565094030805b1d8612bc8a7502b87b214f481590b70f82035c064805d11124eec1f183d1050e24e44828fa502de253285bc7c107ca509488c47c187b214f485b805d00b60f94815942503aa074c3e0872d0512502c0a68e570972252aa05c94d0956506a85bc7ef2057018402d84d89f6b1c441e3940a8f831f042d985c712991f064a985b5131919ae9e6866a86931f041a443d9a84a0f62740cfb51d02064c8154ff980be017402d8e8b1f7e064c81947ef8fde3fe44c685d512993fe62df85c312a51fbe44988890b7622321ecd42707c60f6402f87ef216e01747fc899f1cae509c06c80d7019250ac143906d03260f444418395083a44e23f7c3d9133e509c02e942d1fea50bc1f28e5700ba01847f684b301ae03241438fa701de067c49c88930b66222c02e80611fda017c7e0871701b603240358fff0eaa118433d87ef0afa1b94357542f87c6509aa16d42707c6267c2d383d91cae065ca13942b07a2018406b805f215603644418395083a44aaa15c3e5284d395e030805d00b63b0c72b85a71d6950a606b80c900b6062c12e82871ce94b7e34b92df0d31509e1ec942500ba018402f911922123f6c84c85a70e4e1c3c4cb867b223d509606d942381ae18929ddc0d7019201740c593bb284a065c0cf94231f4150969dd818b01ae032402e8fd90326508c82553bb8316035c06493bb28471cb414353bba776017402d94219d42065472743d981b6035c31283d8a83b45a4a0e8e3900ba016ca0fc18d1c9d507602e91692777016c7345169a2d2064c0cc8f4aa2d33d6c0c78fa0a22b063c7eb43d98e4a0f6406d80c9222a455e394857ea167064c8264ead80ba016c72b93bb1ce90f66a0e818b01b6035c06485e10c4a42cc1ec915707c60a1a1ecc0d701b618940c58025003245a40b183d9078e3ab28b4c05d00b645a472b93bb831a390a8b4c05d284a06647a84ead81ae036c31294210316036402e8025003210744818ead284a0664a118f509d5b017402d8e57072a3ab28abc05d00b639d4a128fa6a16745a4a0e85e101ae036c312942100c2017c02d9419283e4eec85991570df60b529ddc0d701b6189402e93baa2d3507406b80db0c4a01748b487252832507c9ddc90d2776265aa12c18b01ae03240128019031e064c1f182871ec2508e1ee8162a843062c06b80c900be017402d802500323a347e0818f032642647b4903502c60f64143516981b60364030805f0cea1b8485ed157217642ac33b90bca2af45a48aa867922ad45a633d867d22d142ce030805f22c6452c33d90b2a83b227c1f2941f01ae036c31285ed283a506aa0fc0db01b2018402f870f0d2e1a6439492dea83b257c4f08489133d506e0309108a833036406b805f00ba0ed438883bb0e5a0dc420d541783d6086a481c90b04ba240aa0ac7c90701504e19e82d09e93018402f805d032606647a48f4d0cf63d4a49cc9531112097449c5411931a097449e540f82de22967ce8fa90cf63e8a440c8a5110124ee445897504ba24eaa06c06100ba016c7e98e9b03264112a05c05f00ba0da41dd540980c2017ca03c6530d2d50160999350a8071ad435b8690a8030c643fc47398e720aba9ffc7070e160a7292dc37107e5153e2a7925b10294ff602280fb00f14fee32d86c0a7f3037c06781b5050d4fde36a865b0d214fd628593f3888a13d29f8c31d01d648d2404c4dd0d8e20b440453ef81fa084c05553ed88a61c329f5c0c9018e11140278036835306a40c153e9809e11e423e859f09b14f9e0908188971f08540b34ad9a6221c7a410c59310421f9a55dc21d0442045c20c4a25944a2aec501813315b12aee096813914d128965128abb025e2e3a440c87f111604e444048a5a7ce229409988aca7cf04bc09688e4a6734ce442f51db811e476a9f2c58508f1209e2ca882727c71f441c153e18d5619a29efd3df108219aa9efc7cd07054f7611e9366a7b7204442153d989ca143a9ebc36f028e0e3a9eac0a906214f4e22c846b006d476e10791db0b2d49de00e9276a7a3177c99e53cf809a02ca951c08b01124a8a9e6d33f10894f2e04280890625483e9078068a79301dc16b481d903a20a42d553c78116022438086bea78b0c0478253c38252164a9e0c08b010e181a9ddc16f1fb53d560458089252e0214017801b27753b2e7ad8f5504063b2a9dfc5d1277b04cc9db53bb8a1e159423d53b982724ede1c093b58fa24ece434871ca76304b41c04923a756248a9d7c6c9105a1da28c1c2a123054eb604580850ad6143a9d5c08b010e4e7a9d4c5b90b254e9e2c993a587024e8e3e88826a7430214043821ca73f160c304539d8a7a1362975c51b25d51d361cc871d0e9a) (q (ReplayFast.packedGroup 6 0x26bc355871f100212fa92dc5ef07ca17c234cc4a9012a036c064805f00b61a643248e57a87215fa42cc67b0fe62162417c80509b91a6602d8699105e395c74f482f8d3212bc48146158efa20bc30a469980b6018474d86992209471e3a58590a1133fac25e8feea0d343b425e90ee812b02547c4505f81b2035c7cac733083900162908051046a16a443d80f10632200c3b2874f000a019204ac4a901b60324030805d00b6025482f94431d36393c75086fd0afe193c7ca505f80c2417c83484b3095e444a834d1070972441204ac09513713ace030805b1d6a41a204ac1bf087212a406d80d90192017437e857f0af60d9c395864f09fe0be47599089096a12cc286906f1ff6424404a8f40a11306fc02e805b2112395476285a9238d42260df85a3133d3ace06484a901b615ec030805d00b642247598e511d6e16948e3c9990d5a2672844c4ff00c2017428691c7097a422482e8feb012a3cb28e3c06100ba41848468fef1e6202560778193007a48ac92680949d6316a44c649b980c2016c4dc883f24b6471c758525b896212cc76049b9a4b626e48e3525b80c2016c8db8ec4a3570a444314eb5896626e625a84af22c106fe4dc81bf1d6a01848d591c70c86453c25e9154a38f01843fb51ab895e12d425991650c864582845c23324b93ad60df806100b63ad48db8eb700c2016c834d1b71d8a018402d91b709563b0282fc06100b63a6c75084ab1d3d3e5673481d51f693ad64dc81bf0c863ad27c4c05f28153b2602f805b28251efe3df83809d6b018402d8ec31d6a12c476441bf937219240df89b900b63e247ca8ec90c7e26e27fac1eb24b53e5602d84ad0c7e3afa7c4c1bf1372018402d863f1d69395e25a91168d3312ec88541bf937206fc34c863f1cad3e1e82484af2089395e0308f870c9a192472b4f879f0e018402e8025003203bc7ca91091fda167c0e2822702be07fc7c4908a9f2b12bc25a864922c53e2690f922a9f0f018402e864d0c9218fc72b81931fda12bc7fa4e57a0d212bc82f49b98d3250ec4dc8e571f0b12d48e34e57837e036c06b898d0c4a395a721d3950e3d26e60df87c1138212a44dc89750b9a17bca2449b9837e1a643e089c11f0a01842cf846d13721aac8a881bf0f82390c4e04f858952036c064806100b600a400c857908ee167c7c38f850fee3ac27c3c4a901b603242bc8029003211dc2cf806100b61fdc7594f8580c2016c41f47f78fee12e425d91508fef452425e914c8d33018402d86991c761fdc7c18f4989763e223fbc6990fed390e2e0898c8fef016c0308e3b1f0e036c06b8f89097a3e1431e86248d331a6425784b509663e4c7c78f950c7a509234cc05b1c8612a43fb86990f821fbc2fb8e408d33016c02e8e331e9238d47da86991c813ed60ca85a711193d2632086451c8212ac71f47f780b6390c02e8e331c7206fc3fb8e350396390425585a71c7e19144c647f780b6390c02e824f039e1fdc34cc63d0d31250e3a587188fef016c3fb4699903a38fa0dfc05b0c521a640df87f7a84a390a005c7f7246646ac91a800b02e51e0633d944b13bd06fe3c086290f821a64254806100b606fc74d8fb51d651e063149440837f1f04a168699283612a43e080db019206fca1b878128a651542bf894328a219f47a449438d86018402f86770d2a225c12e873112855156a0d86990f0212a43e0805b28a9514e25487c101b6032402d94530afe51567da8ebca8a712a43e085f700b63af437b8ec6a8a3017c02d8e8e9e931b0c3e0941b00c2017c34a8f48a86f1e0434c805b038a509476147818952016c34c94371d4106fe02d8639106a21843c081a7037e513e38e889c837f513c75081bf1cd1513e0e281bd1ce551363298672a8971a9435589c8a817016c16848019002219a4a2c8bf04ae251234cc69928161f04a25944d238e50b4a2451c78966471aa26c4a90f823ed2a25c4a90f8212f425a8fb52893036c06b80610c4a453aa23d43f0afd51161ed8164a87f1cc48f254238e620a1a8e3c0db284645927a4d1c713bd1a66a0d84a901b6032402f8699096a3e3c7b5857f0af2141c37284ff1f16146c21f86f71f2e0c9433e88089baf01447a4822710ad1a660308dd68d2b1a643808694a3cb035c06491e4a8170184a058f73096a3df2a05d43f288606fca05544380c250f2a20c7c1285950f6a1e84bd0966442aa05c4a90f82502aa1fc4a90f820174a1f818b0baa502c7ec8193209550fe3e0806100ba016ca1d81d5113a174ca1ed107096a446aa1dc4a9286f1f04a1b54398dfa0b52a1bc59f0bdd50d609d858f0bdd1dbe103876ea867063c7ae5431a6721c7aa17c4eb0d71488e1ca8323244550b62e985bb133950a602d80611b6550463e085eea817167c2fc51e583960a1a85bc5810e3d1fce3f984dc9f6b07142fb4e5d887e137270dc85f12771f241bf490b921638741028e5c9217081c1008e1a920b035c064818b050e4eea3b7c0930ede04ea481c06100b63a6c2568ea4903b018402d8e45095a38ea3e0d40b0f8242dc40e91e502de240c2f0890507a25062481c81d281647940b78903031e064c06b872d0192062c14387c10b62009400c890b12763ed4483490b8316009400c8fb512154796481940b103a063c0c990b70f8216c44a6898d0bc225bc49dc63523ca166240ec903216e) (ReplayFast.packedGroup 6 0x223475085a90c7a3a8a21bc0db019214342bc872f0af5019e00884a901b6032403084af096a019c07380ef287a445c792904f0a1a192c2bc4415819200a400c8479015e0b6c33382f90ee21e841534067812a00ec0328011096a12bc25480db019201843a787ed287a445c033864b0af213fc283911107b3146c72e40678e9e1dcc3a880950076004425981290952017c02e805b00a20734439841507b2412c7ec909710d62144113810f221e146c21f8066882b016c04a812900ba0734439874f0ee61d4400884af0076017c02890491fae42544288227021e05cc241848700cf019c39d43d980b60254094805d039a12a43a8875b002212bc01d84b301b603243248579112613fc2868437082a18341ec91c5289d10de7d089a31db1105602d8095025201740e688730e9e1dcc008810f082a4134216c2350b5205ca20ac095021e1d3c3b987510076004402f8051109a214411384830b52121c39d909900cf0aac4014011882a50a404a805d00c200447e9818f00ce00ec25480db0192442c25d91050c9615e42bf84ff0a1a3c7407380650ea21d6c04981ff0e620a2220ad42900c250f4008c0672852018421b801120d200440338095285210b420a42db819200a400c80ad08ee07fc16d442d80c212a406d80c91c6e4abc3fb4415882a043c0c780f1025212a406d80d70192018402f80510fee1eac4358857097a42b48a3831924361d3c3a887730eb64b5c896842d256e1e1c8aa4857831e03c406d80d70192018402f80512152215c8a18319243610b43a787510eb64adc3c3914e90d700a400c850723124cf423b47ab9e6212f47964787846a4e0a20ac06100ba4222008c4a9012a50a40338e3d00210776180828d063221ac0ee84210eba1e7c3d2937f055a0df41c983e683bb0c040484011839610dc06c80d70192018402f87ab031e043c4398ecf085a479413f864103fe3c5c25d90a721d6452c18c80f1243608d43a780110f0e0e4c20a81dd111e07ac80e4f17831e018402f8051215a45348779155063203cc90d823525853b3e3d5806100be3b3c856914d21de44b418c80f321153b3e030805f0976429c8759127063203c484547ab80c201743d54e3f868a10aa71ec0db0192192ca23485781e2018402f805d1fd642a48948319211510de03084a9086e1fdc06d80c90c9e1bf42bf4437886e215a71bc50d0fed215e32691e480cf019c0308dee8f573fa425d8fee85b7163c09d406780ce1ebca1484bb05b60254077803b1c7a1eaa3d7c6291c6d1eae030805d1fdd019e16d806728520254030910500ba01847f48227021e0664077803b095226e403286990ea218a43b6813b0b1e496a16dc067285202540cc80ef0192018402f805d003207fc103820110ae429c7f48f2b203a089c05582f905b60c2c84390d124560a3418f87ae85b7009402e80611fd2017c85390eb1d9e486c92e874f224e1eac9bc82db21a1215ea14806100ba12ec7f794290976018402f90ad012a07fca1484bb1c7e081c0308f31285202540648019015a02ac42b830b09760184797850b1e2e4234869808310b53cbe289850b1e2f01848a34857844e009406b81f50976066407780611d9e3cbc78b88570a26451a797c0c90032142c0564f178102020c86783ed24ba4492767c061004a0c64191831f21ce4de48604857844e0664077803b00a2215a71fc20100c2407a42dc31f10b538f61138698916738dc4594e3b844e03bc34c406780ce089c02e806104563fb4a1480950c860174030819901de00ec25480db019215e427f80650a1a1d4476d875b1345019ea1480950952036c0648e3b0af215fc0338e3d09fe0664077803b00c2014437e86f700ca1d3c3a8875b13463c5c79983190a0e4bd47944e3d81b60324254876f8a1a15e2033c0db019212a42bc942900c2025402f909300ce143477e406780ba018402f8fbb021e036c064857909fe0664077803b040e268c3b7875d0b1e019c92d90a89c7750a404a819901de00ec71d92550f3138ee3149429012a06640778263012a50a471e8207033204a402e80611db6016c3218f2f0c92073c71d8f2c9c7b07fc06480190a1a02b271dc5a5111938de317941a9baf0c7c16d49a3840e268a148c08105221cea6dcc03f134703a40494859931616c499e896e8f2f081c3cb481d81d21dba400c719100213023f9c05b1b711a660c9851fa43e01920dfc5a91119025604a81bf0952036c064805d005200644d1851f08ee167c34c84af096a3d4c7c785a90af2177c325888d03263d8a34cc05b095200a400c84770b3e036c064881d1c7e19242bc451f8d3202542549395037e268c04a8e3b0a3e1fcc42c84b50c923e3a42cc4ff0a42017c02d805110b238fa3f9c05b00ba1fca28fc05b134606fc02e851f0b521fce71984b51ea5147e71d81bf13461a6425480951c6e12d471b84ff0a42036c064805f00ba3e3c7b58f530a0e14342bf8f8b1d9e020c21f803901ce1fcc24a851f1f2e1bec7b883191bae50fc7b14e3780b613fc290805f00ba014471f8e3310b338dc2838e3d087e21647224e3b9346016c25784ad1c89268e030805b1346502c7c18f491c75504e14682aca8171a6404a84a9272b167c0e287250be9268e04a8649012a12a40df860d0d32036c06485790a0e496c2cd86030e4a11b429e85b11346)))) (q (q (ReplayFast.packedGroup 6 0x16c7608e7f0cf6010c146938510c61dac191831f02763aa42438e92855f12a40c581cb052200a400c847b0bbe1794049817108f213fc087805b00a210dc71486151c3905c602f805b1d1210dc7104093803212a4014847909fe11ec2c7810f00be016c01f8093103a398a049c08d003212a4014847909fe036c06b80c900b601440b88e711cde15fc28d843f055e0b6c7339381012608d4a1542db80c2017c02d86fb1cee1a543c042af86320c9473386fb1cf10a460e5818b021e12a402f805b00a200a400c876f00fa00fc1488eb91d1239c428d843f044e081c074817109fe11dc2c785df0bca04ec242876b0ee61cdc155885085231dbc25481cb031610b427f846d05221bf41574291807e017c02d82911cc610547434291811a12a402d805102e2399c73793810632146c21f8093046a39d431e9410812701440b8803f011a01f4087805b004a487416d83950eb60a4473580931cca07fc9bc890a82e300fc03e810f044e03a40b889a28edf072c0c5810f0952017c02d80510ede10dc2168e291c3a388427f86158106146c21f82270c2a389407a83190d31185621f851b095210b427f805b00be10dc71082af1c5e1b9437d867b0c2a38c23b7c1cb0316043c02f805b1d723a24738851b087e089c3b781730efa1e3424a867b1d811dbe02d85a91d7e18fca12473d8e7a0064254802908f2036c97e84f68edb1b2c34a473d895206fc39e80c100ce072c0c58095021e004402f805b00a213fc285876f0eda1dd47448e71044e081c0748db902e31d743ad877705b605cc061848302e11dd604a803f018206fc03381cb031603b4a0e82270f5e1e5a3b6c0c10022016c3b6476f80b601f43b6ce2b095a38ba3acc5ff03ed1cf6283842c8d3320bc16dc77505b61d8a243c05b004a07fc10093791cc1121608788030ed650d216dc48702e50abe25480db019219242bf40c189520abc21b82db002212d40df80670396017c81b82db0022025401d81bf00ce043c25a81cb0316014477a80e7018240b2216c0db019200a400c85790bbe11da16dc2af002212d404a818b037e12a416d8485086e10b230ac325101110b6077803b242212a406d80c90af213fc02884b5021e035c216884d0906121c0b886251e85121611380ef0076062c0878029003218a431e85df086e11dc27f87970c2a10b47a142db855e004425a80950076062c0df84a905b6177c21b84848c2b03bc9084485837e18f404a80110952017c014801908ee13fc0878f012176268c974842c85b700ec06d80c900be15e427f82db0a0e3c0485884159346146c21f87590fda137216dc0db01921dba157c011012a00ec0df80670396062c30a82af01de121420a8065095e017c01d810f09521d3c3a887730fda1db442682db0906121c27f850b09ba42ba20ac0ef096a12bc01d810f095201448478065051a1d3c3a884150ee6142c426915b0906020c39d448581de12d4257803b021e017c0288485216a0304847448581de12bc06d80d71dee48ac3a78773085a189479e40c180fa0302157c4af096a41aa060c28d018248ac241936481830a3403e80e724561d3c3b987f1270a05cc24280c1055d18562ef8629095e12d40e5861521ea12a425784b50192017c00c90b520d61a640ff82071e7e4d04055915b0616423c041851b10b6435234cc22701de00ec34c461581e212d4257803b0316043c032874f0ee610b431f9162837f004475980110f0e025439e818f00b604a402e8615039e06fc32188588c8b081c1008eea8c2b02543c386450c52004439e818f021e185442cc011096a12cc8b24787812a1cf40c7801100ce216443585a90f0d21ae435801090b3004442c8eb110d73e1439e48598952036c06489b90af213fc008873d096602540c784b5095e04a402f80510e3e219c41c90b910d610dc8ae8f410a3610fc0b8863a8f0f26741f2888c8e7b025439e81910022169c0338129111a0f944ce85cd10b11cf604a80110252017402d873d0f0e073c4398487111921ce39e805b012a04a402e8787039e39cc02f8e8b00ce12a44398393072a3aac44184371c5a081c110887e9107016c04a812900ba073c7398ebd0f5e417c449487390e6089c02d810f09520144441888f243a03dc0748ebd086e38b2447c05f00b63a2c18c83251d2e3b1c4dc86fb1d8a226c1e886ad11391e1e0088eb30e7a004404a84a901b603243c3857f0e62016c00880d70192025439e8787050a12a406d85790f5638b40ff84ff0a7a093c44786251d85223e04a803f021e00442d4842d131a24f43ba875b012603ac42bc42b0c761fa641c87e88f5712a421b4787821e016c31486451d86185611a85210b521854216473d802212a404a818b00b606347398eb30c9e036c06b80c90e79019e04a805b00ce1e1c3d5818f03223a823d5c7870022017402d8e4f09663f623c3c0950252019c9dd818b00b60044254805d0f0e393c25787ab22291e1e02d8067012a063c09493bb031612a43c387ab81b6035c064864b0e7b508c2bf406780b6019c39e878792063a7a3b8c5df04fd1cf602d805f0952036c06487711cad05c601f807d021e089c4d180e90eba1d643bb873d10060aac0b847718ee2019c00880950252017402d864b0c8a3a840e98ea30b4622323b8c05b00ba019c7278011012a04a40e68e691f6a) (ReplayFast.packedGroup 6 0x174c2eb8a56a0bf037c20e504d8a661bfa503c257140d412604585a1088a49d2663c6a70d52331a81dc3c9076940b608b815ca03f4bc434a501d8a9618ea802c01112bd3ffe008895a9fef33346d0869f1b2d3fbe121841a9f6b00cc01081629f2f00c420c4f918b6e17246974f8f82520e027c6c3f9072d3cce799871a8ad315a40714f3d80523cf27c5d24f0e393e162de8cf89f070d6c18a4f718d4e1c6a7a4c26901c53d0e15e86949e7f09c40b14f3d81b613f2799c85f103e4c5a421c82510853cbe14d86729e5b16dc2e68ca09e5717242e68cae9e2f17242db8d309def16dc2e68ca29deb090408e81f69dd7042c2bf4ecfa5ee38f2761c6a70de1165e41285969d831c3c3484ebf9efe1bac7bb4ebda1ba40ec31790e09d7704e40998a0c8e6f16f42e98c8e8db71b6c39b4eb982723ad61c0935708553ace09c8afc9d6320241074ea98856490c38d4e938b9216623bcc77903a93a3e01380d905ed3a2e1ae83149d130eec20e4e8781ba0a1a73fc357062939d66d3854b199105ce2d9813904ae05cc9a84e6f8b8e16cc6504e6ba74a4d42732c5b7277139862e493b89cbb095c9894e578472038a729c2551489209e09c882692af00444ab494b8022252a71ec257041138de2dd8cfa9c6301dc0e74e2f85260cc417b4e2b8b8e17242d98ca49c4316f45324e1d84720a1270cc359062936e67af8f8d0c5e3e426c5c3350dbd330634d866a8a9f03cc2a74cbf8492062265dc07d27e132e6295938a996b1a7465f49a3865a4dda3bdc0f50ef50abe12282ae8eb309143ac41bf81fe06fa060c64d018100fe01f89a2835308ec0d449b981e24e024c6c24b241525d611f92ac927b0f541c8484981ce2122485c36b07e1240e12292e091671acc8e7489386624612447c84d10d602ba441c44509ed13e627c84f7006a114499282f490e70b2c37f486b803e008442dc2f101c213da42cc1eb0c0d214e0f588518c0a1c2c1fb484d819a033c178803509ed20fe29c882f866a038a40ec2f106520b42404d1d507011fde2a386328fe70a8418347ed8e9645e23d7c6a10e351eae430871a8f3b07ac2424799810201f415083070f6a1e5e3e5837e8f2b0dc41db478d82664ea23c3c7090d2d1ce607887388f031c2c1dd477d86d60fca3bcc1872542075a3bac533066a1ad436e47398f2a1ce23b9c5b70b591916322939320091dbe8b48ea08ed7043408486508e831c4c251473d8d521a8c3568d8a8db71b6c8db47378db63b0441f8ec48db73ad43fb46d98d361aa43538cc08d3332ec65c8cb480cb00e403246158ef205d22a9c0fb25c9147e02381150356057a243c2e3062512162c18604887709140b344378e1a484c216c65f006d10561fb841e85b70a4c8e4406581ce4da403242af8a6217fc31142ab8cc213a435c42678db2038436d426385ca0c320dfc30b02e3013405541378b7216fc2e28d0e812b02544ba85bd12dd02562e485b71319019e34e8017a6721c6a008c05d0022005c0338095096612d47fd409580ba016c72a84b11cb1019e02e805b002e019c00884a9012a04dc7238e3d037d04de25484b500ba04dc71e8fa8812b05c402e80170022025409484a9049e098c25784b504ce08847fb805d01b60324030805f0afe1bdc7708fc320021a54103867d1171099e2548437026d098e04a801700ba016c1318e19040e093c0b88011025212a406d80c9044222cc729857f00b6017402f8e4900c21bdc72c86950cf622e2131c05b002e01743d581be82e3005c008809502e2098c25a863d0c960174133829104563ffa148c05d1f51099e25a864b00ba3ea425a84a904ce017421b8ee084cf0664077803b0c52081c28f426380b6005c02e8dac82e3017402d801702e206fea138e5282e3004400b813780ba12bc25a8ff6816f084c0564017816e12a400b81bf00ce004404a812901b6032402f805b02e204dc0c7826305221c9413382ab1cc639c433d89df289611b42bc863d132e16a475642ab8952017c02d8e3d1d1219ec4ef86ad13ba50fc32089970b523afa133c18f0952018402f869501b6032402d8267018239c437b857e8523016c39285f904cf19243268e7084c7016c7608e3d1ced05ce40f88330c7505c604a818d026f005c44f40c18876479205bc011095a12bc3f94093805200642878476802f004404a8067037e030439e8093095a017c02d8e8f012a004403381bf01821cf404981cb283a12a40148019037e02dc2ef847709fe0254008806701821cf404985eb095a14540c585b1021e05c42418017012a004403381bf01821cf404980f7044e12b428a818b021e014409b80830d3104de02d8eba802f004404a810f037e16c40c5806701821cf40498515095a02dc2f584a9005200642ef847702e2120c07b82270c52014405e8319064a05cc3be879d10a2098c1558017026e04d41ed88e482e7004407b84ff0c5212b428a881b0aa605cc4c286f110a6207c8e14173a6d61c620b8c0f7044e18a4028887b133a05cc3bb92230eca1e6418c826702771d1c38f40b78022025403381bf01821cf404981cb283a02540088067037e030439e80930f5e270a049c4a90396062c087805b00a200a400c829108f6163c2ef85e5012605c41578eb91ce2020c21f813b016e3b0473f867b00860a343a0413b844e10fc28d8083021e)) (q (ReplayFast.packedGroup 6 0xddc1bc941b042a469c0648f3d0afe024a3f7c45d08e21fbc687802500b601744a74d0f88ba11c43f79447010e034406980d523991dbe3b78ba292a74ed484a87348047021c01194268fdf09cc21a821102c60094a1347378fde38ac39b943c929f07540b1476f88ba11c4a088c911a1e1dbc2318953085e0fc44a7941a92a7118c238845d12a6415e38086729b734584837862f22c9254e9da85ef1b725044398939320ae254c01280c901b63cf4a04858d0afe50b428793bb042610d41fa5393806216349c9543fa8360fc2a16c7152726226482b514b8fde38aca0e8a71026e33fa3f7c7ef229650fa6dcc27304364d6c0e84d0f8ede11c422e837126aa510c648cf2f12a750b482b47ef99ee343c2e08c908edf4ed423185ef08e2254c6dc83e72882009402d805d0192035c3f7801102c60a1c3b78888a88344dca234db992a64ed4231900508e211746dc94492882415aa24c08701a2034c20e9426a88304f422e802d239d36e6a08941b20ae00c432c858d0e1a513438a49538c3a4ed423185ef08e25104a2480250192035c4a987ef02c60a1c110850d1b72252c0088133111151261b89443288f11c422e9057006211748e7544188c6255ca20494f8022253aa20d44106e2510c22e813d239d510e043802d26d15106238845d28224b5c82b543f996216d469a543d99fe16ec64c543ba6d250e679783f6970716f45c154378a621892a1ac6970d220aec36f542d81b20bc2a15d3f107e650a611e821aa84f0fcc1fa80892835508e043808907e950762eb85bd0ba6294a89bc0c701a20a1c9d05057a83600dc0f39368993b415c2e285d91939415e52a85c114e9414e82991370c62415a829c62d0c56414a82ad055226a18bc89c541b86ee0de401b5411810e021410f540b850e08729f8c21b043e03f414353ed820215fa9f1c34508494f361f888b30e194ed66b493a58b064eac3ce81eb0c1214c48638624a72b11b4441539386ee196438653658b7a174c653522d80aa48b2970c713057a194c3494795880e0dc41df87950796060a947c6970d26432e29b849ea18f037412591d8a07304a49db50298bda4672767c139070138f64298f3f0531350e0478dc09547178c5514cc5811e3722572cae50d4e1ab465b4ae59b1e1aac66249eb8e2e1cd2404c34505424a3a39dc2a126e10a7e38e885f0f923a245ac40ed81da35a2145c2570c6903b639787290e622ed484a879d0516160c30281d9215a27ac39d8da90b0618140f890ad0f3a022c6bf80ed0b6216f499e804f088a13dc06d80e1019e469c97782e106224d9419e8ae518b634ec6a1869d1d5103b65868d7f18fa076426d82571d9e04a4096933d1106033c2938e1d19de364c55385e3199203b42a1829f20511cee6d490950b061e7430281d9051635fc39d85b10b7a4cf40948ae5101238f41068c47011e2cca39dd0950f3a0a2c6bf8b0d0b0618140ec873b18f927ae045844508ce11cc27b8957006e033c97792e108ce36a46bf8c7d026a2c3439dc71d10be1e3c67792e516d9120e29388828883431c81c862f21950a2e84a87310f3a11844ab84e7215a022c2368d7f08de00dc5da828b0b0618140ec84db01d904d62de85d3194103b663e8da91b262c344f689eb1992095c35585d30e3e217c432886710d21e3c41c87eb1c7a082c31a863b23c610ac095813501da08dc28b831b0ec61cec6a4848308814e2e37186fea7031c4c32f870ca6ff012c07f80aaa6ef09742c0536987ee0fcc19982f0a6cb00c41bb843707e21c4c20e4ea984ae3aa29abc70907e116062c0871ca6731704697517fa2fe1c62991c12904194c0e99e92f5888a4ba60278478a5cb023c10552e185c20c4a96bc6590ce54b0e8d28694a56f0adc32f829ca55f0dc420883f0a55b178c2d0527582524cf2932c713086d49761b887110e19496e3a3871aa4ab111427d5243883a0fc2915d18316b1171e2e38590a1cf0af487352238b6e34da58ecb1d16ae05bc50d521f85e20fc290ec0fd0155486e0978a2ca4231c143848690a3f70b6c9aa467f89121a942e0867f0e3920c6418885c8cff2194423867ea3ab093c98151cf8ce611c499151c987f247ea8e1cf851a0d46de2de8b8a9e7f42b427181eb10a6181438583f30666142c23882f1043a3cfc01393dca30b0dc48adc713077545562d98ca6a29716dc2e68c9ca19f1c4c86751478c021c328a1c0dd04fd449e1508e1b9c361c7279fc09f043a3cfc10f478da74a1e32892c36524c944562db8b96a1eb0a849e6866e9d130a841bf486b88a24fb242dce611ae90a6642d886b111e0b6c04584f903d6087407080df09da469c302821f23b20a643818163035206f41398e88a1df14cc07150eb86e2101c1f950e78e261e52870c1292641216e018803310b543769f18844a1a71a74a1850d18b924c82867c2bd0d2d43061ad830ca177114c33250b58a4e4132858c2d7215f154c18a50ad8b1607cc30250a78d3a1c6a84cc1390b2f0e042cb87cea12b348439490951b521cbc78b50959b52424e8e3871ca11f0dc420983f0a11b0fc412181f692a700444a9508b84ae094c5434d299aa216f46945089811645cc2d08445028a00da843c1e7043d0e0e9da8382a0d31c441e8872695a31a9c3558ad09ca7022c2228036995b394c5634a5794ae32b42ec8a8694af) (q (ReplayFast.packedGroup 6 0x412aa4fc7150e1952760f28608a93733342a18cf2a933046408d870ca90b033c06f8286a90716840e58220a8b70dd41db4f4984e23d22a12c24504394fce1438218a7bf017406b841b0769431e04e821c95774c3c071809d157521462c586048053195417286bb0052431c0f5885107ea0cec12592aaa18f431c9e1c2e51f1f02a418940298caa0b9435d86bf01161ccc7c790c705ca195435f86bb0a663cfc0148705011611c49ea84e90e62506ca04918ea18f0b9432a86bf0d7614cc9f9440b8812102a7c7cf3f03d621441fa9425234100a604583f707e2078c0f5840901c600a427a843327a93cfe04e835d0621326615093de94f714d426c4a6d94f629b252cc5c514dd232652c8c988f2f23243cb85cf0b723292532c5cd0bb229925a2c02b290928565a285b70ba228525a2cb450b8a284a536ccfb0b8a29b253dc5b70ba229ea796cf2d0b9a16dc59c4f2d968a170459b4c4b9e5a32542e08cfa987b30f42e08c4a94b33cfc53d85b514b13cfe2e785b91941326667d8a6d0b863252464ccff14e2170c64c479794b616d453f429f81261ccc14f430385421e5c3da8302853f4f0c14f90c71192520c385871706e216840a6949891930a7c4648f3f1ad12326a418093218e0a7ca4d871d10be1f242ed88c91f1e516aa4dd3c3176952661f38e04975f4d6c10d49538d3a1a9c5d7429fa18e4d2c863895329064f0c14f5497a09e438c21191009193004489388c8a92b07ac304534b9ad2024c2c181eb26d200d49a54953812607ac3ce83f326d20fdc8e889530c32009c9b3534b8f3a4d2c304549385e20cd419486fea9230334065841ca91f0ad41dd548d8886128aa2dd41128b5367e34f8d9ea91715c426c53c3a18e0dac98550c781261ccca4193c306d60a7c8638f3ea8eb0cb420e53c3a78651d4a415489a24e2dc2a43c3f926254f0ea418d210e3a217c40f93c29e7f024c39983710e1607ac99286090c361864323808b09ee087479f8021019a02ba863c37106d60de4385809303d64c94304861b01163cfc06c90c70c8e223aa42c01b02c65042a41d47f1b51254e0f18952a88710442099442a903033c3135443a886024c0f5936923a2009c07184e30c322162a3fc72b012551f62b6855b01c50a6654385c51a5d024e04982991b253e162de8f84a7874f0c1c74f858bae29da6efcf911f09253e0b78dde853335a44a7829883b704440ed53e1907a4f82a39c0af043951be3838585251d10b632e842c85330a646bf539b8cbe4e6a9d2c1eb07e52e7e2e28a90853f0a7c5cf4d298b7a17245a24299a8e60a64a3e93a516b234a4a37547da61651caa3bc713057a197424c8696a8e751cc14c8d210b9251d6a3b8b6ca8e735a4a3994751ad151ee20e833b066e1a52a3cc5bd1a0151d614c8d210b9251d45b6947128ef449c5da547583d60fcc14c934d047a438410d4299853236a24a7c70b129d51ce0f5877d085e46a2a38c3c3235151be8938b9ea8db03e4375831d240951ae0f58d02a8d30d942ba86fea3cf17442db8a74878f0f1c8f35467903e4ea2a32c0a50441518e1a28fcca18f07ac27390c728355186099838085331cb414c4cc185423302a2fc37926d151762d98590a3cf05641c54d6787ba1c9a27cc3e50e4d0d0e0a685e50b410a666b4834303d6253c381870b0b06162c9b483f709f2007c16d91e7212a0a644a98625269a033c1e980af077606a410e4343868607ac049945d0e16160c2c49369003e11ea1a1c34303d6024c4a7870b0b0616249b4801f08f90a660f582990c0d253e0f593250c12254ca1b44f983d60fdc4a784f92352254c1e3934c8f771eec4224343868617b46b391f18e2247c2863c149014a087a6b3c34303d651743859443269a09a4863821d0a16181a1a1cd6728ba160c1a1545d83d6182499284e312a61892a2dc46f08b6506aa1ec7c90efd06ce1b382d0835b06b40d9821a929f253c9b4543b82b20882a05c5310c3d15a62ac8568a73f07ac9cf4c418a8631029dac44f094d359e1ee91a8911f086c10e884d8096058a049cd67012635a227cc60709f2223c42680df2815359e6b481eb2875024e0f593b51ace254c049943d269a1c2ca2cd4370c11024e3968092a8770daca1d54578a8e4c72a2ac0df0af1514e9c3810d01c20d9aa28c1210309513e08582872897037c2be544982aa0e3a1a1c1eb0685511e84a9441809a087a6e8c1331ba150f60f5837128754d361fb934d07e54bfe1a286f0929f007c018894ea3b304cc3c643438e16162c9b4801f129d0cfe0e592fe818b0d0c19f80c49c7b0ca41f84c918a8e4712049c09319224ed471e4f3f883a476271ec1eb1c7a359c79f870b0c1250e6222942d8a6213da79fc3f707e60ccc79f4e3da87611ac22c870b06ee0de48d384f70c11359e0f58e3d0c0d32466488d66a7370adc34b4c919aa232449c9c5c921254d7e1f081d6a39b097421551c5a38a1c7284ac21b043e03f40574f3f85e23cf600f803508ed38ae02482d09a1f194c9af4c91a76a340a52ac5c90b9a174452a494f82c650aa049c093276a253c0f589530c4a11c427186090b16036c06a845d006e1c2ca1c495381a2431a4a7cf3f10b11fbe042808b018e03549cd476f80222222049d3b508c617bc4a987310ede024c21787ee812711c4231845d276a008c64883f107ea) (ReplayFast.packedGroup 6 0x73413988c0aa6b178c99e55338cf63feaa98c72d13ed54be2be84d8a73b018402d939caa5b093ca95c5c90b0154a60c7818d1ced4e16384870107754b4e01e938525a5549e01e885d00d220a43a7882b0b5614843095525815a0c52a91c06100be017438995150e120efaa90c06100be1a52a8cd30105ca4d5a4e0c095130a16cc4e0451d8c1a14720d4c1150351077607381dc80170154005435d86b60b5a1a7c35d069e038a8e0c04f2382057aa89c04700f1215696b93d28f571eac42a550f809e11daa7cc10b247151262ef85a0a8134c4438d5341825a4eda4a1c6a1128546be1ba83730e2650249e94f2b9e5632542e98d0a9d173de4750818f1fb1295604e8e8a9297033406786de9113037406f86de8bf3437c8408f21235e425a0bcc179299a19cc1ea83db0e121cbca249137200a532a194c0a91f0505e6397832908da05e4194873108e217e49a0802500b6017406480d702c60a1c4a58fff0022295444453f3810e022c304534182f20ca4398847125ae11749f986730e0e19546b4885103d218249a084e30c4a08fca7c550187461c329f9c0372a0a021c04280c701a24fca0bcd00502f152fe0688625278105e6194847125ae117433987070e1252fc0bc8e53006e021c3044179827a21440f481270c1205e42718624a9c705ec1dd54bfa5fa35a2a5bc3550da61bfa797c3550d9e1bfa011c0870112034406992ab00450ca696b832906b64304a268673062a022438487010cae1954026809d0e621cbc96594e3004a536ca5b8f2ea95b1c4c15e928ea90703ec057538ba6c60882250c6730cae11da194d44d0e5e4b5c25087312a1a4bf44ab847308be52bc19484a108be1cc4a8692fd08e654042cf8221271609c4a5694e2a7175404110938b019a544a194d44d0e5e520ca8792fd06520d8c250845f08e65434a5f814512ae530ca8c8036aa3f0b141df551d8ce6546e3848701077152fe239845f06520d541b283632a1a544c1e784a327be530ca5f95198cb2545e15a829ca97f11cca89950d08be00dc8b994df24aa1bf437c94beaa2702bc84a822104720a1aa41c35506ca0d8c250867308e64e3c38386590586520c1f3807905a5520e0a685a1290608848cc82d2aa0302bc9a1904ca95b537c6b4532f81a21892250c72f09414ace2db8ca6a48f1a2c3864f0f84f60882438c42b18d113ee8b48a3e89434704a8792fd265e513492384fb0942032c06794c50dfe48bc438821d08324acc78744a18942491c97e938f289a1cc433987090e024b2c024804f05ae0b4411083cf05724e2a923c4a12a1e0d9497e938f06520d541b2836303fe19cc38487012596006c00c8049009e544c92394850441491e0719247043d12862508731289a19cc38487010cb24b2c0268049009e0b5c168822107ce0b0c13880e106725402250d50f25fa0d949c7836306aa4704997944d0ce61c2438086570cb24b2c1618049009e0b4c1f394ad0dfa08840e5951708fe128430155178db63322a56d4ad07cd54563898696aa2717bc0c583cf0e6e3c84a5390c905fe4202a88cf8b18d1543e39792fd0125536ea0d94daaa1b50440a69136a9b745cca6d8036aa171b2c36982f6aa1303347435507847210629c5d48510e24e2aa82c04f02c5540e1ba8418aa0315e437f54ff806e079ca13541f827a49c21a8c313062a0d4417b4c3f847a4d321d4c3a90e1930f661e85b70b9a30fa8b4d1691cd2507c71c54fd829a4f429e2cbb30d4a2e1a861c4891a9d42fe29e916aa16b1b2c35d507d91264b0a83cc08701120fda83bd0bf278a41da7cbcf9705dd4136a6286fe9e33092c1f944fb89f61114a168f0fa65e180c85a888289f7111427d84fd0aba413277ccef921863c6417f907c9df33be417d83011e1d3be677c82fd20f153ee8a08606a9f3022c8e781e9043921460f4885086530ca417954f786520cbc35d54f586520bbaa2ac0cb28a953ce8408f210602437aa78c241030553be1b5838a8303090408e81809e9f090c20c488991123906a778f5f1c82064c7a754ef8d1239540cc8fa48d1306340c78e728a3b147434454ed86660bda228c45109e94a1e1dd9287076d5206065948083b70c840ed54eb8296074aa74c33b0dc5128629a84a0a9cf078410d823b024d539627993289f0f3e1c73454e3a34e00dc2bc80d92715537e2c581e929be5386a168608a9bf180c30284f703d2469aa6ec1e50c09536ea57814503ce049c10d81b52855212e7ec8ea121be425c425904aa9b3150c28254d78e26530c386541d8886531a64ed41d193953561dd94d382421c32a68d0df21020bec86454cf895a12ec74d54cd8ce61c241c454cb8ce61c2432b8659071e53260a18036a98f0db41b78036a9870dcca6153df80be03649ef522f809a48baa62c0cd019e1b8aa61c375006d4ace30e860903ca189429c852b0dfd3cbe79792b30dfd43f687e8631208553062a1863aa5674acc17b54bf806e5304a5f853aa98300dc071826903c2086aa5fc61d03d21822963c32501e64b1aa5ed3d7071e0db401b54bb82b20e42a5cc1e504d2086aa5bc335296b3cbc17b54b3930e16cc4cf54b183c204f41348218a95f45cc01b81450b4152b6110821f04d21062a55c269049952a6054850ea94f3a840328f20a94b052c1c854a384ea19425fdc5cd17f5528687f90df0846))))) (q (q (q (ReplayFast.packedGroup 6 0x8047724205840a400a3d5c7ab0de955d619d86dea84350840cf81931fb13f36aba819f03263f32abace4d032a3a5aab9c03102b955c619b82d0aadf52640ae556d8dae0ba435d556ba71a0bbaab4c24307da1eb27a9c1931ea5559e36f8692aacb4e348e55563898a4a4a95ec1152579124621f851b0921558606580df0af52bce00e8af2aabf09140fa555d8492061a5e5c08100fe3b8a58ecb1d011e2f2c531816f19b12bce019847886f700d4019837b24252b265798a0504ba2b2282ac10304760a1a829d05320a9556e185829caab34fc411d821aa9e30474a7851bb808e46eaaabc04702c55556081828690c7061c0c280cb003a01e23fcc52f0896129a00ac7f90922003c00a8862959f55546398a4d04aa2b3aaaad55515f2094c548555584ba095c50646338a4a1464319405780aa015c1cd46818d3a1a02aa9d3fd059955462758608aa9f2a6c68b85df1ae950560999414aa9b18143048531088a102ca13554b82a60e421a4c0f1069201a2aa4c3dd2999551e3848672aa6f0f6ca9b55458b6e424aaa1d4c7006e04fc1c555418c1a180aa9dc6a7230154de96b8673071a1124027813f006d50b60ac91f688a71c1c302860908a650b2a9ac1592679285ea9a8a170b92284a5a6cb4d16be172c50c55358bae17445a343c786d20f1aa59c65b0d2509be137939d881e10f29a8c35704c54d162798602a5d745bc16752ad879609cc21e52698bd2528a1e0c3c12589496607c8517240d48962849344a3ff19f433c910a8e730c6439c51e585d60b7404951578472021c0859224a21308e40fa5041842a07da81ec05324b13d8639591569ea3041c02d824b24d13ab6044833101c50a6e17982ef05361ae270dc6b51b153746820903d0b523e7a6d8c6550d751f06230938e8f2b425c1ca90fe87c703c403443cd81ce4baa021c8f7133e0f341f180430f2a36c43e083cf12211f061f183cd133e010c3ca8db10b62270c38e88690fd6017c02e8911113e0f244a391eb07f21f041df4db180860f8c1e6899f0f2a16c4008895f1b62227c0e285e30396261c49989c30e3a217c40f935102722304a0b89b29b63270c38b80db01ae18940c5816f1ba217ca3cac5b113861c7442f881f00221c5c06d80d70c4a36c43ca895f2a6e178c44f816f1ba326cc2c1953a8f2b16c46d880d700be00944888795126536c602f805d00b6251c9db8129120a227c0e6824f2a623e2a31bc65b26010f364cf88f71b6218dc1f1805d079a05bc00889f712be17846e88986879b36c431b8043079a27da4e0c05d1d5a27047b081931ea127060c781991f4d0f3648883cd07a224121e6c3cd138136c631b818b07c6009400c816313ee178480249c180be01741dd87c186e224ca31bc89f13ee0f8c2f6900487c7270c02e805b0c6e0f8c0e987c11382227c2df8e8a9383017402d81d3133a223439689048f83017402d81d30f8222342eb8e8a8f83017402d81d30b7a3a2c44f43e38c6e23dc1f187c110eb0f944fb47c1933e270c2de871d10be207c4d9933d2a810f8e4cf89c301ae032402e805b113e16fc720828707c627dc38e885f103e50144c3933d136518de06d80d70c4a009400c88f7138218dc3e0815d12661e744d947c1933e1f0409483e5276e27da3e0c9c300c201742de85bf13ee227c3e081bd0b4a168c3168fa28c6f27044cf89c300ba016c31b85bd0b7e27dc44f872d029a0a240ea4637933e036c06b862510ea18da4e0c99f0252270c02e805b004a0064a59898702ca058c9a88825103e219c41989c103aa093c43a86349383036c06b862501b224cc38e89f70e5a0f4c4d9841d264a256e0f587238e160fca31bc06100ba3f6c88c85a72211010e4e18703008618dc391895b0686227c2df899e92b7270ca5980428e4726cc02189c30b621c8c99e94b28e474ab41448637008616c402e805b004a00640ae83e503a918de4e180432a6a010c9568703138618dc39189448c6f23cc95689c3008616c4030805d00b62704144899d0b7616fc4ad889d039e04a41c0939d0f9e20e431b85a50b463e8a4e0c0430e061c8e4ce85b1138627042df93091139010e4cf80430e4627da43ac06100ba441c2d48fd88e474ab44a3806100be1c3c4f0801112be1c8c2f683e52236441c33d90968e471c444e1891101ae032402e8287113e09740b78fa10e463e92021d2ad128e26cc4e191ff0086095c46087030c1a4c944994043a3fe23dc95689c30e3a21a43f5842708560c6c11b87030c1a217c3c7887510ce20e4008805b00a218ec28b80f910061d3c70d93b7008601a46d78db123ca36d243ad23b10e94dde1e783b4a3ff23dc38e885f103e00449bb92ad0e06257c8ff95418b22261aa9cc0f9085554c619e82cca3ff017402d85e326120a248ff93b6a1673f6c8598ea2a6ef4ab44e1894726ee227a956c9b3138654c495695358b7a267a956c0db01ae1894a9a88f7138654c438192ad133e550444f917910ce20e49009538aa8340142f1903926794ab6a989093130d21de0a692ac90eb21d49928876aa7f019c4c85535aa6a267aa9ec5d7268154d64999531138616f4008895f1366183447b8703264a23049db8129025a04e444f9535130d54ee2de871d10ce1e0ca9d812d2a7154ee0d082552a7324cc99288c0aa6f270c02e805b0be6261c9a881290272) (ReplayFast.packedGroup 6 0xce48774adf95be342217ec08b0a624dd217dc2fd1e363bec17d8f129b772c3c0968bb699ff04dc69a81370b9633fa198c3b5150a54748f3819d058e36eca8e8a8523ce0674396842101160ed402f95f5087a168411c81031c4207dc20c83b90e66084c9aa87131d161cc419882931d5a1dd43fc9157062a024c27794ff00e21cdc92c4dbb8e660dd41dc87130ff2547454291e7033a00cc00e80310e5a108404583b500be3a2cafc920f03c2079ca57827704260b1c15c915701c614cc18a88932816540c6dd925914263d9483b550383224962a05d2591f8e285c50951e7aa3a2a1439687332a0657e48b4940b2362479c0fb5503aa3a502ca8181e718453dde7eb8f77031e3a7aa8ed51d04222a14afd873315661cb42cf85f2aa3b57ec08b8a850e5a07dc11c843d156616c439883572a3a0f046b68b5b1ade35745d182a12a7557ee1da87332bf2084490755f9876a483cafbc2392b15540e399872d076a017ca818418a8171ccc39683b500be037c11c91e7281607eca81d355052617dc2f984691ca5502e9fa8220a3cf00cc27a85f708c217ca533ca67151e29c42d98a7e9d170914a054e2186e2540a0cece8b1c423d2c0ce8e4e9c43065c0c88e3894cf38848f38a669c43172471055f58e061c2c1dc55f3a9e217dc38883b8a4b33c848899081220e43fc88c911d21be01f41808059064e08dc92c55f184ae37ca765c31f1d9557be08691949567508455955ed86de050c1c755eb86e250da1aec3db06b957a62db8590abcf13442d04baf975e0732a1bd325286e5252af2c7031a6e579438e95e70e0634dcaf2885f103e164468855e78e061c146a98c27264a4e7ca1bcf19286d57962db85c10b8a344465988771521578e1258624abc30b9435f529d88b648e601b866305da41fa862c15b001141fe27586bea0f7056c1c750418e121c041db48038a2e08dc4014ed780b61354a574cb5822e410217ec2fd218a0bfc83f42fd86020bf483d46d9865e1bec1b346998d3232d436c8cca8f4b013472947a184ce1b8429986be855b1394973400986d60e3a003c053100648d481e80090e9e1e94003806b02de0ab23aac5070af50a9e146803d1e8e0a9c3d08754902b0c6428a84ad0cf63b5c40a92330f4a4a723b0c10d2471000e0018760abbf0e5415652478c0a13f2347c3f305ed1a1e343868f0e191a16342924687530dd409083a8a4730cbc91c448f8016123a30ac3950c2a55daaeec6fb0afd576e9c682f68997132c76655d9863a5762249c5a909255766374834aa9a714dc253520f858e10f28d9c7170bed46ae08f94d29f6308a418d88029e8f03cc0344ed781f21bb42aa4ecb810246aa683d1b30561120e2838482801b20b440c4003800600349074b4d813a088258bc5d10bae341a418d0a710621a02102c2051d952ace8258e69032e3e82557c197033a067c7a34a17942e0bfc17d8ed6942f3b4417e8fb09427285c5a64a0f9d7629ca4fdc9fb141e2acc0998aae941f04b40978b1693f7284c4fd8139141d575e11d8182a967013c0b247658d9652ca009c7650016004c247521b87ee090c1f84ebb9d76486c56046238c4652fc07155d5824607d2a89c1072a25574e8b48a5c9d6b04b475a55d1803e00d423d55cf86c60b5aae6c15928214b660eb92d9039d572e15e82d4ab93052ca0855c7857a0b4a4f7c9b70116021c304870713dd57162a3863aab8756d438393f28c8b16dc2c942038c8a080a78ad0771bf20bec17f8f14ab83176c2d054bf81aa52faadfc5ed09f13d9617f82fd1ec956f67488936a7f7022c04493fa8a0b023c28255bba54a1af2954d04303263f4273ec0d301a241e420d4e7b88c61fba712c089010e4aa270fce7b1cfa387c17d8e249cfb0bf417f8e7cab730214044830e8f0f1c143c355b789a621ca4f7c9ef2b6b022c04486bea65f0354997533b8e264b2615e86970e120eda748c089010e4cea73dce231cf60c04748447f88fe4b242874e8f86260c547479220ab6700cc2c4955f8c12557c30155b186160cb41fb824301c556bead682e1287d56b601b81f3284d1eee1728263062603fc056412b82560e02184c3090f7619ba926c33b0d75212692688489757254c5d486a117554f6e146837e8ce314149ed8670ab5707ac87555a98a120404293857a9443174451055a785ca4d52ad2c2a10cd5568e28692eeab43042418a4d099a12175c535559f94560a8454c4adf8b9217445444abf95be04cc55f559d8b921744546535f84e64d7aacdc5d114ed566607f8220877b0c8c1ca83bd0561565e38983bea137426c7ee839522014f361f789032799565604e8314ab2753c41df5591a93200daa6ac3b70776091ca6a81828877182421d8602ab1f0b841fb51818b624602945c01f2515563602580b2ab17040c14055898a8a1bd2ac3c4eb10b1561616782d100ee0f9aac1c5390a624b9a78cc2451e31560623e85db08f155e60299578aaff03c407a80f91ce155e602a80591ca1520e1fb838706f2058a8a3c035005a009c00f943e808b0114a4150b5a28e0fda3acc2e507ea0fc438481230eb21afa777c65b21690816abc82051ddd55f608b811b0c094b161e192c4aaf71b2c9735579840e3bbaabbc3230561400e18c867b0029039e07380689eaf0cd417b4ecd8a521292101cecd1eae080c7af4eef9dde)) (q (ReplayFast.packedGroup 6 0x16a47fe4fe3a2563f8aaeec69b0cd15106385969b245b0bb41fb5165809e51028b1c2e5265a0fd438483710496482c980515f8b0645da1f7c70d07de55aa8a7c05b00ba074a89cc6b90d7e0cd4ab54aff86662bfa6d2c153266936469ad96149a5309647c580f1034d04be0978644968f34a45a885b7168d331e18a82da986f38bc1864bfd986e1aa45fe4ae595ca36446638da49caf021c72b50759e4a081c8275073a0e618c48b14ee78992523477384c90092110c02d9075251a035415b91730d0e45ccad995dd0b413b9e264804908863b9c03c5075a89a11ea773c0cf093d123e8a7915f095a4592009c013001e123a533c07d01063b9a364c07f2459003683a800d0a320c7437586c8826f04dc533512ba25616a42d29128a25744ac2d391389f9f3ea47f384231f9d5a7e386969b8b165a6ab4ec27504355a6e2c48036ad33447437590deacb71c1cb2d5697847a0a12b4ac3d7087941d628c86eb0aa940de83a90610cfa40dab49d391191d5a46af0853326015a3e19e8262ad1b17642e08a7cad1717dc98156898c7e5a1e06780cb0c495a1633182e30d7541c60cb9070abab0b941884a598b6e296241fc089107d08c603f823087d7090c1f595d480030c6407880010691564606580df0afd2f4e33086632b652f3607693148c572f34835862b1b712f3e02d80472b212f363168db8946b2e742db8b94946713c4b3e4a3194622f3451a85b714652f362dc85d117a528c65188bcd0b8a2f3ab41cda31b561a6c6cc5681882e506c9a65501a9865402b3fc0d509e2181c30491a10e0e1b02b3ec6190c0d59ee11d8188acf304342bf4a5b993a32c42df8a5aacef020403e8f08aceb0b946d856738e164c2a652cc9d14fe32942ea8d349fc3168c2d28fe0ace31c14384869282e305c4287566f8d3e19a2b36c2e30cc6545ab35c2e3053959a615a82d2accf0dd493847e38fc6109ab32c5cd0e3d598e2a386f4acc314b42bf565f95f21724570565d8a6613d2719c1951c65529e19d841a941f3aec5078ae1025a2e529c8c6d725cd2e4eafa83370f012c0634c911a957f4e44a534a7196021aa45874a2b94562afc097812d172528ae5388a0b027228aab2dc127085936ee6dd8aa88c2b08cc30a56599ec654a47d4565799c62b5c7308cd295171f3c3c18839034e12ec31d4a07940e31bc57a82531515576e5468a4b04ae282242dcd1710b62c0a57fc7050e16576a568cad115fd595638487050e164e347178f570d25577e09181faabbb178c86591a50e121ae42f191a5093e14d498a8d68ab6705040a88036880708dc20155a38646577a249c521092555b627395b2a57f08fc95f468980621a22a81c10d2bb93bee1e98efaa4c3016ca8146d9821a1b6273ec72d1cf946ee0429260835706ac8dd54df8cbe55b2073c03901cd41560d89054a44b149c9124e1b8a66386a756c05f1d5909be1e5826e804700bc011540b842e502a5e5c07d179507f612081fca8db0404ad14a658a3251b2344c01d29bd06460c886888047006c011479794ca1e5a9c0c37327014a4e8d292930a1d20be35c86bf0a6e20bab29c0fd25dd02de07e80b6aca3013c0ae55138382544ab27c04d088a142c23c47558a4e1d52201c3270805468e2ff91a28f031c0c3c053af846e4ebab26c7010e12367ab25c157028a10b296dd2db0ef1485e34e85b72c8529262219216940f281c12a825d1595281e5038a488de305ec0e646c586821b14378485784ae215aa2ed45d0d36210ab24c12f1ba5591e0498b78ac8b0f94814564390861642b20c5752c7f49e426c563d8b0657aab1dc23f24f558e62c18876a613177c984536ba6d61c6ab1bc2bd207558d60978e429087210c33447ed825e1fb43225633811e372a8edc12f23b558c61ab830cac5f585c8b783f0ac5b11d423d962b809a143a954d2a91d31577629695dcac530f14aa1814f23ed589e0f59094ac4b196c32f82f6ac4713ac21d858b009e057a7e2cd010ba22a02647c6bf0d720cd43704a65991e17045324c8f9f8a17142e88c8e9f8b29442db8a529f5f167c7e24a179f5e285c76a5621879e0f0c0b050fda1fa43fab0fc109050d58760b7839aa6eb05bc9ba561b85da0a72b0cc1eb26d13ee68178fb903263a0ab0bc3370585585602281cc8fc71f8c1cb56138296075a9a7c2a1269d584683f87072aa1583e6678cb30b7a329ab06d1450d7d582e26a8474ac131aa43538cce9c5b064c0ca8e2cac0f0dd41b993d2a3a733dc33291d3003e0572a0ec06128393f160278fb508f53ebe0468a171f5e0c047e25605889e127ab01c01f0062057a8a1c0cd2285580601880351e7a473c23d55ff82aa050c21655fd89d650bc28787092bf7013494f55f987ae0e22a8ec5210b521252a81c10327b953a610e804b0435537606380d10509529693794e907e150f608b81f6a81703f49fac04b01594dd609681a1287a0e026cfc44f09453656567828320953626a63870c8e7b1afc189853327e91a6634c873d1b2a1aac3528d889b2b1cf46cf8d94a4b3186ca6e4d9f8cce1cf46cf42f5806a0bbc17a83350555483e331907ea3cf0f6ca5250ef85ca0c4a83bc5470ddd3d960aa80089e371614a564efb8bda1c443934e8b8d9618da366c6cf0d9933fea63838e99ef00cc010815c826f04dc67f85d10bae33da684c08b00be) (q (ReplayFast.packedGroup 6 0x1b84430805f00ba4dcc44a88991f8619f480048998b4e267a44ac06100be017402d8eb7032e480a430c69b13e121060b2889e8dbb1b744fb47e98dba401423387e9133a26140b2889d000a00942dc884102de243c1e188f32a0a04cc6ed484180c2017c02e8fbf2a663faa3f4d0050fd2016c064806109b2118c06d872b0af91fa680284670dba025439480d702ca032414389c3128e018402f889d130a09742e5889a8edf44fc852867b225d1b7600880670dba1fa44aa46dd80ce1dbc42086a10e3621943a4806100b6136429e88610dba1bbc36193730b8a264236ec0670ede210443086a108ce19d406d80d925fa1b74a06937290c3059444a92fd11311dbe033816510c2217c38e876f2d4a02544e185d7112a119c445476f90c2217c0b280110ede45e44a64861903e019c0b288610ede225404a846713864c5c445486182ca251c06b80c900c2237c04a89c3050e175c12e88611ff1237e39781650022035c064806100be270c49c82870bae226e8198861a0ba19ec837484182ca004444d8959139e119c4c085d12125059600283cf02c91fa697e895682cb059480246f3a2563f921efc06100be1db2144c5bd0b0105963f4800500be017402d802500320a2443086f307b60b4419e8467115a0f7c0b2924521651bce43088df05121fa4002894700ba016c012801907b60f943798981115a25dc4c281650d4e073c75c85e904ae270a379c00507b60f9402e805b0bc6073c09486f311da23cc4e983810f9a210433448ed8e36217c41e87c9070219a447646f38252018402f805b05a2136419e853d13e2018402f892507021f343a486f30d861a544b889d30d4227224b8c6a70d36277a492c8f30d4e23b21efc05d00b6009400c89850bda0f7c0b281ce90c3237c144800501ae032412781cb037a0a144b8933d2892119c38580d7004a07dc00283e51d9226bc4a3805f00b62494168833d08561f9c4308f7b13ba1a9c4e44f7b8d42429c4e74925928e502438d83f910be20f47bd806707e624927bdc66913913b26383870300c2017c34b4971849e237c3f4800513020f6c1f2898512e23ae64c2894700be1c6c43487eb08560cf4ac2491986b63e22144c28912321fa40028eb907be052c1c789850e1621da75cc9190fd2001475c83e513093ae602e805b0bc6053475c81ce92333b243f480db0192018402e805b1ef63ee4472898112321c6c4b8c6a70d4225dca26897a9233251c42f88690f921fac1c0842b0252093c48c941712e13ee62f1814d08c2073c13a952e9d7309d4021487581520c52144c72f05111fa600283db133e21d4021800507ca017402d85e904ea073c094932b0b2e23ca214c7e9085121d643a8ec91f7222bc4a3858f000a42cc81783db1d7223a2817c5b10b1e001402e805b004a0064127902ea167251c002805d00b6009400c8f8b049e095c4e185e9205f51140e74fb9aa8a21d643a80049ef70f6c00248df91be0a264e1800507b60a2246fc5e901290a263148042812b018402d948a800b237c44f8f7b128e42cc14489c31f7225bc04a931910ce20e481788ad04ae0014145502f938625bc98c885f0f92017402d902f039a04a40a5838111c940be12789c312de4c6443487eb00be016ca98842a9f73401406b80c900ba016c2f1914f03aa05341424f7ba55227dc46f889f2726270c144d0050bd2016c02e81d5200a018402d864f09b1001646f894700c2017c02e805b05123e84822902f1cd200147c54f4b86160d9a518c0ef01e23e2a482c641282d237e954894700c2017402d80250032062c5188fb90b1e058c0ce9169120a190446f88f3133a04cc7a58f730b523dea46fc05d00b600640c580250b1e058c0ce85b126224ef402d805d0032062c012858f02c645a4127805f11bd4c4602e805b0032062c012858f02c606742d8871d10be1f24a30894f11d1237e46f88e9076a45e41fc93109f734aa44fb8a31200a017402d89871f722acc9ddc5db00853ee60c5900501b2035c064805f00ba0a1c2ed8fb9072610748f687958f2a3f628f6c5c5133d3ee6488805d200a093c02f83b527be0fe48c284671f721714a9f89969f734c4c4a34a319f7228c44c350e186d64e92518c05d00b628c455990b321c24eea859d2a913ed28c69548a31133a4aa47dc8a31130a42cc094824f128e017c02e946702de243c1da83f923da20949d454678b72093c0d094670efd28c6518839301ae03240c5827f2166084406c841d0efa24ca518c18b216604a41278fb92552251c02f805d14620ed41fc9313281b17442e2896e946324244838a3129d542ce06b80c903160a1c02e805b0c9a06727dcc18b200a035c064805d00b63ee4143827f0bb605640ce4fb9a00a4aa44a380db01ae017402d8ab3277650342ed8159138609747d08fb9133a16a431290b29f7301744e1825d1f42016c55985b1281a017c7dc8395290e1c7443388391212229c2d49200872b0e5498954eb8e3a1d2c3225487a90e0ed2870c5b121c150662f38042a55350644a380d901ae032402f805d00b61074802872b13862444a75889f050e09747dc92a9072a3e82a75d6a701ae032402e805b0bda53ac96d56a981b60364030805f0e1e4b7ab53c72b00854dce030805f26e55a96030805b0b62172426c857113855a8ea178707264d5a8635d8092ac2b) (ReplayFast.packedGroup 6 0x8d48038efd002b044c43680e6800702544a3806100be01740018fbb007209744e180150a4214547e0863d1f79005602f805d00b6000c7248011128e00e412c8095200a09747d6803d00d21d5c40d8027002a13447de85550d423f0a01cc027012a16c44a380150e3a21a43f588670f0621943a4805f00ba016c0018e4900c23eec00381ff02ca004406b80c900a200647ce81a1050e47f4320803b0c523ef47e08f4701e614543a787510eae153c3ad881b09fe15543508e3f01221b147698231016e3e6200ac05f00ba000c8028001012a16c40b280d7019200540978f9d10be0a1c40f85db0b2225ea00ac00100be017402d80031c9201847dd8947004e02542d8801104ba096412889971f5a549c38e4003928e009c8028001012a16c401c8003002a09744e185db132e25ec38e885d10521dcc29085aa802b000c05c80c3002a000401c80270e2e001c04a85b102ca0014008812f10ce1e0c0d0803b00d21d3c3f882b107260f9c494874d06d60fe49d289a6825f009c98680948007005401c802702ca004406b80c900c20174001812f13860a1c7d18739230e493c4a3412f807200540018001128e009c80280950b6200442ed899712f61c7442e88290ee61ce47c54003928e009c04a85b100220964128816b000503063a3871c802b00e40138001012a16c4030805d00b6394406089970e3a21a442e87851052068c2d581290a420052060c027012a16c40d287852765005602e805b00c2394401c80070022251c06c80c9049e096412880151d960c641928e4b1c9a396c37c8f4b044100e6030805d00b600e4728867b1cb100e64a380c104ba094412c81990072018402e8de1091a267a01cc095000a009c2d889470e3a21a43f58717000e07fc0b2801100c2017409780390522077476d867b1dc1077603e81dd207a0c8c212429180c201747d9867b1f6d00e602e803d00723b42097c12f0cf60a4401e805d1f6d0a4604a80270b621c7442e8829002201a43a7882b052240f443d86130b550a4604a80270b62251c0b5c71d10d21fac1918319084904be003801101b20324030805d1e9a08547d98f9b007a01fc81e8319063e0c947e58fc91fe21be47a540c1804e02542d889470e3a21a43f588670f0621943a4800703fe059400880d70192018402e8051003206840d2803b01823e8c14391fd0c8218a47f48fed01e6145c7a3854f0e9e1d443ab84ff0eb6206c2aa86a11c7e02443628edb046202dc7cd40c1800a025433d80c10521009e8028095025e0012003d005012a00140b58007004e22fa003c16502d621fc45780011172001c06b80c904fe0014030805f00ba122c44083df0786503c453448b82d622bc0b2887f22f2217c40f8007275222b21efc16510fe017402d8199031a36b20b5c165004a0064003815f200a02542d883df1386179c0b5889d111a222c38e885f103e19144408009110905ae0039005012a035c064816504fe0f7c4e185e7128e0004030805f00ba094c36e897b130a25bc452894722f2219c3c1800112f621e40b280250032057c06b80c904fe02542d880050022018402f805b02de05ac48383c311ca22041c18d291c6a3d647ae848b25a51b764a38253000e035c064816504fe009400c815f2c910f7e04a8165000a18a402183dd0be5001e06b80c902ca09fc8028001012a16c40028011128e018402f805d00b617842ed93bb13860f0c003890d112e265c4ef816f04ba3e747238fa31f1616043078738800f025480285db138605949dd85e101ae032413f800500c2017c02e83c3000e243c44e899d128a503a003c005012a16c44a390050bb6270c38e88670f0605949dd83c301ae032413f8911000e22bc43f816f04ba068409480091151001e04a85b1128e40142ed89c30e3a219c41c885f0f1e004491d825705164c4c7c5863b07fa0fec07c851700c2017c02e805b1bd237bc6ee80071b5d0006030805f00020f7c7ff870f0d2e196c4ab43df800a000404a812f93ee009e1ee94188003267c008895f012a000401383f92a463b242d889470e3a219c3c1816501b6035c064806100be017444f887d122205bc1fe812f130e176c4e182870c4a09740d28f9d1f463e9c39f8f8a825f05944888933113e05bc38e885d1052217c40f812f0b56230430693251365009e04a85b10e3a21743e9885f103e059444f802723ba2442013c165113e16c400283c3277623dc81589868003017c03086950f0e251c33a80950b620594002801101b6036402d802500320f7c36f86e5004e227c76486dd0786343c9dd88f702c6275c4c391830266496c72280011ed51b7606c80d700ba1074488816f1fcd009e06c80db00be018434a85b107be1b7c002871702ca009c1fc952307ce24cc485891905e10f7e02f80610d2a1b0c3c389470e3a21943a480d901ae0f7c32d9515083a27c497f88db25f624ca04ac0950dba5aa44fb80d900c2017c34a80db22b21b7c4f881650df647b444f46fb8e26059402e889f1222267c0b78ffb0d4e4bf44eb46dd8dba278204ac6dd02ca0044030805b0e52257c4f0889f09b20254a9083df0df6120c06b816501920a1c4e186dd0022251c12e87e90bae16fc4ce47e980c2016c7fc8e7320ba418c81f851b0e711b7600280110dba1fa44af809507ba010a3f4c7e913ae210406c867501b6)))) (q (q (ReplayFast.packedGroup 6 0x94618f824b034a332465583850caa094464d81a51966333464685770a8e0e548aa8e12872b06946598ccd191a326c18f860d0b621fdc99b8832870b0c7c12581a5199232ac5ff847509d60c941f686090c4a53ec38185392bf90c96275907f0d7a196c94d431f834a32cc0d18ccd199232ac5ff8131191a15dc2a38e15063e160c2429315215a07c41f68323260619546d8872d24ba482a191c5e5194e46940c18e0d0b52378a18fcbff1956332409882b1840e11d2148d5e1167d081e97e8cc882634c9cac387070261069639581a38346583c00081a50346333c6668cc91956258c5ff8ca70b8a16dc52e8c9b27a205445e985830282081c22f87332b66506c17686bb253649944c6420799564f440a98b870252333c65e96090f7d06960d1960f0002068c2d88cc91956258c5ff81a5215a326c2c1879d090a4c5499e932703e20fac1f684f12606013c6d887332502499490541a583464acc66741a3999e0fe46668cc917fe068c65981a5170e0a4430682b119360c7c5698323197a39746228435086610bc6f693b7040e11b413193cf1b890c8e667960928610c7e6558cb30c1a0ac464d858319922ffc0f5955119223232158ccab17fe4c84094813915a654b4a0b4291834a2e1c0d18cb3199e33346648cab17fe0a4464d85830f3a4c549938ad3191a15dc9a0854714ba384c70a8ca7234a38342d48de30372380a148c1a5170e068c6678cab17fe4c84094813915a6505c21a873484a350bc0eec5390c4906965ff81a3235210bc39a41a3999e32ac0d18251170e069464d858303ba32ac5ff93b702520966482933c84a332ac0d18ca70c1a33346648bff04a2326c2c190c504b22b4c14882b1197a1954b3a942f167e02cc31f963319190ac65ff8cab218a160c1b58ccf1992258cb04871910ba00248d493d71052054c06b85ab14ba1c340b783a317910a465ff836b0496332494d833b0cb61a1434195151f290966a9a8159120909460008bff1956068c653824b199e33346648963241a063c3da8cbd0e663114323825115a61fb452e82591b62539417682eb2c52107212cc98d078a46a2128cbff06d6332465581eb005208741fb8b3f0463023416c93068347333c6558bff03462e1c0d28c9b0b061e740eecad32682297481c9448834b32ac5ff9321025204e40998ad314ba09d4a0b41a397fe32ac8568ccd1992258c0b28ad3034a068c64d8583090a4c54862932707da13c427980e7191a36c4b429303093e2cfc05985df011e53c46538dcd1b8e16a46de41a397fe258c6558cc902ca333c2c7818f197a19546d8813107da068c30241a580022ffc65590ad1992258c19d81a51936160c2429315218a07c41f684f10d62039c07187a10e664e04a4841a597fe33246678ccd031e4bf465e41a38b12543c004418fac1205b6721816b825200220b2c00103d600249928155288104c6275907f2ad2181a097c43f0922146c26f411385da039e000969b268a00da06dc00108f255440f9923881b31c3406bc001228903267b280608187296c65240b982de379a04ac16f1bc902462bb8e1280d347bc31d40618002214c99282e12d35017ea83822080bb08e4108827e80b7502c10b846102c101460008155299100ee8d58182800300047c484390075010e2e293408077017c02d82d280731f249d840278266165a003c007071500960ac800726150066003838e802b20ec3c840118b721642003c70b0b4100167338f9f032e40fa001ce1f1df2065c50b400182ca227c0039005012a001406c80d7002a176c000824f0006262c00883c300320dac20e93a48033000c48e401182ca009400c8163282e2472001c095200a00542ed8987004e02542d8871d10be207c0018001031a4ea2000c005012a16c40139005002a1c74433878310be1f242ed8003007205bc0218907078623940008131034e00f41c240018002251c00280950b62009c80280150e3a21a43f585db0086000c01c816f120e0f0c472842710be1f249ed95a30fe21d3c215801107c600ea021c0030072009c04a85b1002a1c7442f881f2752063c01dc06100b636bc6d986410b5236da01cc0950b62009c80280150e3a217c3e485db12de00eca3088e8802b01444a389c304ba035c0b280c9050e000c0138717000e401404a80db0be6010c00a95e7007601742c1803880a3251c4e1825d01ae059406482870006009c38b8007012a16c4021801500764c64433883900ba16a4028863880bb018402d94331cd9014601389c3128e09740b28043012a001c38b801500764c6443487eb000605b406b80c9050e0004008805b0a2a10acabf90032a523d8a01dc0010006009c04a85b1000a251c1e18395121100e630f85a91381000600180270e2e001c04a8165128e035c064805f00b600044e1828704ba398c0c78f59002b17cc0ac80428003025400190050bb6009c00085b100c2017c02d8015031a064c74280390b521cbc4cb896f1332250c2ca403980b6017c00180150326025431f8e8c802b025400180070022017c01c803b00a2063c00a863f206900560ff805f0c823da4108821720123bfc116801480a3017c02d8e630c823a3201dc095000640142ed80270b6216a44b7871d10be207c2ca8129026623a4004891c807307fc030805f00b63a14818818f0c823d9c8558211042e) (q (ReplayFast.packedGroup 6 0x24a62378036924b0d341ac80e2923b03348c94919819e037c13f47718ee20a121a7c1e3069d244699e85a10b0e017a487c0d70d81017e02f821e920b4cf42d085870b0a11e4482804d00bd2436981939e92130dec23c49079f9a40fa482d16508f123de221878691e74c0c98a48ed83ae074c134818891d30b4c1678049020a01e2472d4f12ab1237e0c0955891b71c1c78d48c1848650a245fd603071d20ee1b0883a917303fc05840018002510241fc001107d22be0008e56915b0004b4f48a980025a6a453c0012cb522960008bd2913f0004ad9489d800259fa44dc0012a0122660009680905f000441748978002592a44ac00122492236000960c91170004b034885800233fa17ec00105f922060009600885b0004216487f800257fa43ec0011b111b3600086cc90f7000491347a580021e923b0c0010ec121e600095b090db0004ad748618002535a42ac0012b592106000931a8c470004311483b8002499a415c001287d0d3e000834e8feb0004a7c47f1800255323f4c00122ad1ed600095368f0b0004aa14773800221523adc00129fd1d660008f488ea30004a65474d8002536a3a3c0011ca5102e000840a8e7f0004a5747398002531a37dc00128f91b7600094bc8d8b0004a6146b180022aea2b4c0010ad118f6000941a8c730004a1346138002473a2ffc0012091179e0009088886f000421b45ab80024f4a2cac00127b9157e00092208aab00049b3454f80024db228dc0011345137e00087f489b70004979449180024c3a246c0012341122e000926a81c7000407144398002157a01bc001006d10be000917287df2c547328b3887bf53c41dc438587b60e22103c5b7193d00561038cc91956258c5ff83850b060054106c45b022711bc06d4015822632ac1c28cc9197a005498185b107be3bbc66190d304190f7e00083851956005498185b1199213cc5ff83df03e6044c65e896305da0b9401b8b3f0e5243146679127170d00565ff8cab07be07ac66483ef070a4c543ac8b3f022655ec6618ad303b232343988c45197a1cbc3948cb3199e4b9434e801487df2ffc65581eb15a6044c6648731188a32f41fc83ed0e5e1ca47778cb3199e330c12b869d2c1e2b621efcbff19560e142c18609260616c41ef877d170e0fd45ff8113199232f41728b3f224e08321efccab19920e141ef811287c71c241b8898d0d750f7e24285830c1213c41e2c72f2bc50e166648113195611d4275957b198632f41c28729199e1cdc869438599563324089847509d655ec6618c9b197a329c90b83c486470004aa881f3264e13ac1f6960d0d7a46842b7831f8136143a106c729199d068e17293572bc1063e35b83f6822700045ff8cab1992068c0c7811308e6258c106831f09e617fca13431f8002160c23992970c120bb40f9845f006d0ac600081eb273e13cca13420d831e32ac0898cc908e6068c4b18bff215a039c1bb82ed07e1044e655818f0b0633244b18bff022655440f981a5800211bc94e4113800232ac0c781a3199a33244b18bff191a044c65985770a8e08340d281eb273e4e9427884f32606506c93f94e8834b32340d18cc9034a2ffa106c1a3022615dc6468ccd1966151c7048cbd1956063c2c1895d17fe42b4301879d090a385426d930315a607c411b85b10646333cb04953b0e32217c4328867101a1d2441c850120ee1bd4ae28525064e095c3b341138e5632345ff8cab1992068c0c7811305622b4c3ac8b3f011e32f42c18ccd199e582410681d90efa18245c3930305424602106cccd2c1232ac0c7831f0b624cf4094820d002b0054334431fac12333c5ff953b0e320a8442f8b870f1e4c8c00442b18b060e12089ccab031e160c0d18cc912c62ffc85686030f3a4c0c56985b10bbe177452e8ccf26822e1c48590c50225063e0008cc91956258c5ff818f0caa0ac427586bf05da11c422e969b006e07ccaa841a58eb22b4c59f808f279e37220c7c1a51966326c0d18ccd19562ffc65e8475063e063c38585fd07e5063e6668c9b034a32cc65e8475063e2ffc66481a3195613ac1ef8759167e2b4c306818f07c6196c661869b07de2e1c09c8c9887df2ffc6558cc9034a11d46668c9b196632f418f860d031e068c27583df0eb20f8c3809551167e2b4c485872d279a3114afe8257068a465caf78dea87c7554427586bf285e0bac1f785390e1e1b821efc95b2929063e6598c9b19562ffc66787372c12063c85b8e43170e093c0948139282e2b4a18fccc9195613ac4b18bff215a4c9cac386070e0e2b4c0f886bf285e578465382ed05d62cfc18f80e70e5a311412b83452c560004a7c86d91bd50f163958cce872b04e47214385800207aca4a84f30c8e53a4a13431f99562ffc66796090b6e063ca9d8e43170e04a409c82a115a64ccc59f41a5999a081c0d24309a9ee03fc1b3429187b646a20d2ccbd0e560692128c345011e0a8418441a5999e582400b41a3800233346648cab12c62ffc0d181a519660c7c12582510b060c9464685770522151c32a8385267a013c22f941b0e1a1c3c312929b09e24ca2192c32507da5542148ccab04a2160c18f824b034a32cc0d18ccd1992258c5ff8c8d0aee151c1c29303267a4e7c3048129009e2b4c0ec81f301ae1e4c1484385996633246558bff0bca189452e84f1273e2b4c93d82551be1) (ReplayFast.packedGroup 6 0x28c246dc8db0b42116c44f48db88de10ba2d6c65f0b591e8e31282450c111b4e38388970b4116b6383865d113e168204dc50f0c06026c45443df86e20f7c1f94581abf6143a24ec04f0b410efe37f918b05a10d261a48a1f0b8a2e2a1a4c5b714410a8e7e285b70b8a29ca060c1510e621cbc15180c106920ede1db8d370bae2a021dbc5bd173d0d26060834907f2054438982bd0eca35fc38982bd0eca1c7443487eb23d62a9a1c1c9cf1ae90d2606081510e260af43b289f71869030606082a382a21c4c15e876518f903060a8871713860304b0785d30d564ce2060c9c306920fe41e78713057a27bc15180c1036e01bc1dd878708861b121a4c3cf057a1c4c4f7926325920ed4b38853702fa1b4c071889500e6572a151c3cf057a425c38989e103161d941c989ef07f20304039806f085a52b4a8a8693093a113c36992c106e22bfc7f78fd92192482480b40c18182572a0d3c457006d05464e983bf0d4e05440d38b9b078646a460b41a7877e1aac00a81a7152605442d681ff057a1c4c1df86a70b020a8c1a48a2517410d261b483c3076e0eec1238183022a0484ae042a3952605442d683bf0d4e2cfc1e191a90fda303a0d3ca9302a20efc3538a29078646a451e4151877e1a9c0a889c9182e16b402181a683f7045c0fd41a7834e05444e483bf0d4e28f20d3c151077e1aac4d1801482a316b41be81ff0e2616041df86a70d56054465189c314fa069c2e88cfd144a34aa0d3c6a7268229f20a8c3bf0d5600541df86a70d5616042d6815106fa07fc38981a714b217145128a82834f0efc35386ab0b0216b40a8837d03fe1c4c1518a250f4616b41df86a70d561c7443388690f061fac541812d04a6069a151c6ab0d4e05445258e650e3a29bc4338869025a094c3c187eb034f0e0c7c58427034e0a8c150831b0691054615e871313de0f3c4f089c31cca325c46d944902a210b4a5684432a2916b62d687330b0116b61df85ad13bb1a9c6a645ad8b020efc3538a930b5a2b444ee89f1157927763538a090b8a1c4c1be93bd15ba289457645ad8b020efc35580150d4e27bc2d68a590b8a277454145ada8ee0af435389ef1752277458a8b3918ce176c4f789dd0e261a9c38e885d10d220a43f585ad1792307a2d6c24f084e0fe42d69597035216825e4c9f70822104c21c865129021232525ca4b277a314a5d4c6a72126348a5d2d1d5282d2a4e4e183bf15171aac00a49d3877e1a9c4d7c69d1b4116061df869d0d4e36841df86ab002a0efc35389c315b22a2c2c08d33135e272461249af8d4e2a343558c7122f2094c43388691f161e0c3f5842707f20c6c4e983c3174a04b41c181a705460a841a44581877e1a9c4e18a8b0b022ea43538a7d04aa2b640ff828326822e6c1e18dec8b030efc3538a9315160af41df86a713862b640ff8393050616044d78bb88b031a9c34e85810f474d04525458184ae1c747c5858110be219c43486110c1e1e3c41c87eb247618ec8f180f906361e8c6f44ba99392305a4d7c3c3235226ba59fcb910fda28a259cc4690d892c5615e871313de3d0c3498707112e131c2d04a8b93860efc3538a8b16212a4e4e48c3895172a2c1df86a715252b6656c8d330b8a2a3256cc5d70b7a29f255dc31b24092a4e4f789dd1ad92a2e1df86a7258a348c5dc93bf1555296e33086b89463051c01b43bf9b2e1a846c683bf139230ba50bc5c50b6e29a24d1c2bd079227021dfcd410d5a0efc00a480388ae227a1dfc9a3138627c41df8ac716fe010c52243bf9346270c4f88a171a2e0efc2e28a9a877f200c2ed9477057a1c4c4f7871d10ba21a441487eb14620fe44e985ad0b4211a436292bd077d16b638987070e1654541df848102d216b2518c4271606094c54d49f1857a1c4c1b483c3076e27c41dd4a258bb6118499e9651022e526432d8452942f163c2db8a2529d527c61238183022a47da4f0c37529c5268e4f089a31b2d27866cb86ad002a27844f78d1713ba35724f0c9e1258a27c24fbc3712b260fca4f8d3bf1759278654d86ad002a270e1e789c293bf0afca8a49dd8b064e04234846108ae00dc430865b0d11200e4018d9693af01dc0a685e326bd030619e80c093a70af438983b713de51dc362807105a5200e617880313d6101c35089c91fea35524e7cf85153609749894803900635d24e4c4070792439a4cfc2831bd9200e4cf8d968e9f095c7c5871d1d42219c4348a3100d620e43f5874f0c760a2c8f1831b1005267e5818c2f28e21a8438b89c90d322ea44cf89cf079e274a4e7c9cf13a754f454949cf8bc634e42de8e04939327241e78bad2a7a2a6a4e4cc2f21ce104c3898371057a0eec35680151386364c32d803a93870af44e0c07705a526ce0968a8b070126be15e871306d20edc1dd824724920b3a4d3c1150405268e3508d8c933f344c5d48e6115f5267608b815e93335a64889499789e657824c8c36b2379262e2e89634930f0e045da425984b21e724c2c1eb06d64384064824b26992606aae8fd8840f081c649497b89e61ae24bbc0a9043925c630681d90909054e0a993d092df0d5caa98e7e92c704e43df495fa566326a4adc6d50dae038a4acc47508f611142874957807a38ea4aac6d527ee14bc973494da9e21df24a3c08f1b7d251612a85bf26e9250e0b78fdc927310bc2d04933824e))) (q (ReplayFast.packedGroup 6 0x79c3ad821f07ee086c093809d0c9a10d49fc85948e9f00545da86a50d5a2c546cd8c9b0e9d195e1ad86568e9f326458a8c93193e1d3c239845f0d4a27bc2ec92d7085e05a454e474f962a32646498c9f08e6117c35289ef25ae10bc0b4874f1609327e3528b15193e174c6bb4c9f9932324c58a86a5193e33a46bb8543238a30c43068bcd1abd327e2368c9899371c5c0bc8c9299330054648cb150d4a32442e68d1899271a943558b151b0d3246352871d10be207c2c88b151a31285e68d8a171af130961f08c2498cf10ec99e4c5393de24f48de8c4588be0db44d14c25829a09cc1108d91043515362e9871d10d21fac433883923c6095c1fd83fd1f16150631d854d0a824812080c1010621307e3068bcc982f533c74f84b522092f4e9e88d569793222420f4ba9976a4edc09c8b0a962b513458a4ba58b9a00520f7c8a903de18225cfc5c10b9a33e258aca8b1b252c1e35586ad1b2d2b8614883db218259541c44ad3819e0d9a558c13716292a4e85782d094f315dc537c6db002929ae19782ce94a70d6403982d694a352640af4a4b8142143a513c75904412876329940708864a3a459cadf0d4228720a8c45f116503061a28dfe8077030497e8a270d4236743568151018233249708713057a501c29b957513de46bc931803a944f030497e81511b4d28864548602943b567468685d714dd285e7308b06940b10bc0b4403b8ca61c4ca038693093600ea4fbc40d0769270e08d9504934f0334070857c80771c4c44495750076565a459c65308e627da445c94b2cc10546397815082d3227ca244151818205442338151018227bc3b98033003a4b5c445873102d222cc1ad92fd061a25744d384d30dfe3d5c3ad81e728560fe4094835b12ba1c5c09b871d10be21a440f87eb0b3229cc62a91eb1a21269e4f782d105ae0e7c3ad8e2e92bb01dc1e782d69167030497e8169115b024c61a4169915a03040a8846302d20d6c97e8657862a51b44ae41698cae1c5c09b92c50cae054406089ef0ee6118c39887170be600740598283116605a44d3871d10ce1e0c4e18acf15c23aec0d048b382c21c5c2f982831b2a270c5678e411ebe134c43982cb13f619cc4598ef893670da4868932b1a6d195e06081510e620f3c03b89ef0ee605ec339951b149616c432b48ad82a203044f78773003a4b5c44587130ca60af445687651ad1269ea7889a692bb4bbc07f904c8caf1c7442f881f01824bf41c6c5911a410da6a3c8d1082ff55145ce415181821b9438b8179142e05fc0a8873106d232745678a21278a0e3452e895d15a632cc4b08110871b1a945508b09136635ea1b4d2d713de0f0c1b48673071a195c4d1950e874b2b2412982571511054606092d702fe285c38b817913de0f3c398815108be11cc217889f0d8a00dc0bd8127074a16c4510871d10ce20e400a86a5161235ec67583ef84ae53021d2c1d103a601cc70e415181820e9438b83cf02a21cdc70243a593de0da43da41518b621c5c0608a1702f24f141d286a502a10e9668e93b916110d9612194a686ab51548fc4203a8da1bfa0bfca170e2e03040bc83ef1526327423692d708e21cc41418ab10066128c50e83c32c4228145138e4129e205fc1d282d113de0d941aa835b015615bc10186db15a5289e03c82c905964bf4a6283be943b030438b817907de2a4c3988c9d1b29281650e86a5140a29ac5138e6514f128764fe8a1d14a639945284ab193de2ac259bcea11ef206648254ab188ba00da309c45d0c252a4e8d983ef818211c422e89ef25ae00dc0bd83cf0d8a1ed438b846d0bde285c0bc86730e621c04a8d89e1149601cc16383ef2d2e07421f7c71725fa11b40bc89ef02520fbc37f848d2afa2a4c653932b19352a4e3528d6287df1c5c39b85ef0a1a331c1878ef916d61a9455883ef166d292e16b81d506ca5a5a2b7c56f0aba038a510cc7b0d4a311250bd44d0181267e510928e9027033c06f828482a32b4c9dc8c9a8183054439780c08f13285cacd8cf88e9f4d0454e40c1933e03046ba4383912a0b42107c5e310064cf2060c0c10d4a267c52581510dca31dc4ec89d50e9e2a6c0888b0307060fe46ae8ff5185d04462eb871d10d21fac433883910be1e3c12e92010c763e2c213851701f208dc18d920510261d8c04792e50f12083c08881de8e9f267c4ea89d9149631dc06086a5197a2a4c0c583cf0bc601dc6a085bd0e9e2c0cb1c8d5c967f0d6c1314a93933e35d44cf8ddf14962a4c63b8d17167e1c74990886902521fac55e8d5c967f267c6a08b031cca4b145d64abd974a3fd2549c99f185d2a1eb43817094d32a1c2e48a688183267c0608d8c933f292c060869d15262a846bd8c7b04ba2cfc55e8bb3078650b44cf4abd81821a745498abd167e35ec55085d726822c24b1e8d62967f35ec55085d70e2e34749de8bb307862c562f98e0495db115c39f4a9395261a7406083cf1a8a35ec2de8aed1a3a178c7024aed8b7a424a568c8a90c152af634e80c118652a4e0608a3095074fd418a4a4b8e62054251ec5e323c128c634e86ab198528a613581e529d251ca14dc29b0d7910ee2c1843a944b2c0c5b2808f19cd288615f89f694131c1c44b95e693ef10bc43049f18ac215d407149d385c20c324e7c4110826038a4e1ca8114e628b47328a0c8bff12742ff49a382b6) (q (ReplayFast.packedGroup 6 0xe363a7846705461d3c233838c80231d3c23389ef070a352469082a3154e1c743a5801088a707ac339846308a506b603b82750bd238c40eb935b03590e166538384935f26bc6cb4cb583d64d325d4c5db00492c2e1ea8e04960b045c0b14aa3830a4a142c385a09527053c99a4a7d87b60d5c9e44a59815a369a504c2e105390f3609c8d2082d7296467e85d114f903260b5874f08ce03220b5c16b079903265da83cd0d42032468c8b051cc235da064d44d079a1a9c05680c917510f36504874f08ce0f3251ec55326dd28265da80ad14121d3c54993b72766359409487d116164cf49d88aa2942f28f450b8b8c947b17248db43cd815a28f41e64c938e9e1a342338c37976a2c346908e651a91285e2e4911492a7285c4a94ba9a76e3acc68a4a09815a03245044a939afa16f46a34a3d9a3e17246be4a09815a0f365d48d1e807b44a4755913d210a3c9c898803d0cee0f32401c1d7022a07523a8c7030e0e50d236ec9ef0e064e6c21746d18a5a1b7a346c0ad1b4e05ae3538d92819345d43538cc8815b1d3c4f780c90d1a02b40ac846908ae1b72056c03b0e9e05ac06480ad08c21472346c73102d61d3c0568a928caf1c54a4c43978486482a08dc41705060932056c0c90e9e11840b5835b019202b47c1811b2182343cb2a930b0aa5046e0b5874f06b602b4398803b0e2e30da056c74f019205ac39880ad06be0d6c39789ef061a0b8408d40ad8e9e05ac06489ef015a43041b5907b27ae0b840d340ad82d60d6c05686ff0e9e1cc4064803b0e2e0e5a266c5e3100616821cbd58521621a3451e83e6815b05ac3a784cd0e6205ac3a7872f019227bc056835f14120e5c2bac2e1056e0ddc14e439793de046e22b874c815b1d3c064816b0aea0d6c18a846901590326064811b065205aa064c16b01921cc432b8397023600ec4f7835b06be430437f83150ea249bc06f920b199a1b443be8cb5001103263a785610aea15c432b839702d6046c01d835b23ce0d7c860875122de0b440648c2f12171a7461940c994d227bc485800923ca3d4409480c90e3a217c40f8ae11a2e1a7468e4ae18c8a34b232bc16b0cae2b84a26811b06be4304a5b82f7006a11f2570c16b02360e5c397874f06b6002418a81292816324c38e89b390be207c2cc8d2092171df448581e323ca038a32bc39702d61d3c26689910cad13361ad90c11a1e38bc266887f8dee1a5232bc74f0ae205ac1ad811b072e0c5486091e70a7a00ec4f7898500120b84094887f2816014464984990e3a1bdc348885f10ce579440f88390c762a142cc825d18a90e5e0b5811b06b656540b5874f06b600ec38b8731072e195a368c06103d614e44c6926f07e90e5e0b5835b0e621d3c01d8717186e0e5c6b4816b06b61bfc36887310e9e220c4d943978e621d3c0b5839715271c5c01d835b0cad26ce68989b2872f0e5c397836986d217249114397986a1d3c2b0816b072e26ce1ad803b0e2e27bc07182bb2b090e5e4d983f902d60d6c38b874f00765614154871d10be217440f87d3072e2f44af48bd49367046c0f1874f02d60d7c1f986390e0a1c2424c86f70d210d7e0518f82823705ac08d835f1366028418a49b38236033c066816b0e9e15d41af86ff0dc61cbc38b849300ea0d7454185b113662b842f94a8389b2126423e49b3986a046c06780cb0e5e1894076811b019e05ac3a780cb0e5e124c312835d08fa111c3018cc286bb02647c1411b86ba00ec08d80df01c205ac3a785610e6210741ad86ff0da2115423289b306b627bc86088850e7245bc16783db2c06057c08b868e93671d3c2b0816b06b61bfc368803b0e621c5c32bc30d22de56121aec16b0e9e046c2b0873101c200ec38b835b15061bfc68680770da20b0c1ae95848a3b0d6c54990c089275134231865682371cbc38b89b3026e05ac1ad874f0e6226cc54185670dfe1cbc14184a913de346c860926f066a22fc18a867501c63d5c053822306d600240af8f19022e00cc08a811b248e1a0c34282d109aa2b3c8368fa5207e419c819905d0a3a124c07c9400986f30dcac24d1b936600ec3a7816b0e621c5c1f3835b0e5e0b5c26a8d94952745bc5494a83986a05ac1ad8d1b06d62a0c1c74d1b82d61c5c1ad803b07ce42c24d9c16b0e9e1cbc03b835d1366346a568c1f115a1346e38e885f0f9228d66908bb51d9e2c324d9d65f06d228d409c89b29a2707c468986070e163c62689c1f10c11343e61b82d09a1b007ca924cff9e324d32666d23d186133267c891c2998f34546b88e6115f9330e38e885f103e1644681475193de1d42653c36d06de16aa56fc3d5194529a656f869d14d105ae397874f1986119c0b58ca699870e3465ecf171a410e3638e885f103e0e32653cd9d0d3a364a58bc1f328bd29a658b8a68994b059c1c54ca382b20e2c64fc46908ae1ce2476c14d0bc621dc2c388ec82d71cbc0b54c9b853e364a649c5b10e2e04dc03b83db2c2508261c4839102aa1ce20b5c8ad161a1cbc0b5400d81f200320b5c731192630d48d483db19360edc1ed836b25ee4ecc56787eb084e0fe41f981d902d6082264dc73118f9326629293ae917f0db445f4c93a89a2ed46c990f516d932461f093c88e9f1d3c00a4b15a1820d6c8b7831505a20b3c1ed93fc8e9f3244352874f162a27bc649845f25ae268c0048c30886b) (ReplayFast.packedGroup 6 0x54e5998c6f15963984628846d188e023c23394d9188504d605c8c9300221c6c42f87c9070a02e45da87bf025204d40a9816d15fa3b3c5e98d1482db00443df81290e36217c3e49183156a3b3c5a493d116b1054e0b680110f7e04a413a94171aae00449154135870a054c5da816d00221c6c43487eb10be1f241e68093026a2bf45b18d7104ae3b3c71f8d151b1e34ec6ab8c1f051104d6008871b10ba1f4c02b88671072460c46b8b5d156a398412b8b4908c22cf409a901d0a990f361c28bb502a602e40b680930c6505b6008871b10be1f246bc8b2282a731d42e480b9079a2fd40a98c510022316c2db816c879b31d42e4801118de26ac62883cd17e926ae63a85c9135602e20a9c15318c926ae8ef8bf48b930e14599801123062ed21c2c0b919260e121e6c5c902d90e164d5838500222ed44bf846d0f7e0f34586497f80221c6c42f883d12fd26ae05c8a29070a30dc60280110e36217c3e48bb5070204a442e87d301724f44a248c0d08e630d44d58af6980b0e146028c3695ab2b547678cd0980b31f4008871b1896119c4338839070a339456a8cdf1912321412b828b0c7618346028cdb0a962f346764ce598fa004438d8c4b08ce0e144338839161a35fc653c257026a530400a4c4b870a31f405c863380221c6c42f87c9176a20f43198c4b1d9e19a468a4c4bacbe329a319c0110e36217c41e86330cd23392319c0110e36217c3e48bb5070204a44338839107a18cc606933d0b62178c334801507de35c2606c0110e36217c41e86691aad25fe00886691b2518ce3348afc870b0e1431980b900221c6c42f87c912fe06b6b4e8d89035918ce008871b10be02e41c287c912fe5a746d881ad80221c6c42f80b90f9225fc40f81ad18961644a358c0c870b0e14008871b10be207c31985c90022261e8e3871a92ff04a40a589868c6757a4698438580221c6c4338839017218cc4bf8d0b19f616f467e8bb502960e1267ec5bd12fe004438d88671072217c3e4838102520e166818385181918cea8680b9029a18cc2d8933d1ad118ce008871b10ce20e461a8d69070a35fa130c54720ee57143fb86f50c660c74115826099ab11749e584711109329696e8ca4990f4f2c26f959501c5302e68b85b71a812fe65fc85c11815321664285d30b823352642cc850b7a321a64bccfd0b82325a6d9c8410ce5081e5cf82069b6305340d68d909b5f031c06983668f6b551c3da4dad819e59026cdc3f7243650f24e9c35b13a5365622e87389b2309d411080a326a64f949844d89a7324c2423992d7085d297e5d4838a949f160ca708484944704a43df4a0194be170452749fd940217044fe4a1f943e17245114af7885e1c2c57b82e105523e341f84b05960a08726c3c253141135f63a394a8947728eca308c0c9af33a24614449389262c5205ccd49017255146904ca7994e2bf226dd14309b535de19582c290c73fec0c3928910c608ec6b2cf931d8a0664837449389264f2caf687729abf115c4d14af7885e0b849ff4acd830a061c08f94e694132b3412e8af681731c5c05c8a08995b122488540b981722f9a501ca03211632b463540b9a7ae06145538d49002202e256fd5cd15bd01869e0806082cb4f040b24881805a2202651d5cd1945270e2ce89c2841f4eac1074d4782164afa344c0330d11299e03f8a6695ff0fa457f473d8e7a1aea3f8d3f30fe134e60248ed690f3021443c4881803e2202699c0f51f6106969d581a490ab508c42a43bd84660ef2436d42310d920aea11882a91bf4a1446f4af1aac2061a501cac7140609745784d2b9c7e2c62504c3e7141134a61ea893d1a3f013c9534ca7802250c2229ca2908a51fb60508e188e9f116c4d144538e9e30d4748845313224b144c28d6888a71fb43a78c351d22114c6534d1ba436490a653d44d194d346618a8313069a0bda686c2bb069a0b3a674cf570d293336027847c99930b141864cc38922086a459d3fd06291d3ea268a2911661cc4459872f0e9d329e63c801500221c646c993e110bd31e663c80148e9f004461a80930e9d326e03b80c8986311842fb48b39166369a4afcc3112bd22ce4598c93852230d2618c5c10b9a3402459c8b3186230d400a8c790e66004438c88690fd62db46c98aa718fa38fc14f8253161931e62e085d9150130c64598717193a17dc61a809306d646f456782831be52ebe0278390975311bc39c498b826e2a72459c98b23ce262c4598c3514da326a561cd210b6e352254ec5f32235262e459898b05221fb66908aa7161a1fb46a4498b916628a44c54a5987b61ce41c4498b80222b0c606898b147528a61ed8a08916722cc0ac96731752168404985b10e9513862709434916722cc1ea8a098022381a503c3d50e160e22459cc3511664b148ef85db154611849e780111b9e379c58e8b0c916730d48ef80110e9f0a0c5038df48e97004438f885f107a19a4614468d86ae0b5a229c00906d641ec9eb842d08ae268c1c6c2b714110e16a0b9331049e028c31a860d00c10a6623481a684e73e1414c401180221a32064c3e104e62eba008d44d002102b60658a2880231d3c52c86a1002202b40648c3108a6357a056c74f015a2964350801113de0e14653846708c646f4459871d10ce35dc54e8ce918f220e4a2b40118022324c3a7803b13de0e340d6813d0ee5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29f653e8391254e011c05691a905064a142f88c05956628fa53ec38907220db48d489a314fa308a5b4c69b16d129f6279843a93231c245d48738815b264405649afaada52fc01b40ad986a02b41488a7c86770cec4d74b4b92b61a52549c591169529f605c80ad14fa56f48de87050e1602b45498a590cc2111489c40ad8e6602b25f3ccf51a4a476c5894bcf8cc22cf48d386e0975313a435f4ae188a6308a56fc485184526ae29886bc8d431c549094453a8b218121ffcb73162626ac4a38cf487ab1a9c3508d54879b35b46b1869b1ab90cee35086a71b1902b639883cd07aa0e441c487050e120db41e095bd15c22f3c05c807100ea1cb41b791a9015a0b3c6028adf10ea39fc18682171c5e45bc21e8b5d12aa092c2be80e70be604dc88d911321be1bb46b640ad879a0f541c883890e0a1c241b683c12b7a2b845e780b900ea1c2c8d48c05059e0cec05682c32c2e0374070843d0c4a4b5430240ad8e160aec24c921108aa02b40718d090a72180a19dc3d523520f3416788930172301456f83890e5a04dc2f983c115c201c41b6836f06760b0c5d48c3486770f548d482cf11260e441c487050e120db41e095bd179e02e403a872d06de12649088be711120cec229843d07fe3be45b94be796ba4fdc135843d1e9e2f9c10e84e900890f3605c8c0515be0f5439683cd0be604dc88d80111b510f3605c83d507122b841c887050e120db4ade8bcf079a46a41a98357181b0bbc3d04c0587aa56f405c8ae100e20e241c88c9f254d2fd62798c22879b12641e64ae187aa573c1ea82d701720f541c483c12b7a0d4c5fa8adf04122b843968499242217cc26c84550a5a4e1a5fac3d517ea0e125fec6bb18692fd61ea83892b7a327c05c4bd380f2011c1c84b3397fa30b2585c7ef01ad24f649e86da95c30e24169836d05852a3e599847a927b167c8e0441facb206647a9414b806611ea05cc93d07aa2a3c05c814b02aa46b403c80cd01960d8421e83c12352107a547c72d151e1ccc2f78da50bed2a3e3968a8e94bf57340ac8a5e951f02e40128a8e95ab009423a4aa99d2e43cc25790ec95333b7c7168ef2951f2a3c3cb8b0a85e70384179829c951f052c9af4a079996322c2a38cb081730f5405c478baa523962247c65f0d2a0a7419a86d087171c2c2c289a3071d02e605c836d071102e605c8da50f162a3c06583610206031c50387330e5a17dc2d0814703062ad4067843d2bc6030c398806d020e0e2c9f5844308be4c5400a848f1ada30142a2854b19c529fea7883b494f3030c88d478b8e661e2a49bcaa90d522a623c5c73101720e241b6839102b646a449b838b0b3e110c22d8a788a3f2c04061c51f01850e2e39c838a8a3f327453f40b997a60f541c883890e121c14ade836d179e111405c43cd858e1e1a05cc0b907aa0e2438483cd0e0a46a4385913881730f541c88bd307121c2402383cd0e0a29440e1872d078246a48d68ad50e6256f41b68bcf0a3e04a41b7870b06ae1ccc1868e7f087a1cdc9bc85532aa202e45fa878b002a110c2478d6d180a2b842a586ad1b0930168b08ff322921aa435685a91a7d2b866b6854b1b0a1c6442f8d11103e2b825fac57f01aa14b41558a5897cf102c8e586be97a70f545e9838497b7469486586c097a70f5416b8a932bf20db41b7870907aa46a41e6835729ea2f263a386be97530ce459e4b5d92b60aec97384ef01c5243e2bd852d10f60354487484f8af65584427852d0d292d66a468a288f431e8435d494da46225325a4c33505dd2d0659e918f0f4219848d34b3d8d761af404580d695cb46b41c848c9a0de3b140c98ffa8b93013c52843d7809e11ea1e6c73107ae232439685f5079a2cf21ebc73307ae53341eb85c90e5a17bc572911a967b0f5488d4b3388861b6a591c0330042057a57bd2a707212bd61b5800926d22bae027899c95b7033406e828095ab03340658105083e5a5219dc33b17912b2e6b586a91ab52a3e03c815b072128a660b8a2894bf116c52f4a7f951e17542dd8a7e951f2a3c2e18d34956b116c5d48388949f11b42bb4a358b524432514cea5222e12bc885438b93460e2a4d5caad1b0a0954589492d82de2f6a3dac54319e11e2e12595e301c2107a319c10b0af9183e886909d0cf6448a2e4c5c9194232542d98cae8b93172473785b51a61172671b8d0a8a9b1cb46d443cd95ca314c69443859a3e0e42145d38f26865204328420b8bb2170453b41df83d65254b3e88a9035b1244a74416d829a36420a9c583149e11143044135a6c210b4430412b98624cf202bc05717cd02e666a93cb0712053c6ca40578172324c008871b10be1f240958a35176a00443df812900ae02e49e88d68825702e409a8057176a00443df81290359015e02b8135017204ac49687b48257015c14880b880af30d41c28135176a004438d885f101a1f241bf809302a621743e9805710d21fac43388390f1e05b41e6854d0b9204ac767897d1a16478c754820b08c60ff40ef8f2b0f160a2c67d860f01891536008871b10be1f245da8ad50a9a17260088af51e662b6a1e6c0110e36217c5da8385026a219c41c8093101a054c0b6846d079a2bac66d854d811e4f3c6e743cd826a11b49d5845f08e6293c0f988410799082e754830104150f36339813482db2d7455a8e61169211b45a08467194d) (ReplayFast.packedGroup 6 0xadcb0d4cd786d63a4432d826326020b941ac921b12b5335600383dd0ece30ec653cca7001133463548daa9247107c51f4767802a1d9c615871b10be20f43348c2e8ecf002405680570cb6001c1ee801500da0f6c1c38ca702b6051c0c2859f0b3a1c3465786db28da1d9c20b8cb125460c4c18a86430c9e0b8c162810d01ce1d3c4914cb18d161b0665882d08d17196c15b88930d161d1c3604767800e02b400a8ca70b3e015c1c3859d195e1b6ca3690ef0ece0b14658c6d90d291d9e00380ad00ae329c1c3815b0b3a051c32d870d05a20adc34587470d71148e7a0906f21ee454484891670452108c18d85230ecd2bde89d85c115ed32be8d2868325cd329e00383db19113296053803698ff094c63f4ca39a9e05bc5f649079d022a64483830116e53286a488c510af512ae25580148f171684381946e883f107c3c58e4498571ab43558c2a88331064026805e993f3abc82c81991f01327674889a3001101b600383dd00d93256a1e934c99272b3c6f94afb95c6122457d4c05980a30ea61bcc37191730ec51f8c2f0cd217648bf4c058e32217c41e8c332cde30ba5e7c04900f12f2626a8ade83f707ec51f43918cc60e425aad4f706cd2b9694f847508f61c045aa46a1a2822a1a270c8131dd5113e0948ae48723035c5e7808916790e260c481cc8413113c8d393b4800f1384397838906d6001c748820909c21cac1c886a09323446c82781951fb90e2661a8389000e0e4438495b5041200841b7836d09c2308c07384f30c32323a20cc36f00be264484a80af019610621c8d1a90712001c8f384e10e56001c056839104124a8c4f443918722110c61a92110f0e0ce40038159004200bc1b7836d0e121c2c270872b0daa12445e48c0500ea038c623d259184530161b78787000e13849088339005e1b542488185180a0b5c19e800702b21384395921125fa1b0c09485b110452f260c285f5147e2acc62388931791321622286b898cb07ac2c484f30c113146070905e97eb04dc24b4785a6423412270d1a9000e02b42708784975f01149c54ae7a90a49fa52fc6790cee427a270cc3509c219845fa86b88f0b0824ae491368897126422544e1800e1e142708a5f0dee143c04280a50412314461a4a5f800e1e14270806d186a55240568baf14be3144104847b226e4f1c5734c51806a00cc2248455029e35f4a818874988b19845aac2f5175113863c284e10e52001c0568785011608242748c7c89c3001c045820909d2139c133806d0e1e13823c2cb550e522d546229549000e328c3c280ad175e11f42248447005e00d41c883890e0a1c9c26a8adf05a60b5c19c8c5106b230d44ad86bf061631941088c6f8c12308a632c21d03ca308a628d13912960d9a622cb552a92001ca5d847497a7033406786e0979f099c06b86b301a62f3a5aacb5507120db4036835b2182542c9754b558f0a0e2438587050e1244e461a412f9c2204bc7074b49865e0d9a57bd12d271244ca3c2c0070116111410442919e32189209fc6d905a9001e0038291027d125e68293211add04fe1c487090ce6001c9be849707120db409f872b0f0a308a573c5ed1acd125e00383890e0a552c09f84970e4e0e241b6839103862b7a24bd02908e9112e2258497191d2b966178c3b18222b943558e42904730bc61d8c110b32208c3a48ec318712b9661d85cd1821138632e91bf09c12b7e16b8d7705a5296633091a5089a44e24d7c8930d291e164d7956d00561e120a7c6bf16921ae209fc389000e0e440a7813f187602b438580571846557c04584f314b1281e6708a06902b1cac6b74385a27643a48509135102a44a219dc33b2d05001e0038384952f1a9c61c41fb987630442e88ac5187629f4b1a8c1082374a140fd861d023529f6617890b1875298606b86cb293d248e0fd824d028e248c06b8c509247268c39cc6611696527a003c007071246a44918c9e84ff1184858406d815a1cd2003c00717a601b457b8a7d000e2b945e9810704fe1944067806d0196031c39c47938b8617645aa8d4b19ae1e4c573473987220e248d48c450e72116c632862684ff09fc6424a0b933a4d3213fc27f141524de54b8936942305bc6a54a0b800e2f4c0658ca514fa18fc56f4007a352001a3c9c5450f25221e2a2888693fb286453087931415221e5088a010f2627f213fc59f29dd001e00380ad01a2031c13f939718de2acc4434c6f800e006c01580ad01a2031c13f8c6f0b3e057a4f4c05713d1001e003838499132c8c1eb4c8594fa316e39585f498a307ec8c6824d105d2ad602b8da8952f1ab43558a96800f02b453e800707120e441b6815b1346316c22d941d0e56005455a89192ca60c5495886da956b02b453e80070e5e316c1c8838902b650745518ab306da268c22d836f0e8e1c2462880150d721b6ca3695610ec20c52003cc5b000e29f4056815b156a321423c928b08921114644914305de1afc3958c7c9913316c5518c04990b31141c44c7d80ae30ea487d5610af60384177890e94fb56f453e4c6fa72e13ea632d3030875316e2cf839094fb46a453e4c53a67a308a53eca7d1869314602b8aa4989703845694c4797a64ff4621c105062926461b5873905ea264261bcc330d3e30ba618ceef2af61b2c83e4c2d81ba032c1b34c1f83ee4d3260bc18124ae0fca523c3a5148d)) (q (ReplayFast.packedGroup 6 0x6941468019000e0e1c01782c9034a0f7423081c70596154c18a83db05f6154c2648695164e3be46118e1b0875071e748816b1abd0696003802f003201c41ed815f24ee006401784d3000e0f6c32d8019005e01c45288703133a55440af802b059201d41c383dd09aa13245a5899d0252308c1f98f19038e19445fa402f800e0e1c32d8019015a00bc0fa81a5028e056c22b859d098a1c3465892a3091e268a0d9c65b056e0a7417481b283eb02b40178007070e196c00c83dd07b606940a3815b08ae11842cf859d27d21a1c341848105a24fec01b829d05d25a1416c8367185a07d415282fb987628fc2e28c1a854b30b419e8ae10ed6183461d871d10be21743d98829164e2b1460d8305163a16ba146c5db0e6907666088c1b2a8a30ea0d2c02f000e0f6c591804f08fa588c611402f800e0e1c00c83db07ba02b4748804f02d6357c591802f08fa159439a416b8cb6336a017c04f19ae001c094865b00320f741ed8b230b92267423e87032aa200bc26c85b1092d053e2c98d0481571e24353816a80db2ab45898b731906094c5f34047a9224b3a017c007070e02b48cf868705a230b464a4019815a001c1ee8ab500da00bc00383db00324ff4023822104f22f3a023d3fd2a2605540ac89588033001c1ee801907b6011c0178019015a05640aa814307ae220423a844909d20aac35f8c8f17a645bc29682d11afa2d22017c00707ba02b40178ab4812f167c644402f800e0f7400c802f07b6011e00a86990012322a017c00707ba00641ed8387005e011c03c80c7191216749eb804181ae527a017c007070e0f7400c83db005e0b148b7804100960c340558bd32c9e1af2020d16f0d320c4417d80151912013c9eb859f291a1b6c020928b2c5e2c9a020c50707221afa01ec0e1058500be003838707ba006405682d1005e02149bf830b069a346c3d080150cc2198c4d1844e805f001c00c82d1070e0f6c056802f27960c4c00a82e31912013c9eb874f13460e443a384430d72323c296893c805f0054644804f27ae167c017928b08f2110c49e803d021a243a017c45b072211fc5aa810d0db50066036800707b60f7400c93fd059200bc020809704420e3c13c87050e1201e4010928e812f011c0ac8079129648a434a4041a7fa0104110838f282209b413c895b2ce101069fe80472a2605640a180790bea2b5444093eb0a1d00be056800707ba0f6c036801905960b2455a93fd062a00bc004838f0e0a1e1c32d8a59251d00be02391ad070e544c03c80c701965244017816715ca167c2ce8651290210ecaa89302805f4854094865b0cea18a4b0d934d03b22674a1e81171346457c0d284f3195e167c0178015029e3664146809700810a3649b8a7123721aa463f414f870a025e3c98aac805f005401780972d1a17644438a00812f2c1c020d0b91ff641bc87b8423077900be57b83850d56082a00cc00707ba02b4017800918fa053c00c802f071e0dbc1b68705000e0f74004801500da50441ed8955008211d4482864d0c7e06141108923014630ac0738aca808321d49a9826d124900be0a782f900da00640ff800707b60f741be815902aa050c1eb8475245200d4017844709fe21d47c780a91afa0b141a6864f043a156c32486430df61e5c94286951b164c9c0f18015147e3a0454c8041012e1d743cf82a5051a42e46158aca829f001c1ee80ad029e015c3b38c3a829f001c1ee8767002a0f6c00c814f004a01b43a89411071e4f5c382836d0832061448380e70c82248c6158b32920f196ca088021009a4a3c11082bb112612445ed93f68ecf1d44004414f85e611d43a880190012053c1c7475185e6001c1ed83dd003205640aa838707ae17d4223922908ea02b400a82ab151e1a143604523a45e193c110414f86de0db43849411029e13ac20c448f8cb60adcb35438d800e0f746d442f3800e02b41ee8ab4807b04349678e3d06cd006600c82f328da1d44189803d001259541c7403d800e0bcca368751062600641c3803d2ac638bc2478d18807b33542cf815b000e0e1c3a893d705e651b400c8483015a0f741ed8767002a3a4460b842d2ac60e34abc874f194255841f983f1183e0b7447986d112ea122c01e8d9919a2148c55285c319463f3c62e403d954a3664483803d0d52170c6a5490799463f9a3a8c2f3003233540368751120e19242d0490785e6335400c9563090602b436082db120e001c1c38ce507e11d4638187070b0a4a443a8852d0d210bce0038019002a3354179894d00120e3c38287092caa27a4664878693d3110c94782c51a1d25369eb838702b6167c2ce86db088611e49e5842d13461a1c949955b05a1241e21d8c1c85e7335400383dd0ece006400a82f3001230ea427c0e118a2487a179c00707ba02b41c3815b028e167c2ce86db0886213c4f4842d13461a1c179849e909f110c0568e91193a1a1c216849f053a0b9c56982d080333354036800719be51b448392a306260c5432482df05c60b1408680190e9e213a483c007120e0f743b38c3a920f002400383db19aa0dac4a68e91015a0f743b3801519be51b429e8129028e167c67283f307e2076417582ed0e9e55844fe8c1f0f2623cc4ba848b120d339674880ad29223284967874f19c30adc1684cdf800e0f743b38015187633541b580090b3e167465786da99b7) (q (ReplayFast.packedGroup 6 0x9745df893512620ff438e8f8b10ce0cf441c86350c76145c29e80c50dfe1e6c365861714fa05bc46f8de6804b001c1ee8025001230ea012c02f000e0f741ed80510b62009409b4051800e02b400483db17ee309c020c71d10d21fac213825d147d00be00383dd015a002400c83db005e30ec02084a90dca28fc5628c2717ee24d44988110808330c461d8015184630bc3558c050b62452c9818c66805f002400383dd07b600bc020846103f501060178009000e0f7400a83db186d00be00c8009000e0f6c0568eef2af61b2c9518c3111261394275856728d259c479780e302360e3a004c01900a201040a38493015a01040a38057000e3a441ee81f500820064028851d00121184020801900a22c52004c041001200641ad8315009600bc0a38051000e0f6c1ee8b2302be199432b404185e601041b5930b00321cbc00383db07ba04dc020800707ba02b40b28d6f015a01040b2871d10be207c023c5911a090106028800707b602b4020812f25fa011a097c36b294a037c42785330a7200c409788be808f011c02080ad06d600643678d1b05da3a4400383dd00124f5c1c5815b14c1011e00480190e5e001c1ed83dd015a0a0c0ec80472b1a0ffa023c0ad0032329c020836b0d9e346c35a805122de159c37c804683b302b400383db05060064653804100a20dac74881d914d209320ecc1290d9e346c35a82ed22de0ba438e833d10be0b4440f807100ea1b3478c8ad1029d011e16887430a1d010600383db051a010497e8467117e2bd2020c0ad000e0f7455a8007003201441b583db0012010445f81d92c5e0b2c1df404180a202b400383dd0082011a0ecc009025202b400383db00321cbc14183dd00a20dac45f962f05a20cf49bf82a50b6207641ff82e98e3a217c40f8acf0b263e2c62a41d982520764027899d07e60fe46b7871d10be21a440f87eb0b32109468e8067189d0a96004805106d6001c1ed88bf2c5e0b449bf8b23051a0064666856727b258fa146c05106d63a4400c8007015a0ba415292fd25ae0a32152c00707ba02b41528ab4851b58bc427828d07050ba6439951300110a9600383dd00a20dac7488009194e4f5c0ad8b3d01ae0bb435c89a30e2a21aa151d369051a50f20fac9851add0146056805103e90a3606e82f12435014614680192af600242228050851b00641468eef05da3a440048d5f015a0064397800707b60a0c1ee85f3026e324a146c00707b60064365957b25860b1477782ed051a002437f92fd015a32240b29188851b00249eb815b0e8d0066056801903eb015c1c6402f85c200ba00cd2fd015a001c1ee8019156900be1b580ad1a360d341864019800e0f7400c802f187505560f480d6805f00640178c3300ce30ba00cc0ad028e00640b2800707ba0a346b7405186d63a4405681550286014406b81f482cb0dac0f58cff02c90a360178d5d002e0f546b0869d1ab1051e1b580ad00db0b94131834d1a350066017801900da01060048583218a0dac748800707ba051c02041f5ac360bb41598d1a80db00640568007005e0f74004804786d63a440a3815b183e035c90d82ed03e90066004836b005e006400383db07ba02b4b01962f051a0a9402382a300d9011eb01962f05a2011c57583f2854704a4038815f133a4d3478c90ad05461e12152c00706d60f6c0568565009e26749a683f307ee032c06f8c2d1e32165416884d50ca10a36017800707b60f740568283067609365678df483eb10bca4f41d989d6344c0278a0a805f02b400383dd005e2ad20d9ce2f19d104be98a8c1e805f006400383dd015a06cc146802f036604bc62941c78cb61aec4498692836704bc00383dd03b106960868b5482d7196ca178c22825f0024017c00707b60f740568387005e056409792a319ae123c20b8051250a06942f9864d0c7e05ac1628315042a02741268b5c82d700bc00383dd07b60e1c0aa812f091e05640d285f32546050c31f80e70c9a16c400c805109324a140568cd7082e04a434a86c30dae1b54358824d042a0c5419e816b1841069600c802f025e4a8c0038387091e014424c8cd70cb6069416582c9062a0c3434a8697042a386c3818c6e834b0064017812f2546001c1c3848f00a2055466b81a502b2196c5418447088a1ae436a868505a22494623938682d71c7442f8865103e1d246178ec30b32303a097c019025e13540d2802f028605540ac8007070e06cc0e3802f000e04bc2d883dd02b20e1c094816b18ca125a0d9c12f0b62001c1ee802f02b20e1c0948019015a0b4419e8047098e1a543618823274a125a0b5ce9102d60142097c1a5005e001c1c38019025e06cc164815502b211f42648445006a1a5436b86d505de4a920d9c14302aa056454181b3038f11f43459212836702b416886c10db2043424c93fb03660142097c1a5005e05540ac8007070e0064748816b00a2319409782c915064624223868514b504be00c802f1d22001c1c3816b00a212640aa81a50286056405683dd07b604bc26986c0825f126432d86970e061a5436a816b0cea12a454180750e8e1ce40f18f1929060fcc9308651026e04ba0d2c02f000e0e1c32d801907ba02b495187350aca115402882b7053a586c174848f034a06cc951865b09921a5c5a58703188d0696065809f23a2143c2758f96805f001c00c83dd015a) (ReplayFast.packedGroup 6 0xb5a358ca150f12460c1a44699a3062e8a345c5a1093a2bcc0ae46878cc6586a2bac65f0ae907be00e81ee8d0b19845d443e988b624ca1f1d411144d026e063809a874b0c9c64c41ef81a207ba192c42107490c8e1f483e281cf4f04073413186460c94098422d845a1b22341c0cf113918ae306862a8cb3115c69c465781fe21e230bcab916322d84a9e8a1a869f098c8778a55010a028c1a7840b2d221c2406b81e726591666af0969109e9050e019814311090d3e17281a307ea5464299834e88ef0b94980921b12b61e82204d18316850f56581839517590d465fc85b717f50a2e13a828b04410a9e2e6898683a3513406441538e8e2882064c3d508ce11dc0648717054e1cd2064c1530cae0f5415380c90e2e19cc96b93cb0ee61c1c38484090b62166409b92fd06a219cc3848707279607443b9459983ce507c09b4409854e054c1ea92fd0cae4f2c3b9868925ae11dc064840906b6430468794b50c2e0cd4adb4409877e1c5c38f885f103e19cc384870727961dcc20481e70826104464389f1283e52141ad86ff246e086c09485f30b3236e46884657854e054c97e88ac83a30f3c09e817b24e2084c0e843fb8e6e17bc2e443d588ee1c5c153815302f21cd2153c0c902a64bf4153847707aa30d41b8802308e6117c0ad865905c2545a1ead2fd186a0a9c064815325fa0e7e1b8934a854f4bf456192fd186a054c97e80c906e211dc01183bf0e5e1a0c342865724aa0be425482670cce1dcc01884090826104421c83d50c9a191c1fd84c91d8a446c8489161073e0a9c85c43d582a64bf423b8023077e1a0c3b981e707aa086a342c3711ad2586400f962707ab04a41ea4683a5fa30d44af84770d0a4bf40a980c906e2008c32b90570d05195e0f583f705c2195c8b288a88d0b4bf461a92fd02a603246b483711e7a5862341c477077e1c7c43487eb02a603241b892132596543c051831504420cf412788708c831864278931482a74bf461a92fd1ad24bf43208473275636cc0f981528ccb0ad4b0d46418c824bf453683bf25fa19045868d212c6a2a9a320c0c9077e137a2e4c3cf2235137e1e78e0688ef190423b92fd01920f2426f83572c6256e496b85c90812185a26fd2fd09be190623b84670e664bf465e868508ee4bf40648007077e0f2433283570c8119961e4868305ae42bc332468581920f2c23b92fd00ee1a3416991fb18691a0e1e484d505ad19961e482cf279e0b6c332447788ee1ccc235d36508d632ca02fc01d02ae017a320cc3502370dc4203935505b6046a23bd2fd08ee0efc320833d0e3221943a48cef002a56246d3466582c2435c8488f411f260bfc4fd46578c1250e4302464186c611da30bce2f0ce64b5ca76904089bf1ccc4564477a5fa032426f8477061a0c541e485c9255a10f49fe8213059a43ac71745c9881a101ca5a44dfa5fa032423b830d062a154c1e482cd1c5e101cb29843c88ef4bf406484df186a0dc4203935505b6046c23b82cc89bf0f240644477879610f40d8903a88d7170469b42498492121222cc2ed10a910d6135939c881311ac22c875a81934bf40648d6882b718f439f842f006e167c21a40c98192056c97e805709be30d452a81eb081245940a98477088e1fc2064c0c909be4bf40ad8093183903260ad85c925fa137c00383bf08e6119cb2380570e2e1efc094933d175e03242fb45c9877e001c26f92fd02b6024c02b871b10be1f245bc8e0707c228ea2d7c2ed0e9916ae3998056882b07ac63291650c72000492c889888131a24a5f81eb08d611642d5806110da18f4170824b081210522c9c64b209d14765c385451711056e0ad851d1cfe58c4a2683571479147628e92fd02b6001c1df8bb50f7e381c1f092408a3b056c398851c8a83288c99e451d800e14742d88467077e056c97e87330a824cf4511843a8a8335442e98ca88a3b4bf46d384df25fa33bc1df871f161a217c4068b6d1afe151c28244df8e66056a24cc54b19661514671443b8876174c5c1449785ca1cf2249c849256911fe60d8bff091230ca227c7bb009a43ba21dcb970b822e1220cc1d72cf6074a1ffc52d02e10ff6a7b919087f7194429d849087bb256c02843dba94a137c37f43d593661c7a1e1c22104ea1cd21dfd2fd00210ef6065944a871f0b8c39e438d88c21fbc217438b868a1eaa1c3c4e501c50e1676280651e810e0e2bb911286df1c24453436d8e0e1ae217dc42f28910bce0268d1885d3178483442a585ca366a146d0c3199d09362fb8a7883f729ecb1f41f5818e01e2004ca290029001e00492c5000d076615a82b9181902ce45c8743016202cc16880cd003e0b0a0b2c6bb0d7a198427a415f858a0c520add2fd00ad051e38982bd0ec904be01d898a823729fc1f940c58d6a1bfa056c03709e62232028cb3d0112035c4bd803680831704696402f9dee325a012c5b71a59006629c8c8e80130f0c00383dd015a002497e8ab48013006439780ad000e0f7455a800707ba02b400480190dca0f6c012835b005e30ec51f8bf7184e09742eb82f9126a24c45df83fb07fa461c7c58867107201045628875181218ec2a4853f2409010612e85d70a820442017c02f0012309a017c00707ba002461d8007015a00241ed83b700822fda012c00707ba02b4004801907b600bc0128b27184e28fc61d85d717ee)))) (q (q (ReplayFast.packedGroup 6 0x223c5828220911f196c18482d6911b196c4ad80e30f120aec26782d4910f143c35c86bf013e20fa360c0070d8250c2442c1e707ed213e355884e90f3306c8b58c3290e321c400a86ab286121c63e8816b04ea001c37c80570aca11849348f550eba21b4a1886a70e3a217c3e4881f15263a245d0486d89d6186430d850f013e038cb49870701ae07a4aa8484f8e3e217c40f8a9323062e82424d4250c4d006600c86b89053070c0e49352887710ec2e085d323062d42411c71b10be1f243f8ca171d122d1a3e8c6f913d507762eb870703b90e1605482f9031613fc0ff83850f3e072c0e293528f3f3a942498f248df3001c1a7464590a2039a1a7c7330e62005c322816b0d4e00441a78c388c8b1cc400b86a70f3e005c32286a702d630948ba86f88d83199c36046458e6605ac32287bb815239fa322c7310c8a005c353879f95b21be600b86a70df22ee2322c7330e62005c35586a7002a11848ba816b002e1a9c38e885f103e1aac00a8461193604a49db8b910c8a2e6a3cdc1e7027a086a3c9c15728c91e264d786ba8ee703e40788e9e8ed7045ca82476785561aec17680368ebb0524a3245d789d652522e8c7171426460c50f85d10bae2e320eec4eb285e561c68981dc8ea317345ca9183169d19f679f840a8a8b151400a426190ce20e4432874910be203497c8260800307ac99294e900011026204875a856307ac8b282b088d70fcc1bc888e88b34eac106416b800e05aa181cf010cfa3cc20f7d12d0cfa428a0b5c0170d5605ac00a86a7008611843a8416b82d607bc02b804308b21b2c32d8e8b1dde1cbca1782d90dae159c37f833d17460c0c23546d79516005a22cc16b002e1a744f781ef00ae010c36b8d630ace13ac098845502e2119406694910c7a116468d46d79462005a0b5c16b152e005a0b5c1ef00ae010c36b86cb02d51b5e48580168caf0b9413190ef0d0a0214053863d1056314432b4699a1de0e94053863c8d0f143c053847a8a0b0b9468d420d8b061184106440985da20aa1f7c69916b50f562c1820c83df001c02180170d5600542308043002e1aac00883ef13de1cc400a87330812196c0f78c2305ca083c342863d014e43ba0f7c65b07aa1194275956d27224b9c83f82e3006e07bc4ad85691495102634e86a712a50fbe00b86a70e661cc46c18bb91a9a16f4a4443d5a97e04c21dbd18316d904c627595e103461c1c098420f85ca4becb48935d081502c63978bb88087010c0e880b119cd010e00380b1076e0744021820f007631dc5d687bf02521e2438d886710720f546b88cc71aae2bf42de953d07de4cf454a85e3196d0f560e880b1076e010c1078c7700761e241ea8b030a0a3572107c0b103a235743b5840903a20edc058820f00ae010c3b38e651a2e141605881d1185e35d422782570b7a2d9414492f712e24b92204c1d1076e02c41078057008634bc5718b991cc2095c67c953d14ee349c0e880b115c6304c2278b53011e3ac4094933d279e36fc0e58dc4841f0edc0e880b100ae010c5638c5916fe31ac5e289450b7a4c647308a45276e217c6278c6317e604a44068583089e168459885e318821412021c1d10162010c01d86291606083c5d687bf1cca04a409684092a9e1b5a107c03b0ee62e62021c0b1076e07443b3876b0f12399439780430eba015c38b8d971a2e2a6c19d86ad002a357410782b7185e0ddc343475d8ece1dac0e880b10f12399402186290812553c3ae478983a202c46a047738f7e04a409681391a4e29dc9e88cf88ed707440588bac8ecf02c40e88b0287ab345c60583d48ebb1efc09486d7a67a357230bc3710749102668b896317590e9697d91c904c5044632d8860816302c4059c03b002d02c636b83b70eba02c400380b30d5631245c486e52cae338c56b896b12da32340888a6319b2178c2de93b724ea3372059c0b1000e10245c440b1802e1aac1db80570eba001c38b83a5002a02cc77786cb28d202c4235835b167e5a146118ac5184e42c473083e7041e3042235cb5b16ae2ae459386171cca0bb41078b4e81630be474480b10fa21e144348af926322ba2059c3b70d3a015c0598b6b167e30ca059c2f9016611aa1d2c6ab0d3a015c00a876702fe1b940038ba711f22b0447a8bb304ae04443658a2d173a01dc2f182890b7a36d470b93131f1603c41d2417f800e05fc5ca4767800e2e023aec72f0daf1b5c00b86a719e510261db80571812113c20446d7800e005c35383b700ae1b5c3b5844f18711d463a88d2321322c423a8cb912a8a2e6a3a7c00717291cf62e994308e7300542e993388d831a743538bab224e2d9a1dbc0070e6607441db8d75175a2c0ca9e8a9b07c21b0439c80b1144a37121dbc73d0d4e0edc3988cf2876f1cf4353874f076e1cc43b5446b8d3a2c243c28b6a876f1ccc3a8835708d632441db446b8e6611ac3a8473d8e661d4439e8ce30b7a336239ec7510e7a16f43ae8c1b089e35223aec7670ea21cf42de87730eba2d5a3c2c2a11a851dcead28ab88ed72c443ae8b708ecf1d4439e85bd000e2e7239ec733000e2e9c39e8af916c21d76150808f279e37023a8d4310d4e1aac3a7873116220054a44934106ae3244555474f800e1cc45dc473d984e113c6bf473986ae42c239bc00717591be635394888daf1a9c5dc46c98076381a360c07306c2) (q (ReplayFast.packedGroup 6 0x15c0b5871507de0774ae184eb0b06527489c815508a501ae230802f8e2e00bc09b86f90e2e199c02b806b001a1a74052824f02d6027c32d86cb285e1bfc19e95108157012423d40a5805e1c5c09b806b0d56005437c87170cce015c035800d0d561a74003802f07ce1b9427f816b03fe17cc889904b0e3a03dc43487eb013e196c77786cb2af651a437f911d285e139419e855f0a3218742a891191032205c317882d0e8a1b1c1118265064e109204fcd6303ba29f2035c02f000e1744035408d88f60f5ca32406b8df21c5c003802f07ce2a72017c00d0df2015c0b5806b013e1aac00a8077005e16c426c800d13de16c400386f902d61fc49d1808c813f00bc0038822805f003437c805702d600bc035c26904e227bc79786cd0eb20aac27293d9014a02aa017c02f15161be402b800d005e027c0c586e502d61c5c3338f2f2236458483780f700d601cc16581c110e643dc848821b28221b2c366828f0e2a078ca5c81e121ae31142c6956a80d701ac36d8a8f014a4a4a04fc02f0e2e17ba017c00d0df205ac03b802f23c21c7442f881f13de023622a805708ca0234365957b09361bfc2858895044208740f18129038e57947498c10811b3cbcb1f8dad0ff2037c055406b89fe3b148b080f300d61d5c40d85570aa236e4289861d09d64572017c6f90e2e003402b871d10be1ecc797816b08ca199c01789ef0d3a0d440e2833f0442023404f865b1dde1b2c22a942f05b24d6437f8409067a0c14590409f813e27bc23284550a1602ac0f18a7c86a3119403b83510cb61b2cabd942f0dfe139430e8895070a078c2638788870b086c0d7813d29561d9c20b435186a213ac6b1435185a62b7c8b786630d7d00be37c800d00ae3cbc0b580770952062c27f802f038a0cfc110816b013e504437c805708ca003422a850b015607940f18c2281571b3420e8409053500be3728ea5222e03cc03587571036154428c85150a26448c88591110d961fe2006c00d0b621f4437c805702d600bc1c2816b005e02a400687d10df2015c05583510aca00542e685d921de28e21a8cf55000e52a4272835104da0ff21a8c0a926a61dac10e40ab8fa21be402b8f5502d600bc054800d04ea1d749a9813d01ae15b42b290ef06a100be01780ab18f20032055c461005e003433380ab001a00bc00386670d6100be3e8816b078600bc0a68522805f1f441e18565002a1aac29e800d0df230f4017838b1e590f0e3e8816b04ea00342d886f900ae1c5c33394a309d2053423093090786086c383964f048a221a274c00d000e13a400a86ab0ea113a600685b10fa21be402b816b04ea1d7422a9399294621b403b84e9006e035c8f0853510920c2428582d1056e0062274c13d0f36073c0fe821a80cb49b4880400d8fa21be402b816b001a13a4032838588b60e1432794a908de022c275873f0cc60e3a1c2c45b27421e4c39f82e31f1d0196274816b001a02a400387d10c521be402b87171eaa01941f3838504da193c9ec83fc870b02a40ff9353043a412c08b95570302420475089571fb10196274816b001a02a417c87d10df2015c0ff818b04ea1d749a9821d022e035c2b6853d0aca0054355871f10ca1ffc03281c1070901967908065098515b6a548d7d09d60e3a274c16b001a02a400387d10cce13a42ef85db0c9a189a274c16b001a02a400387d10df2015c3338f550ada4d4c10e81172a0a02a42f4864909d115b6136864b295213941fec491124a0b7c9ea400d8fa21bec327888d07fa116c37c80570e2e05ac3e88871001a005436092a30ada1e4c39f863d29be0bb468d456d8df2015c38b816b0fa221c400680150d561b0432d86fb0ada2d54446800707ce105ca508b2723062dda37dc88d07fa116c37c80570e2e05ac3e88871001a005435586c10cb64a8c003846f0e7e00c4a6f82b70df609b413c849112b60ab237dc6f90e2e0f9c3e8805702d6194495d86fb081226343b346fb8df2105c3ca8b2723062dd21fec6f90e2e001c43883e7111a05ac02b87d1001a005435586c107fa1c744328749111e193c32186fb2b0e213a447c16b0df2015c38b800710e20f9c44687d1001a005436083fd0cb64a8c447826d04f2191c4ad8b552b0e2664427488f82d61be402b87d110e21c5c00383e7001a199c446865109d2223c4c044e98a1e088427483d6911f1be438b800710e20f9c446904b0fa21944006801500ae05ac36092a30c5207fc05293fd10da3a84427895726e10ff632d8667188a28fc593847b07ae029402494f307fa2cda446c6f900ae1c5c0b587d110e2003433380150d82001c1f3864d0c4e4ff444746fb8cb64a8c29e86ef0d864b9c35d95a905d608740f186fa90b3078c4ad46c1800e0f9c3338b010c9a001c1f386490c4e4ff45ac46279f5e0882006c6f90e2e001c43883e70fa2015c0b58565001a13ac2878465010a1b0432d907f06120b3c43688591125003623087d10aca12a437c8717000e21c41f3862900ae05ac7aa86c10cea196c446911308ca189c136827912b62d5488e800d21bd189e88d86a70fa2159437c805708aa1944ac1889d0c7a3c64313488d8df2015c360865b0fa23d5438b800710e20f9c0b5889904da09e44ad8b5525ce1aec272849105d6223244ed48916f5226636086f900ae05ac38b800710e20f9c003846509aa) (ReplayFast.packedGroup 6 0x17dc06187310e5a0f240758d6f1b52195427440c982560af407492fd01de118c064854c81df4bf416382bd0e5a0f249fe8e7f02360b6c07785f50f2e446ca68803b164903be97e872d026e36a2074c12b0e5a0f24074812f0d1a119c0b080ef0e6206a2097c0e902561cb41e4819d02c21ccc0bc8167025e06a615e872d1ade36a4ad5865503b1067639683c9033a00ec399824c833b04ac399872d079217dc061846d0e6203ae291838281d304ac39683c901d203ac077c03b0e66262a075c72d0f1103a6095846702561cb41e480ef0bea1e5c7bc80eb079203a2075c72d057a0ae415a83c914561ccc0bc80eb1b5256ac32a8c0d02cf1eec17b413788da0322077c7330e5a0f242fb80c3267a03ba095c73300b503be0748d6e80b70f24396805b156103a601d911a80b703a407780710792016ca3b82bd0d8a0f0c095405b81d203bc1e4812b00b60d5c163813708660ed209bd4f1035206ac10e84610089016e02d83c9059d016e1e480e901de01d40958071056a0ae4217805b081e0eac1d880e30e1a04dc0a28aed006e036410484d710d61cc4133853b046e187209bc075081e038c203872d0792059c8e9845504fe0ffc132405b856a19641e4843d035201c415a842f19ee58ec8d895f70c0a04dc02d8e7e826f0ad4396873121d6129c1e4951b0f260674610412b80e204ac15a822f0d8104ae21786c081df0f24ae380ef07920b4a077c0ef06c60d5c39683c9025604dc2f9911b210200ec6cc86c7054215b2095c12b01de0ad407483c903b643ac20383df29e21c0411383c906ae046c20390eb06c60a2c06f81f10662323a145c363107650f4278864883b71cb41e486c91875067601d8224825703bc1a983570e5a0f242108393025604dc2f9911b21023de401d8a2b03fe0a2c59b819d086209aca7883b3030643fc80b812103b643acab590c88517567c50c412b856a03a4396812b21d60a2c0f382988517101c234845708c22154132c0431add04ae077835706c203a439683c902560a2c135826518450a2e3e0822084cb11540f483ee825703a439682650256010c61d42658e5a11840218c20846f101c1e48629186908be38185ee844f055c2cf8aec844b442c88f8fdd0b523052077c3c905ad03ae5428ba302663412074c7330e5a0f242fb80c301d207fc075840f080e1cc458086750e260af40aa822f01de4ff437d915b06ea08842c6955681df0f248258225212e3a8411b80ef06ae53d441d90c90a223b2a112c227044a3f64a789016846f0e4c229884a845f0f242108431059a4ff42fc40eb879208bc18b40e98e5a030c2fb83c908420e4c14593fd1e4203ac206840f080e562c82580e9046e19d438982bd02aa425c17782f906ae437c18c826485df0f2417790c92102446c17f803b0cc908de2fb80c3062d03ae1e480c30bee4ff4790822f16021b941b190df087a03ac8cd823700aa3f62145c72d018617dc1e4828b062f1cc45804237a1be10841c990ff087a0c6c56d91b12c760d2c25291190f7a1f0c88382370fb64e0c2908403221e0c5c88e90c90d6a1b8a145c3c92b8d08be1e482bd212e1c4c0aa89c90cea10841c990ff2c6e0a2cabb94f106ae53d43d39017045e43223abc12701b11bc6378803688a753c43ab41c19726070221ac2392c3d0bde0e8944d06ae58c473f896f1ade10d405182b5057256ac454845305ee07a432a86fd006d113694c87f909461134301479383b227dc6064789a5fa36a23b5c46d03a11d9e32a942e8eaf21bc10d475196062eb409c8d168e8b1d1c2874715a9ee2d02152c661132e0a921e1c71307851bf627980190c8901ae23094fd00d51bee43782208d8f2da45b745c7857a001c2e3955705a50ffe06784e507fe0a6a360c4d50b411ac610983108ccb2d7c50c8255156d0dce1b9966c8c5311a4207845503d2035c206866509e213cc0718037056a18a2332c7310c93006498a462980ea0b32313d4f108a5156e06784e50ab605c22f7c7070e165352124d4f1049211522ecc58309d24c9caa8870929e20ee41ea91f48b9f173c81545d188b611bc39f458d8e26055415e878b0b1a171c94388f7006d171e1ba811507f9163600e849d0e164a1a2b6cbb70d362ec22b2c37125f5155e00a85c70d52210a2a8cbd31691148e5038d810f6a332a289c9d3006d13a6993942f20fe5544b438245107d0a361468da2893717948ce44558b06114a21dc5e520d10ff615e915a87df4cf42fb846908ae1354b3480368787456c08a9286871f0dc433241c78b06071c237837102690e2e16982d705720e161b391912b310d4637e850e868f14e437f433f85c61912182c2e1228d0a3eb1c887708d21c1c1c7842e80bf028c02f428b857a1c4c21e963728b6575a132cd07068d071e2c1956d270224a20e2c17b2cce38740e641c1883657d20aac03106e60ad494340a5885e133204fcd692b4e308a035c5db029a11a4145402f803a07a409e9094801b05ac0178329001900be006802f0ace2a2c035800702d61be402b800d005e15ac0ee83ee80d700340178567002a15ac003843b0df2015c006802f0ace30c400a871b10ca1ffc29e8878805f0034397802f00d61aac230801480d705ac37c8057005e116c2378007001a01ac052809e81e7008c31e85af1a3502969518eef0b5e30c204fc6f90e2e))) (q (ReplayFast.packedGroup 6 0xf1426386130ace157423d80350b12054e26b81528a27139c39794bf078a131c19f82db0be617d42b388810a26054a2fac50f02e21d0c07f82d08be70b6c00f80491039139e00383c50e5e52fc39884e309ce120c24c80ed003e01248d1936906e217cca4983f48be7092c20e88952ae102b639794bf09d602b4689850f05d615ba289cd13078a1cbc19f86a0898f00c458b44998e5e03b4a5f84eb09c6139c8d195e30c7a0fca04dc72f297e13ac05696a31a260bb437b809b0d990c7e0d784c6815b13acae19611241e1af405681f10d9e1b342b7831e878b0f1439794bf0932144c2fa80a9014e17cc48184d68beb0d6c2fa45f99906361412b8b128beb144c29c855d0dfd17ce304870b2b1e22a21e2c35b078a139c04585ef862a0c3405382e1006d0f1628984e709c600c400e83c510a9144e9e085ef215a4f0430185890932029c28944999a26143c1a884990add17be098800701d9176694294511599175e4ad86368b1b134c16b456d8c0245da12fc25f2a7218ea231c46303a115a6030833f0e66015c1b894431fe915560258117042a05722a6d3bf1a2d14be31590731b71147e6fd91ff0c1d14461f694ec89fb1dec69987bc89af1e8c30e44b7896e0052256c4ad002912d625a8014896712cc00a44bb89760052263c1150565122e0d7886e84db02a4275942f0d7a1c1c16f955104da0c52238c1eb05ca131a22ec1e90b16554219fc1dd01250ca618a830d01460cfa13cc919228622bc939812682b30564aed426584ca291a136d4a90916180a030c06112ee021c9a981170c25018697e806101524f2c96b86131a3204f484340618652193c054850f065211c4030852f08c609e403c864d14dd018613c826d25da191c0308e8e86530ca43dd948509ae117427e44d7a952042c26b44fd865239ec30987bb290a13f43dd948524fa214226bd4a908c615fa0e5c1cb0505131e8b1885282873d940a1449b813a56845a6449985ba0c42229d2fb05ca1c243d0444d8ad252a2056c1f3015905e6233817884ab04b412a8eb0886b141c8c487550aee4a2c23a8af327d64d22219d121146a3f7a207d2a312b51036133833922de1e82112c2251fc50fbe5318aab0a8e2a421efc7070e12049a159c59f2a090a5615982951a350ece2cd847a8757007cab9439d9c9e0ebc741434f97d20d3c5f0438b806e1b14a47438387922724398872d25fa0cec703427784ee038a1b1c0190c050d86125855486a7195401482e5092e41fc227434b84a63ad215fc5a30b523fea0d4c1a903eb0f9424d41a983ea16142c1870b0e0e1c0c39594850506166c39481ab1222087c0f182872c3e03341a595d5057e13d435f85af08d258140d48caa857f1c0c39585850e0e118423785d1251e0afc079434b862a024a0fac72b2a1a537200dc01b03e90cc61ce83e6864b388c78484af1e190c5e5078dd485ff1c04384951f2a350bde85485a51f750bbe18c94128533088410e81172aad09960c58ac9064a09546364159941209546c38c70829b005c4f780110d56196c77786cb029a1d943488293002a11a42638aec829b199c00b80110d961cbc38b803b0df255ec777826502b2055c0a2814d07ce003414c80512d160a4c34a84c905a50a6600b80110d9600ec132800d028a055cabd8eef231a1a54149874684cb005c008872f0e0627bc01d86f92af63bbc35585a1088a09942d7846900290996365957b1dde005426382650d290a2e37c805684ff0214045850e84cb11a414988930bce0d6c26886fe832f06540cb8e76849b4cb438495e0849313ac2eb95871a261c1c3218886846f0a8433742278bca0d0c3818726833752145e98e870dc106467208aaf044e06440cd8e46844f2abc7198e34844b3f8437942098c5a29d20edc2df0625000e0018b2683b3088421a821e83531b6c917872b02ce08820cecc3f07e5052e00e814a82cf5214775412f81c649cc11e95f480a7014c02c8e9a82373afc7b740e994ba2a842448a80812f23a404b87290bee030c7024097823606a415e812f20d203a406480971f5e0af42bb88e5033a11340044097825e41a42f880c9012e0a0c2bb8167049211348b48a2914b9059ea468166833b15dc5428f77195612646b641678aee059c65540e9857a04bc15c82b5019241a4074819c83530b1c45940e99f5e02a42f88221043e116c0d482391c4211bc3a680e8833b0af409790690be2116c0648283056a06740d4c12f0e2217642c180eb1251059e1418acf1f0d046e15e812f056a032408d906903524ff40ec85f1012e0a0c9fe812f0e2252340248af308f201e43a392130892033cb438c8f262a0dc41d695df1956059c112820514061a7c56441a9857a04bc83481a91f5e0e2a0d4c1a919ee4ba20d4c2bd050615dca468af314520b5c61681832ba5046e15e812f019241a408d93fd035207667d781ab8442087c11c955483530af409790690be2116c064828302364ff438882b50092462c2cd80370a1e03ac275819d959e059e1e6904e82370af40979069023617c2097c5f70a3d046e22d80c920d21c4415e84a305720ad416b8367021a28a4237859b006e03ac2ec8caa81df14b437040eb86ea475a074cfef2be5032609580c90e66119c1e4872d131600ec3c440c98e66032401d83c90e5a0932064c3c90256032411787330e5a) (q (ReplayFast.packedGroup 6 0x55c24380e685630a1c071822102ae1b2c1c894f680a3078c0f481e50b065a1c15784d70a720a1cb42822102ae01420f1c21d090a08fc22a409d8e5226d404e80a9138a078c4f980a90562151c4b642b180fe020c0409021201a0c2c70d9011204e1ba481241e3a44a0ef4a7d409d8e52078c4da81e503d207f404e80a307221ae435f82e3107e1912151c50112d9084e1c895e083fb07ac49541e38e5201ec15181e303fa27120f1c09d014602a423881e303ce0b9413185d70d8e0e4438a41fd80f60a8c97e82af0e52489410980a30152020422282b1061a492c1908645231a07f427a831901c214cc32d82ff13c60b0c85e83cd206e18bc86a4321813a02a435a968503ca13c4207918e8563084c05182e306161adc01b917b02461c34388870f0e424baa151c92b03d626d2147c2e50cf90a2639689f88227044c00a86ab0e7a199c08986f905160a241478c268513019c089828908f62cea147c1a32c9e43ba0d1c2e5034609341cb86bc80bf1c1c2c385830b0a1b1c2cc805f006d0a2614486ab0e790a2600a81138df20a2408982a300ce0a3caa28b28851f0a2c0b586f92a8a2fbc2388c4c82270a8c144828b02d61be403381130b7a1714597893f051e290a089c6f905121c7442e87d305460a2c0b5806702262cbc49f8bc3051e290c0b7839907f2309c1588c60822705ac144828b0df2019c1b4842b165a05ac37c950d051610ac42e8289051e2f04520816b0e2e1be4a86828b051e0f9c2ec82e50fa60a8c1448067022605bc7e3839907360fe41908dd703461ec415787dd1fb61844200436985121be45fb42a38df20a24145816b00ce2cac62b847117e10a261b486f902d60a2c151828908562f5a1b4c6f902d60a2c15182890856543438b8369099a0a3c1f385d9129e2a12266c6f902d60a2c15182890856019c5ad411388d20fd41fb83f906ee4774089442baa1a13321b4c36900ce2d5a1b4c16b0df20a241b4828a8513306c34e82a3051605ac0338c27263216f4433886910721fac36a88ff11fa240458d828f145e097498e95c5051214fc2a491eb0856184455d46d582d60a8c14586f900ce2c9c38b950d051e0f9c51f85d9129d1a760b582a3001a0a2c37c80670e2e1b5434e8c01177a245c58f828f07ce176436d46d5801a30040068067163e05ac145800d05461b5437c87172a1a0a3c1f385d9177a1b6e4a18a368dab0a8c006816b0d4e300c0a68c0685470a8c36a954518211b5660d82a3851605ac37c8067054655145ab836988e234b2151c28b02d61be40338b4f08e23412033c06701660032033c04306d20be403382a30db6279436a86e310be30cc049873127c200546b184cd88d231940f584cd0c7a0fda371d3191a891b5636d86670e2e0cec36a871a8db70a8c1b4814d0daa4c6438d814d13b91b56003885f0f921b543538e8917711b564328749000e0a8c17c918317122ee4b318b7d068a024c0568b808547019c1b48d7b029a360c353918305451b3e2c18c6503d650dc8b2863c86d3001c1b4912706d22e9c5ce8b95238e4c62366c0890116034c06a95ba8d93035c36486a081f7466403c80fb04411b2e2aa83148d931114af0402d805a00ac34046c7806a1ad633186b48d83022418c46b585c60c62350c0370c7a563a18cc6bb2cba1afa177d3fd188601e2078c0f1063246d41774681806e44dc0ae41979192065c340469fa1b243e42119044860b0c14049468d819a1fea340ce59033e3ea233fd48d0db519263248af2807b128c2528035007919b634f8014861f0c3c71782d08ccb001c56185b10a8300446b48541176919660038bb88547001c5d341198062051408c82a28c9f39e48388faa8c9300c401588db02950a6600382988c87079c34280d710560e5c35d46378f8e0e020b8c17104262462089c11315d90f9e00383e68c5700ec38d462987a2001c17480968c3b13ac26b9326846f437411b460f8a72135a2fac72b184d05c611c81708ad316bc2b441438056050a1d9c44707650e3e331838e8be7197c4ef45af84920772156c6d5055916460c58862899b02242d7438d871a1682225c5cd0b2110f6330844a8723196c1c84203a5ae43041ad8d191eae080a212c5e52679107e4e7856487f705bc8f48424814f0d5cadc82630e5a43ac9aa840707920b8421e8e7f0e66084c07e8239014e0a0420f801112ba0fea20fc2631b51029e07e821304720a048af84cd014e010c6d440a7814e236c9b182d68743107c1d08c9e8bc7192c0b34567a8c215763e788252055144e1f28e0689cf0f3c2fb44db8d561c6443288470ffe217c41e84890cfe45ac3368681258e130224cc3d1012d11ee355801686070c0c7a243c58d4600520b8c21309b5054e4968d348227044c2f185e11559044e0a981130bc62aaa0a9c4670bc62a6c23080430bc605340338aa08227044c23386e50bb617842f18a9b147e02b439a41138bc62a9a07fc37b25d102b61c186f881370f1439794bf0136116c2c1846d08c2044c237863d067e001c5e684991e321a8204dc3c50e5e0cfc07f84eb013602b49178a8681ff1ca4398872f297e139c689851301fe0134287856f255e2ad207fc51309ce0f14397833f08f6143c0b880ff0dfe53140a98377256d054e1e284e70e5e0cfc23d8171297e131c06788a902a511ee273872f297e) (ReplayFast.packedGroup 6 0x3c8c2d489a0801f01ec4f682ed006e1f240538051070204a42d081e508421c5c00783e914ce06e435b83a907cd003e03d89ed05da00dc17587c900a20e0409484610b4207943c7808300fa079c009803b001e1c3435b8f388027029c21080510e2e01ec00683e7116a281491d89ba801f014438b803b0e261d041d384e713c627b403e872f0ab61b84181400b8236029c03d81e513da108403e808104de3c145e5800b03ce190c20483a301b1002e4f6807d0106020478584e50f92029c1c081290b4201ec0f292f108da118406d918917963c1400580d7006e07dc14e824304720b147838eed08463c0a005c08100fa2f2c77a8ed52cee029c210803103da002c776877102060c9400a400b810201f43e48381025201ec91f800b0b523c4430f82fb1121002e02880b5001e02fc05d80bd00fa02040058013092a1a94789426f810602042858dfc83cb116c0edc46f0c7904c605388690fd627b403d82e502621a1434c413193da029c0288421026211c40214131814e21a43f589ed074a1c2424b411b93da01ec09b81e50236259448d813112e6046e09b81e510d21fac08d89ed014e108402881db008607f64b384711229076e0c689a513da014405389210c2e00320c6c9ed00a201ec041807d09d604c4003892711c2063400680a900763ce208dc1e50236199c0ed89ec823701fc3c7807d00c207f408d9305116107f6030800713da01ec098818d11f1079613680b18f6601f404089d903ca27643d980a700a201f404081fd00ce1fcc9838007016107f646581fd00fe233c3c789ed00fa4c1446385af114509b697e89ec84ab0dfc46241e5919a1fcc0f2416593da029c21082e52a3211c40b24137901a077208dc00711d5029e02889490236029c09b8733137e4c644cd413780a2029c09b87af13c504de0288949026e1be4053944d13264c6439989ba83f318ac028413780a200ec053871a82371cc44a440a79292029c08d8731026d0776041807d0a0506363c7807f00fa063209bc05113a2279c056892e8237001c08d885f0f1e1cc4028807f00fa23c44f3944d03a204dc3998983260a26b40ee88bc82371cc449740a79292029c08d418da60a22aa095c07d01020c1a08dc0510df2217c08d89cd000e0744095846d12f904ae03f89a90f1e014403e8bb512564c142b488ba823704ac003811a8257014437c885f0256063402886f9101a1f2402181d1124e25a41c081eb25f204a410d827b1375063642f807d00a21be43c7807b00fe063449385af116a4c141068978831b014442f876b08c626245d29336825701444d283bf0ed6118c4b982a712a1046e02886f911de21943a48051077e074423188e311d61d9c36186ef0a961ccc5d340a780a2252412a80a701fb1ccc03340a79292029c49a83832b5626a2053c94904aa09b405383c912920954136812b00a200ec03f81f9147e09bc08d80fd05320634021429980fe020c80992e31fa90636285826e82371b94028808301023db47ba830b1c36010c284811a81fb06348279019047203f4399828085130eec19b83b884df014401d807d1e4907e64a4825504da0d5c144826f0e66014401d8083222207e4028803b01020abc86680510dca386c02196a312550a26372807f010601f4040901320163b9470d830b2036403c39986eb244a4052095c2550256012c73f412b8782199c372828905320f24151807b02550a8e03d82a300a201fc03e8747022e3b94185826f008627b43f682df070d0a8e03f807d01024d54782900b171e15541ab826e853301fc03e808100620eac1e5873305324d54782900b184e4894157910908810a6617182e112550a26028803b01060f24888426d80a2235c05688c684ab095413692fd125509b61c189ec84ab249c1c189cc83fb001c462416598a20592028c9b503c601444fc8289129209540fe89c484ab01f491d82550f2222843e583811d9e04a4212898883fb1cac4fc405180a2230a0f2c00711cd078e00388f883b724541a9896880a327e4144872b00a226d2073d0fb208e108c86d409d82663442028c93500a2024c2d78949138a2374041807d01021ca44f993070f7220441514051936a027403d807f00fa020402881eb266211c4533821d1dc60b8416e80e70d12076ca42888283b71d640a484ed234d039e0f5821d09c649f40f5821d0c0a1c2c18a851b07e50146028809d01ce07944f6807b010601f404084eb04da143c78583350a5a1d8407196870651039e53384eb13d90146394809d138a014410e89f312da299c03f807d1256151c27886331dd101460fe80512d0e0d641944051813a0794394807b010601f404080510e0e17f43008f0b1e6e20bc35c82df1e52103c0778f3501ce53c41438edd1de216a44c740e780fa020c1f28f1e80a301ec04e872901ce0794028814903b6078c35d86b905be13c41f141e38626196c4f1808300fa0b7c35b83e30c063cec29a8f290cee3ce20edc08300fa020420781db1e161acc1b141db89e2386c8c7831081cf07a40f2839101ce00dc18a82e32d0a53dc20787a081cf07a41c881e5006a0f7437e405183ca014404e8627050e0a6403d808300fa076c07184f11dba3bc4714819311410146394809d00f6160c1a181e303ca07a40fe80510c0613c4073828728760ac2073c583068601440f181e90936))))) (q (q (q (ReplayFast.packedGroup 6 0x35120eec1090509032600380c88397199414f41bfa34a20bc32d964c817f08d42d480be83730ddc916419fa7322d120c6c52d101505de6df81cb1b8905b62d19614826f04dc3b74165847a51d2076c2032a8e1cbc076932f1e325134860835b05ba0c540b2834707b505962958c8728d903b6339870701da053e3018040829b247440988af050a067420983f2826f297c0f74131976a0edc6c9412b8452146407b84050fbe036a005c00b09f9046e0058a6481e3002c3b140e7801648d206dc00b0ed102fe0058176817b002c90340bba2d2073455640b585062aca002cfcd0009029e62895e2813f1d8434a40918e562e9a041d5c108ae2ce449c87072a2d0206182875a808334b40488d53008232ac04184670102011c5eb8007174626dc04f8d6d014e2d6c05a8a8502de25142df8aef184611a42ec8aed1ff615d41e640b5804a35bc0208cab013e35b404184671aba0f940fa8d6301631a6c70340a7804a35bc3968c690122354c0208cab0106119c6ae800717460d141508e8910121f343e483f918461edc3f2916d1c7e473416c8257150a0fc4577870b0685027e01287291add02460128814810700946b7872b004a35bc0208cab1a0a001c5d180471aa6020c5428d2d1cd604a403d40839aa634140038ba328c204cc2e580a68103001c5d180251ade010465585ed0bc234b454291d91a09011e0128d6f008e1cb46344047804a35bc0208cab0102011c6ae40818016001c5d180251ade0e4c0208cab13623bec2338a850e5634146a981330b960974a0a877f0fca20cc0d091cd084e097c31d863504660c6c28b9250808f02041748d04804b02c40128d5d0082118c6554025804a2d6c03391830d4e011a012c02500760efc6ae86a70226011e3978d6c804b011c6ae80831a0a02440308aef004a0e52048c04703a23572041c0471aba01042338caa808f1c5c0208cab01063414230804119561c5c0418d05008e176c4db809108d22bb41be86c70a8102462308042808f1c5c023809106b61cd2048cd6904c6308a023c09f0df1010604880411ade144c0208d6f008e357435480ba808f01046b787291ada1a8ca268d628083010435286ab1ac651346ae40418122137c0038ba300821c5c0488057016a4bf46ae4041808202f405f871f10be207c37c8d5d0ed6011a05fcc23070635a205ec6ad0e6235b2048c0911ade02f405f876b1ab902fe048847b1add02f60488d6f000e2a145d193bf1a0902465428d2d0122341400391d917450246396809101771ca46b64091800e2e8c04880bb07a2177469684a9136e18a422f944d1ac6128c3518cac817717746a9854b18d22a1412e86e51a5a12a45eb816f128a2bbc2ec87251fae059c7d040918dca001c5d18d2d150a01043958d5320d22f5c048816f128a11b45778d5d0bb21aa47fd40919aa635b42a5804109520242020c0411ade1cac6a985bb1a5902d625480811a0a199c6b786ab022605ac8c1816d16b502060408729010735bcaa28d2c810302046b78d6d0d4e005a040c083010202c60038ba2810735b439585571aa502060418081025204cc03d8a848103163c3958d5301020e04053c7cf104a053a041cefb150a476469640818b6634b203fc1090abd01f6508834e80f70f942f6807720521064028c03115bd004e230845d0b0611bc58584e8801f193c0ca819f1cb5003633f8014801709b400680510016217c38d86a713b10036028800b10be00344f190a704da2762006c9f313da196c49a8e8b11ba078c3cc867313b1002e003800b00a218ac4f6800f001a43bc13180130016014403d804301461c742d889ed014e108423886c705ca05941978d1b0e1257842f3898880f727b405384210cad0036470807d0026003c00587c913da014403d891b0e3a0e0438d85b102520efc493800d02d6017c2d0407d801607e2009c00f002601f40c689b480fb003c40689ed014e1084028804303ba07f2009c00b0025003e007800b101a262400981dd0161004e02883bf08c659944b0400f800e01fc007800b0f660144009807d11b23dc4469407d814e01f4040930711e20a844e840138f66004a03fc76b00a1004e09587c904a9003e3c780130e5e014400780670ed6029c4dd923b1169004e009872f0016014403f89bb2632264a03fc051214e05344f1401380a21c5c0bc400f814e234491d88a28017078c08d87b300a201f4040800b001e231c3f9876b124d003e007800b0236004c23689268027046c005800f12760be44f6805110ca1ffc41e871700f600341c9803b123e0dcc237846108b610bc48981110b82278ca4695dd09b612248b5892f031620c4400853d06b61cbc03180f10bee2aa2007c00b026e2452005c00b0262014440687b3010601f404081d1001e1fcc28188ca801f2034041807d0a0625a2005c11b08de046c22d811b13da01ec236800b085e0e3c028800d13b1002e08d87c9014e01441c0812908da01ec0f281310f1e27b4210871700fe020c2d0800b05da00dc007850b016a004c1f481b907ce00ec811401380f627b417680370a1602d4053805101064fbc1f681e7037e004c01d90f12266108c83240b5814e01fc041901327de0fb40f381bf01cd003e03d89ed05da00dc17587c9070204a42d0807f010601f40078f1f1dca139497881ed023a038c78e8ed92d12) (ReplayFast.packedGroup 6 0x3fba041c3cf004a004416682b5038a00da030c8510081011e2798040804b004c3b5826f0106004401180b3004a011c03040b38026009403083710b061b3c7fa939f03d6496412c86410822153c0dc814527d5020e02d897e80af0dc4386402580260044000802508ce11a405e85db0166015c6148e2515da00c401a82e10d42020c10a83128167004c05e85db004a1cbc234846100be1b340598aec817b00040098467017a04bc61440bd8082004400980252a1a08dc2c195eb00ad009601280bd025f04bc020801100461b3c009412f88c609ba012c46304de004c03580bd08c61cbc0128011000e000438b8089010a41e4a1188d51b5e0cc478a40bd8022004c2308057073e118c09740118022016e3b5801280231cc4095800702620d5c0a487330022389420392ad00b50046009813102921ccc17c8001084201840ad89d704e61c7443288670e9220e454d801113aa35d467380bd1b2d004609883570256098c008414982f604ac00083831b2504c60958007029200ec1c18130829305240bdc01302b6010a0a4c733002604ac049817b297e1b3a095c001186a4bf461740138026118c118885f103e04ac22580148257348497e801281f30e4c01d862b10ca21a43a487eb25fe45c471f93e3064e04aa009c0011a2e004c39980070026072c137819f039a05fc000805701f209d43cd81491ab90736137817f0396004c0e68133025218ac43487eb0e66083413a8a4d157a0102106c1cb04aa073601d87bf02fd004e009800121a235d2009c17f026608340e681cb0252004c64d8249000209bc12a824f04d254ac3068d5d264a1c2c65a426f800230ba12ac129047509260008d74841b000454d41cd807605fc099800109be2a6a0e5c1cd03964c820e6c00700021d420e5c17f000216dc0e5859702fd072e571813919f105ee0008d5c82d71c34b4895e108a2578417290b482b71184030412f800230a2089c5830081017e2c185850e0e1b0402f40b38d8e0b8c3209259124a0c3200bd36102210006059816b00020a2c089872f0d9a04bc00b80b302261cbc54b412f846e010207ec45b02b502b6275804080cf01dc1e7817b039a074c2f48e1d102624740979666805f138c0204001805e000437c8667000e00ec098402f800202b459380fd0003072c0338001005e1cec61c41df890a0102033c72f00ce072e0008b268137186c020402f8002001c5be4001800202cc0894001805e008c0e5809b00820dc40f585af1fea00046328a3303720fdc20884911986077ca74821d0bf61adc9bd80450e1a226c1d882cc813700bc01181cb082a0102012c04103d6009463284690372176c39f402f82d600ec333802f00824eac0218007041a04c2017c043005e026c12a8007049227ec50a816b0076390a12ac09b005e001c0b5803b0c56217c9a7834902d600ec5078e430491026e04d804084932d3c5ca873b1a4500be017816b0076137a017c1cb005e09d43cd8023008205260f58c6503720952017c0230226019c049862b10d21fac124804103d600bc63281b9006e052455e8b34849316bc020402584920092136d33d008100060f58a3310a60004175849084c31fb4021425f87f21024617425b8b6a00520bbc1771b950956a7480368477505c020423783d60b9423883f51e7e1a0c205415b88de056a119c59d07ad08c6315806084532ee45558d4d23b2348a103c3df1081080e90992e883ff0a8411b40bd8fee41dcb318525063a02f205ac3e7016907f6a0181b283f30af416841f7847608620e8ce250aca0b9420f848d135502e6949852927d9018605c801303a207dc03085ab115907de00992fd00261dac6908013077e00542e68007176a0e5458640b9a5fa004e36b8012804b1e7431f890c8027004c00380b9002a2f8c0128bad03ee07e42e08d4083f34edc0948c2f04b201020fbc9db004a015c61786cf008102e600a8b9f0e3a217c40f844b1a2d004e0fb80b900261be407cc54d1535004e37c8d5d0df202e40fb873314ae4edc07c81290026010ca2381eb0df230ba009c6f92756004c1ea8d92802707dc37c80b90e66295c0fc873100261d2a05cc733040602e42c181fd0df203e40ff8d9308b2187407083fe81731be410381f701721be40ff8751276d080e37c8d5c83ff07f407c86f90e66357419f8c2e83fb03e437c8015008630943988d171b2e1ab415341f996064d0454d40f981f21ccc0fb86f910b61be43998d75002a1be473f80410e62160c6cb964f2a821f6207cc35710ea00540fb873303fe1c5c37c84211aea275467385d30a861c748e2885f103e03e40c587311b2e1ab413040f98c1a005454d85cf1a2e17dc4798d5c817b1fdcae280f9045602f20fbc0b90df22eb20f7d10b057e447a0f6c3d105d244dc04b41e78baa0052012c393004a05ac63b41e58cc600c41768377037241fc846402580860e4c0b5802500ae195c6174025804a0e4c0b5805703ca19d45b281e7013630ba0f3c7171b2e0cec1a2871b0f564dac42f853d0d861ecc01284eb0d7a08c428741e5872605ac02b81e503ce2c0c02181ed1b2e1ab40038015175a350473284611a2d07b6abd84eb0049079e1c9816b1b1907961c9816b03ca36341c9805700864a8c3df837d02d61d442308c2f07aa35720f2c393000e05ac5d640f981f2096c31d41e38cee)) (q (ReplayFast.packedGroup 6 0x363423086e5134e03bc1c983bd0e5a10746ba89ef00f630bc09b851f07ca513c54d825d030a2c0c39f825f060906161a586e91bed04de10a82c280f704dc15486370fc604a412e807b1535056e0ad84670ae21cac19d415b8e56056a0c1c29902de3fac25a8e5482b7054497e801082a3067c3368000826b1cac2cf864b0bbe071c8c5916902b6067c09a801d004206143898220826b1cac4f785df0c96167c8c581c722d2056c0cf956303620544000828b0b36060c2b5847915e611240c28135075a54520c1d18b038e45a4a78820515e655840c141518e5e11b40a88af082b7177c325859f23161cac0e3916929e2558c1e2872f0292001c10d829502b63dca110c5df0c96167c8c5872b038e45a4a7895630b3606c4110801d03060614123933a8443192c4f78037023e1c3432980012b020a2c39782058a1a081410c8130836300c42f981848333462c0cc81b11d4212d4ab191068363462c0cc829d054e558c74d41998362462c7528199223612ccab1910a8333462c75281990b2506c688b81b1221612ac88d8c5b04420afa15ac2af222d08862cf8f7d0e5646649fe822120ea004a0d8d48d251a486406781b1056a2f3c15fcea50c9a413c62d81998e56167c0e381991ef90ad6a46928d243206c42ef829fa34a09f6221944d2c5906c688f80cf0cea14dc88b911b0ca20a7c7528bcf1dce06c40c5827d1bf659c48ad8fdd18a2169430a9100856302b413f412f895204ba00ac4bf00290abe2578014854f12c400a42a38a96005214fc4b900290a7625e80148533170c00a429589120052146c5bb00290a2e354801480831814020427f8c0e010213dc609008109e6305804084e713c402041f183e20102137c4ed0081098630c804083e707cc02041eb83d6010212cc589008109562c58040817f148405f4249803e0bca08cc4c702310856149821480f73bec03d4237a546175a119c44704650596218816482f31ca40bc4231a3e24b6a117c161062d085615a8294811b023423a420fa0f2083a106c007001505b60b68215041a480a10ac677057d05b60b692030b4a454a106c2f70b4a19e48a841f983f24302105c543002908061bc888483f30b9400841e983d20102076c17901d9073649285ee83971e740204001800236620a9c00102a502ee00080ba838f0004556407d800201f20e2c0010bf1067e0008da282ff0004146417b8002148a0adc0011b7505260008d4a8277000460c413180022c3a097c0010d5d04ae0008b728223000464140f9800236aa05ec00119e902ce0008c3a810700046a7405b80023612021c00117d900ee0008d24804b00045f4401380022c4a008c0011b51002e5dd800180260094021846d00260094021815b01f20f3c00582d300260094021846f08b6002c095815b01f20f3c230823110ca1ffc01d801500020af415a80b30106227c378400b81f2016c0db8013004a010c0ad83cf00de070c22d85df00221b141fe85b100161d0c031812b08c208c443287ff0076005400084c115f641d405e405b81f20094009804302b600ec02d846100021cbc39c85c8802303e40958111004a004400088b71282095c4de412b80260094021815b01f20f3c230805b0022116c237812b26c646b40d886490b421c0c1c593ad29b904ae00980250086056c07c83cf00b61184005846f243a4a4c00a8a2905ae141c1a8411180260094021815b079e00ec82740f980260094021801101f20a0c0008a0302b600ec6fa40f98e5e016a05ec03b0e2e3df42738f9280b7016c05e812b002200040208111025e31d409580bd0222000407c8d8e825f04ac05e8001008204440058b628223116400940f9802602f40ad800113aa03e205ec0250085002e012800b008502ce0098461002a00042d885c1132a236a041c99504fe42fc4e5400b80b6004c0ad8461279611bc22d86c500161c4c15e8083076610dc05983cf13c102ce009846101061c5c2fb863f016653c40ef40b38022004c0ad93cb08de116c36280830b3e0094130800b0e26118402d83b3086e09e41778861270204442d882bd007600041fe836f2b2e0fe4288830d067a04ec1d08a448107004c0ad800b057a4f2c237845b0d8a0094130805b0076118400a8011000e000404180b3041602f409792bd2b2e0fe496681f90022000419e813b032e2912097c01302b6118400582bd0f1502f611783c30b4102ce041801302b6002c15e93cb08de116c362805b004a118417c818b079e236c32485ad22b60b341b99381038e3bd4aad866504662afa041c01302b6002c9e5846f08b60094130846100f216b4a56400b802611bc01282612796016c0ad803b08c2002c041807911b60dcc33285c88107004c230948d05f202cc009846102b611bc01d801509fe0be4000820b002a009400880070cfe446c762946d25a23d042498d65257a065a005c01308c20094a46846f04c2016c17c80010e2e0ecc0058083016617dc31f8d93264e0102059c01302b600ec230801509fe00940c583cf145251b43cf40838e2e004c230846f0766167c008807928921cd2005c01308c211bc02d83b30b3e16c40ad93cb08b60094130862b10ca1ffc01d80150022000438b86e506b61cbc18a830d0bee51b41e7808300c6466426084c300b22bec82785150dfe438c7be8201066a002c80c910107da) (q (ReplayFast.packedGroup 6 0x1a82091c0b50e66458c00840ed86d61df47b2814307ee1a8416e825904f60104137824b0922431c2a740b5802207ac172824d07ea022c13981f9051e1cd2052c0f90a8e016a04fc1eb04fd01ae385827a804b1c0c0a74021878a03e200ec01d20b641ac25a8e70803b007415784ad1ced007673684bb20c1003e002872b001e1ca409b400f800a1cac0078003003a0d0c010872d078e07b2010d563000a000c007801d068601ec4f780210e12197c21688972bce2bcc2868025030e07a41f44025885a07840fb836e80430014001800f003a01ec387872b13de1a5c14b872d0e520d0c01280210e19009622b845b0aed008601b873f024652642f085e315e6143410c401d80f6001438789ef085e558c9cd4003801e01ec00e84c50dba007403d8005001e1344262919d0e5a1c3c394872b08c2269c1de946d004227bcaf3964510de009429693f71d821a54908865f085a045c834947b058a4d34347830f0005009600e84d1000a01ecaf3800f098a1c3c394872b08c20ef422b946d004227bc4378025013e196c035409f90fa55ba035c72b077a1cb4a3d9387134e27bc3688ec12422197c2168117062a18e43478003800628fa012c005003a1344834401d803a14ac002872b0e525644312401d803a077a010d18b0bca13e200ec0050e560074ac8915f086a45040a7401f94060a2c0ac401d8e520012007c00508d21cac23787290aed001603d80b5000a003c00f801d004211a423784730092013c02695610002558c003828b02922ee403581c7013e0aa415e8025014a3c3cb0e813100721f5204fc9ef013e38aa035d56113de05a42ef85ad0e064b640c68690801f003c233807b0ca6117c4f7806b0e26267a035c00f00f6117c00289ef00d604340838ce1140a00142338733014b00141f3813480d702d4007846d08ce01ec3aa857b0a5614a436e814e801f001405a807b001e111428384832b0211e45248573022627bc03587870d2a2d2c04d81df0bfe386c95b406b82260aec15b84390bfe026c0ef400f81da0004007828b098a01ec00284d313de01ac09780a5056e1a5439986d905a104fe99f800a825f000414586dd2bce001c097406b898a115c268800509a601ec4f7873f00d617cc15b86950e660f9c09f40ed8002003c14584c500f6001422b84d109a627bc0a0873f0e6617cc36e82b710ee03b20a0c07b0002003c14589ef028202942ba80b2828301ec0028001001e0a2c26281410dba57020a0c0070b3a04be0ae811704f503b61f382d2801f02d407c4005800a02d4007857f0aee11bc283807b2ac61b74b43814e801f1314234807b0dba02d40028461270e1344269807b08c232e40a781df19c217fa002c07b0a5214b434a82bd0a52037c05a8137000203b40e3918b0282167c90a8005051600940c18148800b115c06f80ed028248542cf804f2316071c03d85290a5a1a54067867513de0adc39f946d050205e40078ab308420b1400286e91372576409787e10f890506076918b038e01ec294852d0d2a037c4f78141028e11a40c3819123620adc5764147816a01ec2bb82b708de0e320a0c0ed09a217da076c07b0a5214b434a80b50282056c26980ed028d050603d85290a5a1a5405a89ef009e167c0a08147056e069a0adc52b02b64d6c0ef415b80f614a4296869501be033c05a89ef01da073c0e9814708d20adc1f08aed0509051e4f78577056e236a076c52b0a4e07fa05ac0b502b6051c076801d08de01240278193019e037c2b185270a5606240d881dd03ff166c0a741dd839e10641f083548363071c2fb82810321064e39780ed08e60004237815b016a15e41ae946d000e02f4009800b0f0a04aa076c72f032602d4a2a914100f6558c36e81b100021cc40ad80ec8363199c579928b0e8e053a0c9c07b0a0e064a0bcc1c705060f9c559859f0175051e03d81470021056e05a807b02b611bc0ab835f02f2120c618819983d6511a0bcc19300f5056e4f780b500f6056c15d82b702f211140c9d57b002105e60bc8479006e1cfc2b5850d0ade52c42fb415baac601ec3b68010816b01ec4f784d108d2131405a8aed056e21fa05ac07b08d2131436e856108ae13442b884d313de579c04a84830e62051c3b682b7006e029408a80b5038d04d609a819880f701ec0ad8193026e0cea0c9c731000e01ec00589ef036205e40a8800109a211a40ee812b03fe04a40c941dd95da274c05941b180f6001c0ad800b01da000487a812b03f202ca076c013038a51b4003846708da03b41aa80bd128e04aa0c9c1132bcd03b697e80ec812b135c0a7407b8e5201ec0ad8137012a3fda0c2cd450cda34f2079d49118a215fa04ac15b01e601ec269846109a20e4c1de8185030e360c6a68aab0b7e02520c2c72d07ca089c3bc81dd05ad04de2338a4e81e701ec079872917d503ce0ad89ef087641a42f087290aee11b4314407b80f603cc09b869b20d22f9209bc0f300f604dc233906917c504de079807b0dca056c1e2857708da41a45ef40f380f61b940ad89ef0bc217941e2828b0aee11b43148bde80f71b940ad807b0aee11b414583c51b1901ee1c986e502b6188423084d108d2119c22b83bd134e1cb420e807b0d3633ac0038bb31b3a30cc63d86e501e6114c584825116d501ee396873700f631da007c00f0c9e3ff40c98ec680f7) (ReplayFast.packedGroup 6 0x2ecc0348bad08ce030c5d38257051a0a8c31d88350ffa0052034c00101062ecc5c0806904ae0242034c001014a2ee434d88fb0bca044c2d08069176a2df4452925c80d3020c5dc8b8116fa19a45da884500da1fac6954011800201a41f280831a02030c68880c5000e2e5462a82570022345c05a8b4f054237e205ac001016a1ca469140b5851a0a8c145863b182220dc05a8d20802300040418c550e52348c008834518222d3c1a98d20818b020c000806918aa030c68882572b7e1c0406286731a2d031600080830bda001c5ca83e5233a3474adf87050e52348c34d8cc1209e2d3c6088a53029901a60348bd1018634446808a73128a1d3a061c72b000101a6000872b010600043948d0118aa344412b80c31df630441468d2305460044034834507f22d3c2b28d208187020c00083d1000e05841418a0f1eb500461518010817b0f44000406b800e08ba005c00b03d601ac1f940b7a4a62efa059c527029d02963948000813b02745d3408f90f6034a045c1eb04f5020e396800080fb00043878a1c80b73f7c89085a52239012e88e862d224100eeac884e10711008e1088282802f16fc2dc8d108027099c21e94d2800b0a348834001800a005c0004011851a215a000c0050222008c000804b0e5e00ec23380c5279e02f4095801301f2023c2a28345000200140088dc9016e19540d2404b804603149e78005009602f4095808300b60714009828d011e05da025c03b08ce0002023c62501a5010e043808a80470004236803a803346940694001808e008c09580190001008e000866f108a001c09f401985420832002c733000a02ca005c0d105f9001601d80190e62001400584610fde004432d82e5041e1a140ed400b800a0044011844e800b002c39880d50e62002c011803b000a119c9e78577017a04ac6628012800b0004002800b803200ec00882ad004100160118731000e002c05e812b014a004c150808f00764f3c33880051b9100660088731000e006401d84670086011e02580b280870cec00580012b4a04aa00cc7310031008608980ad09ae036200cc03b0042011c25180070e661fbc00c81c70bee030c064846d160205442c8807d02a60a8c06b4019804200ec02384a3033e0f84236815100320e0c88582950275006601d802108da0f8439981510076044c05c80ad008603649ad84d70032034429c86630d7a0b0c407909a81af05440729687232a035a072c03b01b302b406940218e661cc40cf80210e62011c251817b0aee035e0bf914c808f198402386b901ae1cc464740d7807614e406940d5814a02f2069c113029d034606e91f2817702b428740b9815a0ac413d8707003100ee062803a802f005c0594015852a0f1400a40b7a79e370a05ac7492d1e1bd2050c2410472075204cc249253d00fe1e9872b03161cb4394803f1d4a02d488580990aee13fc2868f250142438c05b9082814315dc27f9679021a038405040b79e4a0c043cf40b58e5210ec39591a5013609f4a46403f87a610ec01f8099016e02d474d40b787a610ec25d9105016b110c14f84a2807f1ca439583d3007e026c70040a186ce0be4249409b817215da01fc72b0e5215dc27f83d32b2245044f791f1096a3a8c28685071c4e3a7404d80a11a8a16a41ec8e4f0f52122c0da875f1c7200fc73440a18cee19ec7538dfb067203ba04dc5770a0e3a7475184810e22026c32d888b1e85026e33a843f0a420164240857709fe564434b869105520b0429687610fea15fc74a8e6901ca13741158807100a03c4919831b2a3a0e7474c4099813212d42568e9e81330ad4752406781360102025c01726a2004200bc1f9002243bc00880d306e20b9495785650d9a005c04c89cf03a211dc1398707029d005e05a801101a6012c06a8371265a0b9495785650d9a034406b8125023a005c3d08701270a02dc05089cf09ca1af429680d9017605c40a6944900ce160206cc2c704c502de2a980b70175035e1b8932d05ca4abc84786cd01ae084c3d0856d002d012e1b8932d05ca4abc3668117054a012c01b80d703ca1e84389816a81ab00440698371265a1b340f982e5016a03540f28685194903561b88565074605ac38380d70132273c0e88273029d034e05a801100da00ee003800b0026426401d406d85ca01b438486bf01aa0fd406982e50e121aecb4895d5231e0d640f8823681ab01b41f5832303bd034e285844e81a30d4c00840c783d60102062c023016502be0f583f28117022c13d402383d6008a022c037088e0362011c0450116031c06880d301aa008c04f87330c4501160628733026a00440dc8123008a1c2c12a83f307ee00dc19981ac808b04dc09181b9016a010413d863f0c8e02b410e821b29d20114057875b006e524408a879b11362acc0e341378e0e1c240c7827a826b098404f82730021031605a8093025e0314139809f04f614e41b6412fa3ca0fdc1fa87092499031605a8093024606e406294e90eb618f401b83f700c25a1c1b040c5825e1cd4062927d013d031609781350212042c06580b5012604dc06292aa826f03141fa413581c60bf411e81318e460102097c26b04ed048e12c804704f503b6a8681eb022609ec0dc9165008e1d3205ac1eb016a1ccc01180ed025e087410f8275024601840ef9504825f02d439980230146048c030804104b2)))) (q (q (ReplayFast.packedGroup 6 0x16c009822503ca4a02038c1cf0a7a0314061804702f6029403886e7132101c629e8a9f15121b9c297403987f2027c09787050e06073c29e80c302f6029404784c901b2053c01c810900e205341f88c38829b45bc70d851e82130fe410281090eea0fc2038c12f0e0601040a7853d011e01d41fc8705008e032c29785470dda1a6c6738c2f005e0fc40f8855f1d7900e60e7853d013e03140978703011e132406c80410302053c222807500e2010c1fc8705014a030c023817b1a8a35ec619852f1b420fc405781f30dda08543a38dd105ce00e40a040d9814a030c0bd80b301b2441c88d911d0cee1b9c6d040d9839e14f404f80c52aba02940bd80c3016604bc382804701b20424318904520a23e842d381e282130fe41028d7b07e245bc28f40d9a09e26443188a90816703449a3409f82f6523404f84b70956442a04fc17b291a441c256911a8133053c04f87070e161ae404c4083967a024a028c19f01b1011e0bd812f01861c0c023819924fa0664107814f008208e43f481b12c7e0032023c12f0e06073c061817b014a011c02880c50216020c2ac927d0a0e053a041c9a7077a32e443d814e80a30034085807e808f04bc02880c30e0606ec03b85a10106011c0978703019605ec0598c2f186611fc33691508167469494c814e8107014460d407fab224504059857e80a3030c0e7812f0e0a014403f817b07e60fc48b782d3020607ac0a6407f828e067c0f2859502ca0674358814c80a304bc38081cf018604240288147033e07942ca96a101050146084812f0e0a073c0bd80a500a20fc41f9916f04720b3c078807e821304bc38081cf02f602940fc840d059d014611081cf018605ec052822703ce03c408481f724be49f4028816d13821292028c1b900a20622113c12f0e020b3c4498bfc8443030c0cc820f014a076c93e812f05ae040c4578703008103560498c850eb5032e82b812e807f00fc2c6404784b60a3468840219102011c003826d044e011c0838221018600d4067849f0192032c31281cb01a608c406a80211b2630cc613866d0a5d05b66198c1b02da42f2118d2fd2729089e03983aa808f4b5c11380cf01965744945800d0186141c0234227819e00d424f80c880db01b400a42218216040c0678035093e0034064c1692735031606280c88107020cb4b403b810600ea079c08301e5007e041801e807f020ca294001807e0002076c08301d90866a3f8000829b020c0a6421581060992109c08306c9029e04180a6841f020ca84420d81061a020ecc08303b1068e04181a2805b020c016420b81061382102c5f5000107fe04183848353000404181a883f7020c10a41678106059a0cdc0830335070604181c0833b020c0ce41ab810606aa0fcc0830aa107de0418dae83eb020c28241ed8106195a0f4c08311c9079e0418c2c83cb020c62841e181060c220eec0831405076e041919080bb020c02e41d5810649220acc08302b1074e041913683a339f400041cfa0d200020e3c083159d07160418d468373020c82a41b1810655520d6cf61000106960418fee833f020ca484199810652120c9c08327e1063e7608000831b020c98f418381064ae20bfc08323e905ee8ce800082f317b400041778bd600020b8c721000105ae388800082d31c3c000415b8bc200020a9c08318bd05460418c548293020c20d41478106105a0a1c08318d505060418366827f020c20e413b81060a1a09ac083050504c60418a4c825f1c9c000412d810631c2095c083178d04960418c808247020c63b411d810631ea08ac08318e50446392800081f3179400040f18106312a008c01115b903a61f2800081cb00444ff40e181062b9a040c4090101008e041802281b3020c94a40d783d604c206ad2e904d9031600081f50bca0312064c0010e52020c00085ed205256fc03b91e10e0258fc3fc844301c2033c06f82d704620d9c33994a924ee333420c40c580ee23b4b1f80cf01be08c205ac04104f614c4af14091800e0aca005d68703d6002c235408f8002467439384d90e0607ec3fc814e80db0a8ca4d40398c7a0b841f8402981be033c070852b011d006690c8018802b00043948007002a009c0418c2701da35fa013c015007234445d38597004e04a40368c271afe00a40cc406d9522271c6138d7f03d6086c09780b9055a1d6201cc015174e360c6ba828b0cd635fc1508b6108ea4f0c6134015974e2be400a90990021005657c803901060a0c00a4039800234dc0fa83e51af60a54a468e00802b020c0008015159e01b404880b5025a00e469b8d7b138e4ec43e78783034205bc5ee944d093100e604880390546082c6a68cf3128a2fac062846d1b2d0316000866713ea126205acaab1542513454d828b1be902460488a81051a2a42048c299016901b60418acf002a19d4a46806d012203a414a80b583ce34da048c083159e19d4a468dee80db01b433a80e9052a353469b82a3007318ec01c883280db01b455583c520c101b6000904520c20f146a68d8307a225145f540158002020c5ce8069002a28b403685e10e562e9c14185bf2be101b60008083002a01b4395828280db00040528bb900da147400a8a2d00d2094c39585771be101b60528bb900da0a2c2368bac80db0054516806904a637d2034c0831701005600081f5010602945c08b9d1772) (q (ReplayFast.packedGroup 6 0x4d6c02582d5021a21ec13c4009800600140238179007a009c0258008807b00ec002804701f205e4001816900fa00f434a86970cb622240a58188807b000c002804726b605e401f8cbf00b500ee0028003008e06d40d7817702f24d6c025821b007a32fc01d800900b7469413f403d80060014023803d02d203e40bc811f02421c34329814a807b0014001804702ee05e4025803d00b6062401882c30d1a002202dc00501f205e406e88810585011e02380028097001400181b7008f5144aae8181008100fe8d2803302421d4c13c40278946129401980df0311009625280cf01be06fa00ac0a50049000e001944d007e4b5c56f8027002a23a2013c0030ce6513496b8adf0e0e00fc05280c300e601fc061800501f2000c01f92fd014a001c7018e75004d00fe001944d000a4b5c5e4402588da004200ac2c3019a2f3a001c03f004a000c0238d408007030c01f8025052a00540018005014a012c02d82a31c06132c885405b808e365a025c3c51fed011e3368e06807f0094002800702f200fc5168b9d175a2dd40b78fdd0d3602945dc403f800a05e4012803f153602940588aaa807f00140ad803f000a056c4a791d917a100960018005000e00940bc815b1a8a347455091d9176500960128003018600146c68015154203e468e8557014a3682012c0250006030c5f28d45002a09740038bb3031600140b789450be23e846198b0901c2072a012c153000600142d88025023a048c098817901f219b4b218150804b253c0954003800e0094002800302b600fc4a78bd123b22dd201fc0050b62001c68080398ace2e72012c03f0006009401c853d000e00140bc8a2d02b602945408a731cd6283c553865b0176135405481e105ad00e601c8004807f000c002800701860294012817902b600bc01cc4d11c0500be11483ef0a8e2e2466991d919b1000e06180a5000600462bb806d1c05000e0b480a5018600143f78003002203e401780a92526032401c94a901fa167c0fe81d927a900e60088003018600bc00280f9007100be00280f9014a11bc017807905ae03c40a081830656407a017c46f000a03e405280cd0b3e03ec014c1ff05ad00460618003002214f40148007014a1fbc00285f1005e1d7491480c9007e011c02582d7038601cc10d816901564a7c1bd921110b20862025c1e701e207fc8dd813d0e89011e05282cf05a604140a0403f857629ac34a402f814a00140e4827104d20b5c078925f05a500a6a5495d1029611146be808d1a1a1fb48b2802f115d004600180a5018605a470195910d1a00448a0887506b2540c43d80988023029470180c30d1a0044ac880030fde00a407182ad043230d2014c10705ad004608681408007009405280c3000e00a401f8003008e00445888125177205cc6a64047818602940128e030416011c0918ded04ae2c0a023c28b1c0d000e701820b000a03e4023804b03ba000a025c28b038e413a023c00501f2082c0ac80038006413a01fc0050546365c01f80f9026a056482784ad0976411473493fd252500fe1518011000a16c40038b1117722dc415088268053011c05280c300b600fc701809b0192012c0d980292cf204042bf404b8186012a01fc0c3000a03e409a802502d20294151803f02b22554827928d095a411202dc04702d2001c02d853d007e02b41bd868680b7011c0618e03186a012e052816912aa1fb42bf4047814a030c0f6803f1c061a340f686d101e6026c0c792110e0e19741f995910fde01fc0f980cf039900fe01280a51ce900e60528005000e059c7d79352804b030c00a80c3000a056c0bc8d11000e009404e8a90804b001c5d380050b624e9a009c25d02a1001601c8005025e1c0c0e780c30026380c023817b014a134c0129141030e2acc061803f244a053a01fc4c501862a840a785270a0e05349c38311007d00960098e03025e1c0c05280c301be0ef428384d7004a04ba01cc0390b1e00140e780c30026380c02380a5000e01dc3bc81d70142200c1de850d043a52ca01cc0131c06032c0bd80a50096446c032803900b5019603d8d00809700140978703039e030c0098e03008e05ec052804b1a021184af3807b077a32e495084d3209e447ca1087790411012e09787050186004c7018047019605ec05280391a22019468e804b223e14ac1488c1080cb18b4827805b9a3a012e691869b1a2d00e6002812f0e06073c06180131c06032c05284612bce12741de8cb914924a8400781ee800b073c01c817b023a00e40a982950186004c701803902a605ec7668005002900e601c819f0026380c0f281ac8073004c701817b1d9a011c01c869f29420a9ca4b40398026380c08680a5025e030c381807e8027073c29e80470196029404f80c3018a00e4009804b1522016c03281430d3604b2032c047039e027c29e80c50072029406580c30026012c548805b00ca2f646978d730dda0fea032c0a50d36360a02dc0651321012e05281cf0a7a00e4009805b008e05ec297905303ca4a040388dfb0cf2012c8284071828e07ecb0b405b839e14f404f80c52aba02940bd80c30166029c01c804721fe410c87e91011fa2440c0ca86e71519004e01c809f014a030c0e7853d018a011c0bd8da100b6004c05380b322021b9c881405b8bb249b410a9042802702940bd809f039e36846a2803900e2) (ReplayFast.packedGroup 6 0x8c230845708ce06f49f4810b038a01740ef40238002013c0038023235a06f400881df038a0032011c001037a0844816401582d24b7a008c001022200040748169018604d40e98199041e004405280150da6008c2d081a90b0a028c054873f00be0adcab34023802a001c06181350022085c0ab8145004a008c243820c8047009400a8169018604d40a2815700460044a26800703a6000c01a845b15da1b244844025818604d400a82170332074c369820f0022029436f8026802b0044a2680070186000c0288015004a3ed46664027800205a40af8692804b004400180c300a2005409a81d325060664107849b027622bc11f821f01460dbc012802709ee018402080370e16123a013c0c3041e066409a8011093622bc09d823f04fd00960b480c30022001c0cc8003014a00d401987a506f6110c0d19434802b030c1078135015200540ec8874802b001c0278f8f1f6a030c0e9816902c60204b1294988023030c0088009033249f4136802303bd004606180a50012083c0ed8011002a05445398d23169e34041a285bf1bfd0056061800900064a0c0038011014a083c0ed8015004a286c5408aab0b660302012c5cb004a00e42e591d902de2ee4a318b18804b2dd48ec8bd4802b0024003813100d247640a94011814a030c004824f1a22001c08a8ba716c2360c71f87e5282a2a42004c0e900010016061813527fa46b40d54003817a000606180050002571c0014005800200140088009036e070c0e48003057a0ff410d9377230a084cb3840098012000c002817902b6133c2e382bd219e07a49c24011800a001c008817902b608ba008c005000200240db8003057a45f41fe937707d602d2004c003000e006ca2680968003000c002800902f2004403180008023000c002800902f200040088009000a05e4001816b01f206dc037802502fe0dc41dd82c7002a4a7a012c005001205e400881b700de000c0b580a5016600942989687232a4cbc07c83b926ee0dc436282c72a8e582c155850f008e00f2012c00502f2000c0b580a52d0e4654701932f01a2062c071927f2bc605f412295f507720dd4012806f0716111426b402580060e4c7538e691d32393c72f851901ee0c9c1164011800600140048179004a00040048005036e000c0b580a504ce03e40bc92fd004e0ae407786e10a6600a41b88581002100a60028009000602940db802705721b8429980df0382053a013c00302d6029416793850f020ed48c7805701be0752012c003000a00240bc80250002000c0b58005001206dc16393850f020ed402b832d034a0102012c0a5000a00240bc8015004a3a9c87281b7038607247ef8f7f20a2043c07a9123291a000c7ef91210726443421980bf02a60d040c24025802a00140048179000605ac1c980251d460b3474a8525063a009c0da83ad075e39a46cf8e9901ea08ac029842301b61f7c2014027800a002407c81790316393c11a8055063a14940018393291a11d474d85a902ea1ddc65d80e71c4e14343b94025802a000c0b58005001203e40bc806f004e00a4022803b05f202140048073000a070c03781b7000605ac0528179008e0094025804d1c0615dcac895a910520aac0e087ad0d8a1d5a026c04d0a7a0164111811b21c612b486c4059808e000c0b5818d1d5a0ee429d84ef0d89013602a80591fa5012e00193852c9e1ae2023c00302d638bc1dd8aff07690116013803d861a00a60428009000a072403781b70e8600a41678009000a07240e1806f036e000c15c821b007a0694a8d8bfc807b1e6c0414029800605ac014829311260b6c1b8879b008900a6001816b270a1e041da80572ac9009e0048015004e0c54044800500de06dc001816b01f200a401e889305ea27841c5403d800605ac00280f902f200ee1b8929e804f0024002801501f2009c014d60b0009009e00a800900de000c0b5800501f205e405583b308921a1402b8c34802b000c0b58005001203e40bc80012a8e0b3c0db806f03860ae433983b909420744309820703e60692004c009000a056c0038015063e07a4117401580060014004815b000e00544e195f500d623040c981eb038100560018009000a13540038015041e009c1ba8371056613ea013c00302d60a2200ac0270006001400484d502b60054333816b000e00ec01e8b450052111402384650d8a0eec38683b9052e42ec35b838b04020522023c47d009a076416b403d801200140ad806a805300ec013800500121354052815b000e2d1401e819922d2011c2268028808f001400484d11c0602941f7403d8c4a053a01dc003000a00240b580a502b6005433380071f6a541408b8ccd017203aa013c003000a00240b580a502b60054333800701ba037c370802706ea03ac93b83b9048608f4209812702c225dc10e850b0535009e004800509aa0b5c002800902b6000c0b581550122001c01387a503b208ba013c0df0129002600a86670012009a00ac005007a17c400a803a807b00ec01e803fa5fa2a9a01ec03b007a001c01f92fd176900fe002815b23b24bf4690403d80764bf46a4403b80763502009d405002500ee01d800502b6001c54d8d1723b22eb201dc003000e276c04b4027800a17c4001800703be021c04b40098006001c9978096800702940018005008e05e40bb80092b224f9c8a0868d0076))) (q (ReplayFast.packedGroup 5 0x2e5068003800e000c007800d002a1f5c3f380c3000204cc0c58a0f02a2027400991eb07f2002a00ac001001a003c0998bd11a02062c50791dd18220fe4061800b8316002a007c00f001a030c00083f90252062c5078b7d031600640cc927d01ad003e061818b0036003c1c99283002200345d3801700a2066c5dc80691c1600547f3816f1739005e0008027002e2e2a00dc00d0002062c5078129003308ec5be400f80062dd2006c00d000e003c5da400b800202bc385800b018d005637486e70069003e003800d16fa000400786cd000e000c006818b002a0d341ac81f503da43bc385870906f25a44426892503e2019c5d3857d005e376200ac263001d004e0008c10801f003c0038001001a2e5400680c3174e172c58c8069068a20848e6400f8cb20036000800d001e000c5e8400f8f1a00340018bd4801b003400785b90b96030c69b400f801a000468080c3002d0036000800d1a0200041c087cf104a1e0c0b781a10026030c688400d8aba0e02002c0e50003030c0008c27004a000c0048aa3000228fc60d85bf016e3792000c00108ae11a40038009004a0014014826d002a00340074015822600cc000845708d2010c31e870d004a09b40038009018603b48168136801f030c01989c3041a05749c6830d01250036000800500ea00a42348461004a00c4015893915da04649778314800b0014000845708d200240128003000e030c01984d9001a0794053927902261684016863d086e045c0ef400d8002115c23480070012030c0129423010218e4816826c800b000422b8469001200940118003154611840618033014a0ef44d3918b001e04fc0cb8a3f2846020431c882b22be4e342d08117034d000600480050032462c002802900124ff418a801b0002000c0128aa3018600cc0528bcf00920334067819f2d0e00842179159002a05b400e800d08be4bf4178882a803b009422d850f0bfe18e2006c025001200145e78021003601242178003033e00a49fe8315000e030c23c868b08920352002c003004a00245518005000e030c01980a5001a513401b80390032007401d8191032e03fc97a82330406007c908860f039500ee0038025022609b451f868b25ea022a01cc019006e029406187ef004a00340048005006600749cd85d1038d00de05280c3006d003601280c3014a003401bd5910aee450428380d2800b030c0528025002200240b38005001900d612e84292639009e2e5809c804709b422b8011004e008c25380c30331008e013859d0046040c02e81df04f614c4061927c80030b24000403382e20002014c2cb0001009e0de8000804b044400040238002) (q (ReplayFast.packedGroup 1 0xc516800500162a6c548800114e6165c0948a8128ba2a84008823b147d002e0018aaa800b000c003800b000228b40b080050272030c09a81c71ba5) (ReplayFast.packedGroup 0 0xa50012000c01f80c3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37067 : (runProg 6 (evenMask 217) (s37067,get4 s37067 0) p37067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h82 h84 h98 h107 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s37067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,(R Z7292 u116 116),(R u1 Z3 1)⟩,⟨Z653,(R Z4742 u107 107),Z653,Z653⟩,⟨(R (R Z1577 u29 29) u63 63),(R (R Z5533 u29 29) u107 107),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2339,(R u61 (R Z6543 u28 28) 61),Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3986,(R (R Z7527 u28 28) u82 82),(R u7 (R u1 Z206 1) 7)⟩,⟨Z806,(R (R (R Z4875 u63 63) u107 107) u127 127),Z806,Z806⟩,⟨Z1765,(R (R Z5651 u63 63) u127 127),Z1765,Z1765⟩,⟨(R (R Z2637 u49 49) u59 59),(R Z6802 u82 82),(R (R Z2637 u49 49) u59 59),(R (R Z2637 u49 49) u59 59)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4316 u29 29),(R (R Z7739 u28 28) u116 116),(R u71 Z364 71)⟩,⟨Z1088,Z5045,Z1088,Z1088⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z6969 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z540,Z4578,Z540,Z540⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5351 u63 63) u127 127),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2082,Z5850,Z2082,Z2082⟩,⟨Z3434,(R Z7143 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3710,Z7383,(R u65 Z23 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z4790 u107 107),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1606,(R (R Z5564 u29 29) u45 45),Z1606,Z1606⟩,⟨(R (R Z2450 u107 107) u127 127),Z6718,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4047 u63 63) u127 127),Z7601,Z289⟩,⟨Z882,(R (R Z4897 u63 63) u127 127),Z882,Z882⟩,⟨Z1814,(R (R Z5676 u53 53) u107 107),Z1814,Z1814⟩,⟨Z2671,(R Z6844 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4391 u29 29) u45 45),(R Z7767 u28 28),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),(R (R Z5227 u29 29) u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),(R (R (R Z5785 u53 53) u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z3104 128),(R Z6997 u28 28),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1373,(R Z5394 u45 45),Z1373,Z1373⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5867 u63 63) u127 127),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3495,(R Z7192 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,Z7441,(R u1 Z41 1)⟩,⟨(R u71 Z742 71),(R Z4830 u45 45),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1680 u34 34) u41 41) u49 49),Z5592,(R (R (R Z1680 u34 34) u41 41) u49 49),(R (R (R Z1680 u34 34) u41 41) u49 49)⟩,⟨Z2487,Z6744,Z2487,Z2487⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4118 u63 63) u127 127),Z7636,(R u7 Z314 7)⟩,⟨Z961,(R (R Z4951 u63 63) u127 127),Z961,Z961⟩,⟨(R Z1842 u34 34),Z5700,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R Z2771 u125 125),(R Z6876 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z470,Z4448,Z7818,Z470⟩,⟨Z1191,(R Z5264 u53 53),Z1191,Z1191⟩,⟨Z2035,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2035,Z2035⟩,⟨Z3325,(R Z7032 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z586,Z4666,Z586,Z586⟩,⟨Z1421,(R Z5435 u45 45),Z1421,Z1421⟩,⟨Z2250,(R (R u61 Z6047 61) u82 82),Z2250,Z2250⟩,⟨Z3547,Z7224,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R Z7472 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z779,Z4857,Z779,Z779⟩,⟨(R u98 Z1749 98),(R Z5625 u45 45),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u121 Z2550 121),Z6774,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4259 u29 29),(R Z7694 u28 28),(R u71 Z332 71)⟩,⟨Z1054,(R (R Z5020 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1898,Z5736,Z1898,Z1898⟩,⟨(R Z2876 u127 127),(R Z6915 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z489,(R (R Z4511 u63 63) u127 127),(R Z7844 u116 116),Z489⟩,⟨(R u84 Z1225 84),(R (R Z5297 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2062,(R Z5829 u45 45),Z2062,Z2062⟩,⟨Z3382,Z7079,Z3382,Z3382⟩⟩,⟨⟨Z626,(R (R Z4706 u63 63) u127 127),Z626,Z626⟩,⟨(R u84 Z1437 84),Z5496,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2282,(R u61 Z6207 61),Z2282,Z2282⟩,⟨Z3613,Z7258,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3668,Z7329,(R u1 Z7 1)⟩,⟨(R (R Z675 u30 30) u46 46),Z4748,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1581,(R (R (R Z5541 u29 29) u63 63) u127 127),Z1581,Z1581⟩,⟨(R (R Z2346 u110 110) u125 125),(R u61 Z6583 61),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4002,(R Z7548 u82 82),(R u71 (R u65 Z232 65) 71)⟩,⟨Z810,Z4884,Z810,Z810⟩,⟨Z1773,(R Z5659 u53 53),Z1773,Z1773⟩,⟨Z2656,Z6813,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z368 71),(R Z4334 u107 107),(R Z7751 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5050 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1954,Z5769,Z1954,Z1954⟩,⟨(R u121 Z2962 121),Z6975,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4587 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R Z5372 u63 63) u127 127),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z5854,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3443,(R Z7156 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R Z7406 u82 82),(R u65 Z27 65)⟩,⟨(R u7 Z713 7),Z4796,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5573 u29 29) u53 53),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2454,Z6725,Z2454,Z2454⟩⟩,⟨⟨Z293,(R Z4066 u29 29),Z7614,Z293⟩,⟨Z917,Z4901,Z917,Z917⟩,⟨Z1818,(R (R Z5683 u45 45) u53 53),Z1818,Z1818⟩,⟨Z2678,Z6851,Z2678,Z2678⟩⟩,⟨⟨Z440,(R Z4402 u29 29),Z7778,Z440⟩,⟨(R u71 Z1158 71),Z5237,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R (R (R Z5792 u45 45) u53 53) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7016,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z573,(R (R Z4635 u45 45) u53 53),Z573,Z573⟩,⟨Z1377,Z5403,Z1377,Z1377⟩,⟨Z2207,(R (R (R Z5871 u53 53) u63 63) u127 127),Z2207,Z2207⟩,⟨Z3505,(R Z7200 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3789,(R Z7448 u28 28),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u71 Z749 71),(R Z4834 u53 53),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5607 u63 63) u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u128 Z2497 128),Z6751,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4206,(R Z7648 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1004 84),Z4986,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u98 Z1848 98),(R (R (R Z5704 u53 53) u63 63) u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2850 u63 63),(R Z6881 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z477,(R (R Z4467 u63 63) u127 127),Z7823,Z477⟩,⟨(R Z1205 u20 20),(R Z5273 u53 53),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2045,(R (R (R (R Z5813 u53 53) u63 63) u107 107) u127 127),Z2045,Z2045⟩,⟨Z3335,Z7040,Z3335,Z3335⟩⟩,⟨⟨Z590,Z4674,Z590,Z590⟩,⟨(R u84 Z1425 84),(R (R Z5453 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2254,(R u61 Z6083 61),Z2254,Z2254⟩,⟨Z3564,Z7231,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,Z7480,(R Z164 u20 20)⟩,⟨Z785,Z4862,Z785,Z785⟩,⟨(R u98 Z1753 98),(R (R (R Z5631 u45 45) u63 63) u127 127),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R (R (R Z2581 u34 34) u49 49) u54 54) u58 58),(R Z6783 u28 28),(R (R (R (R Z2581 u34 34) u49 49) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4278 u107 107),Z7701,(R u7 Z336 7)⟩,⟨Z1062,(R (R (R Z5028 u63 63) u107 107) u127 127),Z1062,Z1062⟩,⟨Z1903,(R Z5743 u53 53),Z1903,Z1903⟩,⟨Z2885,Z6927,Z2885,Z2885⟩⟩,⟨⟨Z493,Z4531,(R Z7852 u116 116),Z493⟩,⟨(R u121 Z1265 121),Z5305,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2069,(R (R (R (R Z5834 u45 45) u53 53) u63 63) u127 127),Z2069,Z2069⟩,⟨Z3388,Z7104,Z3388,Z3388⟩⟩,⟨⟨Z632,(R Z4716 u53 53),Z632,Z632⟩,⟨Z1484,Z5506,Z1484,Z1484⟩,⟨Z2286,(R u61 Z6299 61),Z2286,Z2286⟩,⟨Z3618,Z7273,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,Z7348,(R u1 Z15 1)⟩,⟨Z679,Z4772,Z679,Z679⟩,⟨Z1590,(R (R (R Z5550 u29 29) u63 63) u127 127),Z1590,Z1590⟩,⟨Z2408,(R u61 Z6659 61),Z2408,Z2408⟩⟩,⟨⟨Z268,(R Z4019 u45 45),(R (R Z7562 u82 82) u116 116),Z268⟩,⟨(R u1 Z823 1),(R (R Z4888 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,Z5665,Z1788,Z1788⟩,⟨(R Z2660 u116 116),Z6818,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4366 u63 63) u127 127),(R (R Z7757 u28 28) u116 116),(R u1 Z392 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5055 u63 63) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1977,(R (R Z5773 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u121 Z3048 121),Z6979,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z550,(R Z4598 u107 107),Z550,Z550⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z5379,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R (R (R (R Z2157 u34 34) u41 41) u46 46) u58 58),(R Z5858 u53 53),(R (R (R (R Z2157 u34 34) u41 41) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u41 41) u46 46) u58 58)⟩,⟨Z3454,Z7167,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,Z7416,(R u65 Z31 65)⟩,⟨(R u7 Z720 7),Z4803,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R (R Z5577 u29 29) u53 53),Z1640,Z1640⟩,⟨Z2472,Z6730,Z2472,Z2472⟩⟩,⟨⟨Z297,(R Z4091 u45 45),(R Z7621 u116 116),Z297⟩,⟨(R Z942 u20 20),Z4925,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1826,Z5691,Z1826,Z1826⟩,⟨Z2757,Z6864,Z2757,Z2757⟩⟩,⟨⟨Z454,(R (R (R Z4417 u29 29) u63 63) u127 127),Z7783,Z454⟩,⟨(R u71 Z1167 71),Z5241,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R (R Z5798 u53 53) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 (R u126 Z3305 126) 128),(R Z7020 u116 116),(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨Z577,(R (R (R Z4645 u45 45) u63 63) u127 127),Z577,Z577⟩,⟨Z1385,Z5410,Z1385,Z1385⟩,⟨Z2242,(R u61 (R Z5991 u28 28) 61),Z2242,Z2242⟩,⟨Z3522,(R Z7204 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R Z7452 u28 28),Z88⟩,⟨Z764,Z4839,Z764,Z764⟩,⟨(R u65 Z1703 65),(R Z5613 u53 53),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u110 110),Z6757,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u71 Z324 71),Z4227,Z7668,(R u71 Z324 71)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z4999,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R u98 Z1855 98),(R Z5713 u53 53),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2857,(R Z6903 u82 82),Z2857,Z2857⟩⟩,⟨⟨Z481,(R Z4483 u45 45),(R Z7828 u116 116),Z481⟩,⟨Z1212,(R Z5278 u107 107),Z1212,Z1212⟩,⟨Z2053,(R (R Z5819 u45 45) u53 53),Z2053,Z2053⟩,⟨Z3352,Z7050,Z3352,Z3352⟩⟩,⟨⟨Z595,Z4683,Z595,Z595⟩,⟨(R u84 Z1429 84),(R (R Z5472 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2258,(R u61 Z6103 61),Z2258,Z2258⟩,⟨Z3570,(R Z7248 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3881,Z7485,(R u84 Z183 84)⟩,⟨Z795,Z4866,Z795,Z795⟩,⟨(R u98 Z1757 98),Z5635,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z6788,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),Z4303,(R Z7721 u116 116),(R u7 Z340 7)⟩,⟨Z1072,Z5036,Z1072,Z1072⟩,⟨Z1911,Z5750,Z1911,Z1911⟩,⟨(R (R Z2900 u54 54) u64 64),Z6940,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z514,(R Z4558 u45 45),Z514,Z514⟩,⟨(R u121 Z1274 121),(R (R Z5311 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2073,(R Z5839 u53 53),Z2073,Z2073⟩,⟨Z3418,(R Z7126 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z641,(R (R Z4726 u63 63) u127 127),Z641,Z641⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5512 u29 29) u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2290 u107 107),(R u61 Z6331 61),(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3642,Z7277,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R (R Z7360 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R Z700 u110 110),Z4782,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1602 u127 127),(R (R Z5557 u29 29) u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2429,Z6714,Z2429,Z2429⟩⟩,⟨⟨Z285,(R Z4034 u53 53),(R Z7594 u28 28),Z285⟩,⟨(R u65 Z854 65),Z4892,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z5670,Z1794,Z1794⟩,⟨(R Z2664 u116 116),(R Z6839 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4382 u29 29),(R Z7763 u28 28),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R (R Z5207 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z5779 u53 53),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z6988,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z557,(R Z4610 u107 107),Z557,Z557⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5384 u107 107),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R Z5862 u63 63) u127 127),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,⟨Z3471,Z7175,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7424 u28 28),(R u1 Z36 1)⟩,⟨(R u71 Z733 71),(R Z4816 u29 29),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u128 Z1650 128),(R (R (R Z5585 u29 29) u63 63) u127 127),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R Z2479 u64 64),(R Z6738 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4102,(R Z7628 u116 116),(R u7 Z306 7)⟩,⟨(R u84 Z948 84),(R (R Z4936 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1836,Z5695,Z1836,Z1836⟩,⟨(R (R Z2766 u118 118) u125 125),Z6869,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z459,Z4422,Z7791,Z459⟩,⟨(R u71 Z1174 71),(R Z5249 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5802 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R Z7025 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z582,Z4650,Z582,Z582⟩,⟨Z1390,(R (R Z5416 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2246,(R (R u61 Z6023 61) u116 116),Z2246,Z2246⟩,⟨Z3533,(R Z7217 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R Z7459 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z775,(R Z4845 u53 53),Z775,Z775⟩,⟨(R u98 Z1741 98),(R Z5619 u107 107),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u121 Z2542 121),(R Z6762 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4243,(R Z7690 u28 28),(R u71 Z328 71)⟩,⟨Z1023,Z5015,Z1023,Z1023⟩,⟨(R Z1869 u116 116),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2872 u127 127),(R Z6907 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z485,Z4502,Z7834,Z485⟩,⟨(R u84 Z1220 84),(R (R Z5288 u45 45) u53 53),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2057,(R Z5825 u45 45),Z2057,Z2057⟩,⟨Z3372,Z7069,Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R Z4691 u63 63) u127 127),Z599,Z599⟩,⟨Z1433,Z5488,Z1433,Z1433⟩,⟨Z2262,(R u61 Z6151 61),Z2262,Z2262⟩,⟨Z3579,(R Z7253 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z189,Z3935,(R Z7508 u82 82),Z189⟩,⟨Z799,(R Z4871 u107 107),Z799,Z799⟩,⟨(R u98 Z1761 98),(R Z5643 u53 53),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2620,Z6792,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4311 u63 63) u127 127),(R Z7734 u28 28),(R u7 Z344 7)⟩,⟨Z1076,(R (R Z5041 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1921,(R Z5755 u107 107),Z1921,Z1921⟩,⟨(R u128 Z2913 128),(R Z6955 u82 82),(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z520,Z4567,Z520,Z520⟩,⟨(R u121 Z1280 121),(R (R Z5336 u29 29) u53 53),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z5844,Z2078,Z2078⟩,⟨Z3427,(R Z7133 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z649,(R (R Z4731 u63 63) u127 127),Z649,Z649⟩,⟨Z1553,(R Z5522 u29 29),Z1553,Z1553⟩,⟨Z2294,(R (R u61 (R Z6363 u28 28) 61) u82 82),Z2294,Z2294⟩,⟨Z3649,Z7287,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,(R Z7297 u28 28),(R u1 Z4 1)⟩,⟨Z654,Z4745,Z654,Z654⟩,⟨(R Z1578 u63 63),(R Z5537 u29 29),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),(R u61 (R Z6551 u28 28) 61),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3990,(R (R (R Z7529 u28 28) u82 82) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z807,(R Z4880 u45 45),Z807,Z807⟩,⟨Z1767,(R (R Z5652 u63 63) u127 127),Z1767,Z1767⟩,⟨Z2651,(R Z6808 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z365 71),Z4318,(R Z7740 u28 28),(R u71 Z365 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5046 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R Z5764 u45 45) u53 53),(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6971,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z541 u107 107),Z4579,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5354 u107 107),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u121 Z2115 121),(R (R Z5851 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3437,Z7153,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3712,(R Z7386 u116 116),(R u65 Z24 65)⟩,⟨Z705,Z4792,Z705,Z705⟩,⟨Z1614,(R (R (R (R Z5565 u29 29) u45 45) u63 63) u127 127),Z1614,Z1614⟩,⟨(R Z2451 u127 127),Z6719,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z290,Z4055,(R Z7603 u116 116),Z290⟩,⟨Z884,(R Z4898 u53 53),Z884,Z884⟩,⟨(R Z1815 u107 107),(R Z5677 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2672,(R Z6845 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4392 u29 29) u45 45),(R (R Z7768 u28 28) u116 116),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R (R Z5231 u29 29) u53 53),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R (R Z5787 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3107,(R Z6998 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R Z570 u28 28),(R Z4626 u45 45),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1374,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1374,Z1374⟩,⟨Z2194,(R (R Z5868 u63 63) u127 127),Z2194,Z2194⟩,⟨Z3498,Z7195,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R Z7444 u28 28),(R u1 Z43 1)⟩,⟨(R u71 Z745 71),Z4831,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5594 u53 53),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u128 Z2488 128),Z6745,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4119 u63 63) u127 127),Z7639,(R u7 Z316 7)⟩,⟨Z969,(R (R Z4975 u29 29) u53 53),Z969,Z969⟩,⟨(R Z1844 u34 34),(R (R Z5701 u63 63) u127 127),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2825,Z6878,Z2825,Z2825⟩⟩,⟨⟨Z472,Z4450,Z7819,Z472⟩,⟨Z1196,(R (R Z5267 u63 63) u127 127),Z1196,Z1196⟩,⟨Z2041,(R (R Z5807 u53 53) u107 107),Z2041,Z2041⟩,⟨Z3326,(R Z7034 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z587,(R (R Z4670 u63 63) u127 127),Z587,Z587⟩,⟨(R u84 Z1422 84),Z5436,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2251,(R u61 Z6059 61),Z2251,Z2251⟩,⟨Z3550,(R Z7225 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7475,Z141⟩,⟨Z780,(R (R Z4858 u63 63) u127 127),Z780,Z780⟩,⟨(R u98 Z1750 98),(R Z5626 u45 45),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u121 Z2551 121),Z6780,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4267,(R (R Z7695 u28 28) u116 116),(R u71 Z333 71)⟩,⟨Z1056,(R Z5023 u107 107),Z1056,Z1056⟩,⟨Z1899,(R (R Z5737 u63 63) u127 127),Z1899,Z1899⟩,⟨(R Z2877 u127 127),Z6920,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z490,(R (R Z4512 u63 63) u127 127),(R Z7846 u116 116),Z490⟩,⟨(R u84 Z1226 84),(R Z5299 u53 53),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2064,(R (R (R Z5831 u45 45) u63 63) u127 127),Z2064,Z2064⟩,⟨Z3384,(R Z7080 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z628,(R (R Z4707 u63 63) u127 127),Z628,Z628⟩,⟨(R u84 Z1438 84),(R (R Z5498 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2283,(R u61 Z6215 61),Z2283,Z2283⟩,⟨Z3614,Z7261,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R Z7333 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z676 u30 30) u46 46),Z4749,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1582,(R (R Z5542 u29 29) u107 107),Z1582,Z1582⟩,⟨(R Z2347 u125 125),(R u61 Z6599 61),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4010,(R Z7549 u82 82),(R u71 (R u65 Z233 65) 71)⟩,⟨Z811,(R Z4885 u53 53),Z811,Z811⟩,⟨Z1779,Z5661,Z1779,Z1779⟩,⟨Z2657,Z6814,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z369 71),Z4342,(R (R Z7752 u28 28) u116 116),(R u71 Z369 71)⟩,⟨Z1105,(R Z5051 u53 53),Z1105,Z1105⟩,⟨(R u98 Z1957 98),(R Z5770 u53 53),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2963 121),Z6976,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z546,(R (R Z4590 u45 45) u107 107),Z546,Z546⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5373 u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u121 Z2128 121),Z5855,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,(R Z7161 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,(R Z7407 u82 82),(R u65 Z28 65)⟩,⟨(R u7 Z714 7),Z4797,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5574 u29 29),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6726,Z2459,Z2459⟩⟩,⟨⟨Z294,(R Z4067 u29 29),Z7615,Z294⟩,⟨Z928,(R (R Z4902 u63 63) u127 127),Z928,Z928⟩,⟨Z1823,(R (R (R Z5686 u45 45) u63 63) u127 127),Z1823,Z1823⟩,⟨Z2680,Z6852,Z2680,Z2680⟩⟩,⟨⟨Z446,(R (R Z4407 u29 29) u53 53),Z7779,Z446⟩,⟨(R u71 Z1161 71),(R Z5238 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),(R (R Z5793 u45 45) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7017,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z574,(R (R Z4636 u45 45) u53 53),Z574,Z574⟩,⟨Z1378,Z5405,Z1378,Z1378⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R Z5872 u63 63) u127 127),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3517,Z7201,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R Z7449 u28 28),(R u65 Z66 65)⟩,⟨(R u71 Z751 71),Z4835,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5608 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z6752,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z320 71),Z4211,(R Z7649 u28 28),(R u71 Z320 71)⟩,⟨(R u84 Z1013 84),(R Z4987 u53 53),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1849,Z5705,Z1849,Z1849⟩,⟨Z2852,(R Z6891 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z478,Z4474,Z7824,Z478⟩,⟨(R Z1207 u20 20),Z5274,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2047,(R Z5814 u107 107),Z2047,Z2047⟩,⟨Z3337,(R Z7043 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z591,Z4676,Z591,Z591⟩,⟨Z1426,(R (R Z5463 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2255,(R u61 Z6087 61),Z2255,Z2255⟩,⟨Z3566,Z7241,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3866,(R Z7481 u116 116),(R Z166 u20 20)⟩,⟨Z787,Z4863,Z787,Z787⟩,⟨(R u98 Z1754 98),Z5632,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),Z6784,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4283 u45 45),Z7713,(R u7 Z337 7)⟩,⟨Z1064,(R (R Z5032 u45 45) u53 53),Z1064,Z1064⟩,⟨Z1905,(R (R Z5746 u63 63) u127 127),Z1905,Z1905⟩,⟨Z2888,Z6928,Z2888,Z2888⟩⟩,⟨⟨Z497,(R (R Z4549 u63 63) u127 127),Z497,Z497⟩,⟨(R u121 Z1268 121),(R (R Z5306 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2070,(R Z5835 u45 45),Z2070,Z2070⟩,⟨Z3412,(R Z7105 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z635,(R (R (R Z4717 u53 53) u63 63) u127 127),Z635,Z635⟩,⟨Z1485,(R (R Z5507 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2287,(R u61 Z6307 61),Z2287,Z2287⟩,⟨Z3619,Z7274,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R Z7356 u28 28),(R u1 Z16 1)⟩,⟨Z680,Z4774,Z680,Z680⟩,⟨Z1591,(R (R Z5553 u29 29) u107 107),Z1591,Z1591⟩,⟨(R (R Z2425 u45 45) u63 63),(R u61 Z6675 61),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩⟩,⟨⟨Z269,Z4022,(R Z7590 u28 28),Z269⟩,⟨(R u65 Z849 65),Z4889,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z5666,Z1790,Z1790⟩,⟨(R Z2661 u116 116),Z6824,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4375 u29 29),(R Z7759 u28 28),(R u1 Z398 1)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5056 u63 63) u127 127),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1981 7),Z5774,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z6980 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,(R Z4599 u107 107),Z551,Z551⟩,⟨Z1341,Z5380,Z1341,Z1341⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z5859 u53 53) u63 63) u127 127),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3455,(R Z7168 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7419,(R u65 Z32 65)⟩,⟨(R u7 Z722 7),(R Z4804 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u128 Z1641 128),(R (R (R Z5580 u29 29) u63 63) u127 127),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6731,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z298,Z4094,Z7624,Z298⟩,⟨(R u84 Z944 84),Z4927,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1827,(R (R Z5692 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2758,Z6865,Z2758,Z2758⟩⟩,⟨⟨Z456,(R (R (R Z4418 u29 29) u63 63) u127 127),(R Z7785 u116 116),Z456⟩,⟨(R u71 Z1169 71),(R Z5243 u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5799 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7021,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨Z578,(R (R (R Z4646 u45 45) u63 63) u127 127),Z578,Z578⟩,⟨Z1387,(R (R Z5411 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2243,(R u61 Z6003 61),Z2243,Z2243⟩,⟨Z3528,(R Z7208 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,Z7456,(R u7 (R u1 Z89 1) 7)⟩,⟨Z770,(R Z4840 u107 107),Z770,Z770⟩,⟨(R u65 Z1704 65),Z5614,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6759,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4231,(R Z7671 u116 116),(R u71 Z325 71)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z5001 u63 63) u127 127),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R u98 Z1857 98),(R (R Z5716 u63 63) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2858,Z6904,Z2858,Z2858⟩⟩,⟨⟨Z482,Z4486,Z7829,Z482⟩,⟨(R u84 Z1213 84),(R Z5279 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2054,(R (R (R Z5822 u45 45) u63 63) u127 127),Z2054,Z2054⟩,⟨Z3353,(R Z7051 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z596,Z4686,Z596,Z596⟩,⟨Z1430,(R Z5479 u107 107),Z1430,Z1430⟩,⟨Z2259,(R u61 Z6111 61),Z2259,Z2259⟩,⟨Z3572,(R Z7250 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3895,(R Z7486 u116 116),(R u84 Z184 84)⟩,⟨Z796,(R (R Z4867 u63 63) u127 127),Z796,Z796⟩,⟨(R u98 Z1758 98),(R (R Z5637 u63 63) u127 127),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z6789,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z4306,Z7723,(R u7 Z341 7)⟩,⟨Z1073,Z5037,Z1073,Z1073⟩,⟨Z1914,(R (R Z5751 u63 63) u127 127),Z1914,Z1914⟩,⟨(R (R Z2902 u54 54) u64 64),Z6942,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z515,(R Z4559 u45 45),Z515,Z515⟩,⟨(R u121 Z1276 121),(R (R Z5312 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2074,Z5840,Z2074,Z2074⟩,⟨Z3422,(R Z7130 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z644,(R (R Z4727 u63 63) u127 127),Z644,Z644⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5515 u29 29),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2291 u107 107),(R u61 Z6335 61),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3644,Z7283,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R Z7361 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R Z4783 u63 63) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1603 u127 127),(R (R (R (R Z5558 u29 29) u63 63) u107 107) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2431,Z6715,Z2431,Z2431⟩⟩,⟨⟨Z286,Z4038,(R (R Z7595 u28 28) u116 116),Z286⟩,⟨(R u65 Z856 65),(R (R Z4893 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,(R (R Z5671 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2667,(R Z6841 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z422 65),(R Z4383 u29 29),(R (R Z7764 u28 28) u116 116),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z5208 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z5780,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z6990 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z559,(R Z4611 u107 107),Z559,Z559⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5387 u107 107),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u98 Z2164 98),(R Z5863 u53 53),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3472,Z7181,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R Z7434 u28 28),(R u1 Z37 1)⟩,⟨(R u71 Z736 71),(R (R Z4822 u29 29) u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u128 Z1651 128),(R (R (R Z5586 u29 29) u63 63) u127 127),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6741,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4107 u53 53),(R Z7630 u116 116),(R u7 Z308 7)⟩,⟨(R u84 Z950 84),Z4946,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1837,Z5696,Z1837,Z1837⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6872 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z462,Z4430,(R Z7792 u116 116),Z462⟩,⟨(R u71 Z1175 71),Z5251,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2024,(R (R Z5803 u53 53) u107 107),Z2024,Z2024⟩,⟨Z3319,Z7026,Z3319,Z3319⟩⟩,⟨⟨Z583,Z4651,Z583,Z583⟩,⟨Z1391,(R (R Z5417 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2247,(R u61 Z6031 61),Z2247,Z2247⟩,⟨Z3534,Z7220,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,Z7469,(R u71 (R u65 Z115 65) 71)⟩,⟨Z776,Z4847,Z776,Z776⟩,⟨(R u98 Z1743 98),(R (R Z5621 u53 53) u107 107),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u121 Z2544 121),Z6763,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4250 u63 63) u127 127),(R Z7691 u28 28),(R u71 Z329 71)⟩,⟨(R Z1044 u29 29),(R Z5017 u53 53),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1871,(R (R Z5728 u45 45) u53 53),Z1871,Z1871⟩,⟨(R Z2873 u127 127),Z6910,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z486,Z4506,(R Z7835 u116 116),Z486⟩,⟨(R u84 Z1221 84),(R (R (R Z5291 u45 45) u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2058,(R Z5826 u45 45),Z2058,Z2058⟩,⟨Z3373,(R Z7072 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4692 u63 63) u127 127),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1434 84),Z5492,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2279,(R u61 Z6155 61),Z2279,Z2279⟩,⟨Z3606,(R Z7254 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨Z194,(R Z3939 u107 107),(R (R Z7510 u82 82) u116 116),Z194⟩,⟨Z800,(R (R Z4872 u53 53) u107 107),Z800,Z800⟩,⟨(R u98 Z1762 98),(R (R Z5646 u63 63) u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2623,(R Z6794 u82 82),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4312 u63 63) u127 127),(R Z7735 u28 28),(R u71 Z361 71)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨Z1922,(R (R Z5757 u53 53) u107 107),Z1922,Z1922⟩,⟨Z2914,(R (R Z6957 u82 82) u116 116),Z2914,Z2914⟩⟩,⟨⟨Z522,Z4570,Z522,Z522⟩,⟨Z1282,(R Z5337 u29 29),Z1282,Z1282⟩,⟨Z2079,(R (R Z5846 u63 63) u127 127),Z2079,Z2079⟩,⟨Z3428,(R Z7134 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z650,Z4734,Z650,Z650⟩,⟨Z1558,(R (R Z5523 u29 29) u107 107),Z1558,Z1558⟩,⟨Z2332,(R u61 (R Z6411 u28 28) 61),Z2332,Z2332⟩,⟨Z3651,(R Z7288 u116 116),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7303,(R u1 Z5 1)⟩,⟨Z657,Z4746,Z657,Z657⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5538 u29 29) u53 53),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),(R u61 (R Z6555 u28 28) 61),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3994 u29 29),(R Z7535 u82 82),(R u71 (R u65 Z221 65) 71)⟩,⟨Z808,(R (R (R Z4882 u45 45) u63 63) u127 127),Z808,Z808⟩,⟨Z1768,(R Z5654 u107 107),Z1768,Z1768⟩,⟨Z2652,Z6811,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z366 71),Z4322,(R Z7749 u28 28),(R u71 Z366 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5047 u53 53),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z5767 u45 45) u63 63) u127 127),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z6972 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4582,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5356,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),(R (R Z5852 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3439,Z7154,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7390 u116 116),(R u65 Z25 65)⟩,⟨(R u7 Z707 7),Z4793,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5569 u29 29),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6720,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨Z291,Z4058,Z7604,Z291⟩,⟨(R Z885 u20 20),(R Z4899 u53 53),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1816 u107 107),(R Z5678 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2674,(R (R Z6846 u28 28) u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z431 65),(R Z4398 u29 29),Z7776,(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R Z5233 u29 29),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R (R Z5788 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 Z3116 128),(R (R Z6999 u28 28) u116 116),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4627 u45 45),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1375,Z5400,Z1375,Z1375⟩,⟨Z2196,(R Z5869 u53 53),Z2196,Z2196⟩,⟨Z3501,Z7198,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R Z7446 u28 28),(R u65 Z62 65)⟩,⟨(R u71 Z746 71),Z4832,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5597 u63 63) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2489,(R Z6746 u116 116),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z317 7),Z4191,(R Z7641 u116 116),(R u7 Z317 7)⟩,⟨(R u84 Z1001 84),(R (R (R Z4978 u29 29) u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u98 Z1845 98),(R Z5702 u53 53),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2832,(R Z6879 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z473,Z4462,Z7820,Z473⟩,⟨Z1197,(R Z5268 u107 107),Z1197,Z1197⟩,⟨Z2042,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2042,Z2042⟩,⟨Z3327,(R Z7036 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z588,(R (R Z4671 u63 63) u127 127),Z588,Z588⟩,⟨Z1423,Z5437,Z1423,Z1423⟩,⟨Z2252,(R u61 (R Z6063 u28 28) 61),Z2252,Z2252⟩,⟨Z3551,Z7227,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,(R Z7477 u116 116),(R Z162 u20 20)⟩,⟨Z782,(R Z4859 u107 107),Z782,Z782⟩,⟨(R u98 Z1751 98),(R (R Z5628 u45 45) u53 53),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2556,Z6781,Z2556,Z2556⟩⟩,⟨⟨Z334,Z4274,(R Z7696 u28 28),Z334⟩,⟨Z1058,(R (R Z5025 u53 53) u107 107),Z1058,Z1058⟩,⟨Z1900,(R Z5739 u53 53),Z1900,Z1900⟩,⟨Z2878,(R Z6922 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z491,Z4515,(R Z7849 u116 116),Z491⟩,⟨(R u84 Z1227 84),(R (R Z5302 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2067,(R (R Z5832 u45 45) u53 53),Z2067,Z2067⟩,⟨Z3385,(R Z7084 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z629,(R (R Z4708 u63 63) u127 127),Z629,Z629⟩,⟨(R u84 Z1440 84),(R (R Z5502 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2284,(R u61 Z6219 61),Z2284,Z2284⟩,⟨Z3615,Z7262,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,Z7338,(R u1 Z13 1)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z4750 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1584,(R (R Z5547 u29 29) u53 53),Z1584,Z1584⟩,⟨Z2401,(R u61 Z6635 61),Z2401,Z2401⟩⟩,⟨⟨Z247,(R Z4014 u107 107),(R (R Z7550 u82 82) u116 116),Z247⟩,⟨(R u1 Z814 1),Z4886,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R (R Z5662 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2658,Z6815,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),Z4350,(R Z7753 u28 28),(R u71 Z370 71)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z5053 u53 53) u63 63) u127 127),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u98 Z1963 98),Z5771,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6977,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z547,(R Z4594 u107 107),Z547,Z547⟩,⟨(R (R Z1338 u82 82) u122 122),Z5375,(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R Z2131 u107 107),(R (R Z5856 u63 63) u127 127),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3447,Z7163,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R (R Z7409 u82 82) u116 116),(R u65 Z29 65)⟩,⟨(R u7 Z716 7),(R (R Z4798 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,(R Z5575 u29 29),Z1638,Z1638⟩,⟨Z2461,Z6727,Z2461,Z2461⟩⟩,⟨⟨Z295,Z4082,(R Z7616 u116 116),Z295⟩,⟨(R Z938 u20 20),(R (R Z4903 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1824,Z5687,Z1824,Z1824⟩,⟨Z2683,Z6853,Z2683,Z2683⟩⟩,⟨⟨Z452,(R (R Z4408 u29 29) u53 53),(R Z7780 u116 116),Z452⟩,⟨(R u71 Z1163 71),(R Z5239 u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5795 u45 45) u63 63) u107 107) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z7018,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨Z575,(R Z4639 u45 45),Z575,Z575⟩,⟨Z1381,(R (R Z5407 u63 63) u127 127),Z1381,Z1381⟩,⟨(R (R Z2213 u41 41) u59 59),(R u61 Z5963 61),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3519,(R Z7202 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3800,(R Z7450 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨Z754,(R (R Z4837 u63 63) u127 127),Z754,Z754⟩,⟨(R u65 Z1700 65),(R Z5609 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2499 128),Z6753,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4215,(R (R Z7650 u28 28) u116 116),(R u71 Z321 71)⟩,⟨(R u84 (R Z1017 u82 82) 84),Z4988,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1851,(R (R Z5706 u63 63) u127 127),Z1851,Z1851⟩,⟨Z2854,Z6897,Z2854,Z2854⟩⟩,⟨⟨Z479,(R Z4478 u107 107),(R Z7825 u116 116),Z479⟩,⟨(R u84 Z1209 84),Z5275,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2048,(R (R (R Z5815 u63 63) u107 107) u127 127),Z2048,Z2048⟩,⟨Z3339,Z7046,Z3339,Z3339⟩⟩,⟨⟨Z593,(R Z4679 u53 53),Z593,Z593⟩,⟨Z1427,(R Z5464 u107 107),Z1427,Z1427⟩,⟨Z2256,(R u61 Z6091 61),Z2256,Z2256⟩,⟨Z3568,Z7244,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3868,Z7483,(R u84 Z179 84)⟩,⟨Z788,(R Z4864 u53 53),Z788,Z788⟩,⟨(R u98 Z1755 98),Z5633,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R (R Z2584 u34 34) u49 49) u58 58),Z6786,(R (R (R Z2584 u34 34) u49 49) u58 58),(R (R (R Z2584 u34 34) u49 49) u58 58)⟩⟩,⟨⟨(R u7 Z338 7),Z4290,Z7714,(R u7 Z338 7)⟩,⟨Z1067,(R Z5033 u45 45),Z1067,Z1067⟩,⟨Z1908,(R Z5747 u53 53),Z1908,Z1908⟩,⟨Z2897,Z6934,Z2897,Z2897⟩⟩,⟨⟨Z500,(R (R Z4551 u63 63) u127 127),Z500,Z500⟩,⟨(R u121 Z1270 121),(R (R (R Z5309 u53 53) u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,(R (R (R Z5836 u45 45) u63 63) u127 127),Z2071,Z2071⟩,⟨Z3413,(R Z7108 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z637,(R (R (R Z4719 u53 53) u63 63) u127 127),Z637,Z637⟩,⟨Z1487,(R (R Z5508 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2288,(R u61 (R Z6311 u28 28) 61),Z2288,Z2288⟩,⟨Z3620,Z7275,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R Z7357 u28 28),(R u1 Z17 1)⟩,⟨Z683,(R Z4775 u107 107),Z683,Z683⟩,⟨Z1600,(R (R (R Z5555 u29 29) u53 53) u107 107),Z1600,Z1600⟩,⟨(R Z2426 u63 63),(R u61 Z6679 61),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z270,Z4026,(R Z7592 u28 28),Z270⟩,⟨(R u65 Z851 65),(R Z4890 u53 53),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R Z5668 u53 53),Z1791,Z1791⟩,⟨(R Z2662 u116 116),(R Z6829 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4379 u29 29),(R Z7760 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5196,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1984 7),(R Z5775 u53 53),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6982 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z553,(R Z4600 u107 107),Z553,Z553⟩,⟨Z1358,(R (R Z5381 u63 63) u127 127),Z1358,Z1358⟩,⟨(R (R (R Z2160 u34 34) u41 41) u58 58),Z5860,(R (R (R Z2160 u34 34) u41 41) u58 58),(R (R (R Z2160 u34 34) u41 41) u58 58)⟩,⟨Z3469,(R Z7170 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,Z7420,(R u65 Z33 65)⟩,⟨(R u7 Z723 7),Z4811,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u128 Z1642 128),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u127 127),(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6733,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4099,(R Z7625 u116 116),(R u7 Z302 7)⟩,⟨(R u84 Z945 84),(R Z4933 u53 53),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1828,Z5693,Z1828,Z1828⟩,⟨Z2761,Z6866,Z2761,Z2761⟩⟩,⟨⟨Z457,(R (R (R Z4419 u29 29) u63 63) u127 127),Z7787,Z457⟩,⟨(R u71 Z1171 71),(R (R Z5246 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5800 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u128 (R Z3315 u127 127) 128),Z7022,(R u128 (R Z3315 u127 127) 128),(R u128 (R Z3315 u127 127) 128)⟩⟩,⟨⟨Z579,(R (R (R Z4647 u45 45) u63 63) u127 127),Z579,Z579⟩,⟨Z1388,(R (R (R Z5414 u53 53) u63 63) u127 127),Z1388,Z1388⟩,⟨Z2244,(R u61 Z6015 61),Z2244,Z2244⟩,⟨Z3530,(R Z7211 u82 82),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,Z7457,(R u7 (R u1 Z99 1) 7)⟩,⟨Z771,Z4842,Z771,Z771⟩,⟨(R u98 Z1739 98),(R (R Z5616 u63 63) u127 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u121 Z2538 121),Z6760,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4232,(R Z7680 u116 116),(R u71 Z326 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5008 u53 53),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u98 Z1859 98),(R Z5718 u107 107),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2863,Z6905,Z2863,Z2863⟩⟩,⟨⟨Z483,Z4490,(R Z7830 u116 116),Z483⟩,⟨(R u84 Z1215 84),(R Z5283 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2055,(R Z5823 u45 45),Z2055,Z2055⟩,⟨Z3357,(R Z7058 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z597,(R (R Z4689 u63 63) u127 127),Z597,Z597⟩,⟨(R u84 Z1431 84),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2260,(R u61 (R Z6131 u28 28) 61),Z2260,Z2260⟩,⟨Z3574,(R Z7251 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3899,(R Z7488 u116 116),(R u84 Z186 84)⟩,⟨Z797,(R Z4869 u107 107),Z797,Z797⟩,⟨(R u98 Z1759 98),(R Z5639 u53 53),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2613,Z6790,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4309 u63 63) u127 127),(R Z7725 u116 116),(R u7 Z342 7)⟩,⟨Z1074,(R Z5038 u53 53),Z1074,Z1074⟩,⟨Z1919,(R (R Z5752 u63 63) u127 127),Z1919,Z1919⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6944 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z518,Z4562,Z518,Z518⟩,⟨(R u121 Z1277 121),(R (R Z5326 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2075,(R (R Z5842 u63 63) u127 127),Z2075,Z2075⟩,⟨Z3424,(R Z7131 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z646,(R (R Z4728 u63 63) u127 127),Z646,Z646⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5517 u29 29) u53 53),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2292 u107 107),(R (R u61 Z6343 61) u116 116),(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3645,Z7284,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7378,(R u65 Z21 65)⟩,⟨(R (R Z702 u94 94) u110 110),Z4787,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1604 u127 127),(R (R (R Z5562 u29 29) u45 45) u53 53),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6716,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨Z287,Z4042,(R Z7596 u28 28),Z287⟩,⟨(R Z859 u82 82),(R Z4894 u53 53),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1803,(R Z5673 u107 107),Z1803,Z1803⟩,⟨Z2668,(R Z6842 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4386 u29 29) u107 107),(R Z7765 u28 28),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),(R (R Z5221 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R (R Z5782 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6994 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z561,(R Z4614 u107 107),Z561,Z561⟩,⟨Z1368,(R (R (R Z5389 u63 63) u107 107) u127 127),Z1368,Z1368⟩,⟨(R u98 Z2171 98),(R (R (R Z5865 u53 53) u63 63) u127 127),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3475,Z7189,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,Z7437,(R u1 Z38 1)⟩,⟨(R u71 Z739 71),(R Z4823 u29 29),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1653 u94 94),Z5588,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2485,Z6742,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z309 7),Z4111,Z7631,(R u7 Z309 7)⟩,⟨(R u84 Z952 84),Z4949,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1838,(R (R Z5697 u63 63) u127 127),Z1838,Z1838⟩,⟨(R (R Z2769 u118 118) u125 125),Z6874,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z467,(R Z4434 u107 107),Z7793,Z467⟩,⟨Z1182,(R Z5254 u53 53),Z1182,Z1182⟩,⟨Z2030,(R Z5804 u107 107),Z2030,Z2030⟩,⟨Z3321,Z7028,Z3321,Z3321⟩⟩,⟨⟨Z584,Z4652,Z584,Z584⟩,⟨Z1392,(R Z5420 u29 29),Z1392,Z1392⟩,⟨Z2248,(R u61 Z6035 61),Z2248,Z2248⟩,⟨Z3545,Z7222,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z7470,(R u71 (R u65 Z125 65) 71)⟩,⟨Z777,(R (R Z4848 u63 63) u127 127),Z777,Z777⟩,⟨(R u98 Z1744 98),(R Z5623 u107 107),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u121 Z2547 121),Z6764,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4251 u63 63) u127 127),(R Z7692 u28 28),(R u71 Z330 71)⟩,⟨Z1051,Z5018,Z1051,Z1051⟩,⟨(R Z1893 u45 45),(R (R (R Z5731 u45 45) u63 63) u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2874,Z6911,Z2874,Z2874⟩⟩,⟨⟨Z487,(R (R Z4509 u63 63) u127 127),(R Z7838 u116 116),Z487⟩,⟨Z1222,(R Z5294 u53 53),Z1222,Z1222⟩,⟨Z2059,(R (R (R Z5827 u45 45) u63 63) u127 127),Z2059,Z2059⟩,⟨Z3375,Z7075,Z3375,Z3375⟩⟩,⟨⟨(R Z621 u45 45),Z4698,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1435 84),(R (R Z5493 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2280,(R u61 Z6175 61),Z2280,Z2280⟩,⟨Z3610,(R (R Z7255 u28 28) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3971 u63 63) u127 127),(R Z7518 u82 82),(R u7 (R u1 Z195 1) 7)⟩,⟨Z803,(R Z4873 u107 107),Z803,Z803⟩,⟨(R u98 Z1763 98),(R (R (R Z5649 u53 53) u63 63) u127 127),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2632,(R Z6795 u82 82),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z362 71),(R Z4313 u29 29),(R Z7736 u28 28),(R u71 Z362 71)⟩,⟨Z1079,(R Z5043 u53 53),Z1079,Z1079⟩,⟨Z1923,(R Z5758 u107 107),Z1923,Z1923⟩,⟨(R u128 Z2924 128),Z6964,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨Z525,(R Z4575 u53 53),Z525,Z525⟩,⟨Z1288,(R (R (R Z5339 u29 29) u63 63) u127 127),Z1288,Z1288⟩,⟨Z2080,(R Z5847 u53 53),Z2080,Z2080⟩,⟨Z3430,(R (R Z7135 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z651,Z4739,Z651,Z651⟩,⟨Z1559,(R Z5530 u29 29),Z1559,Z1559⟩,⟨Z2334,(R u61 Z6471 61),Z2334,Z2334⟩,⟨Z3654,Z7289,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7325,(R u1 Z6 1)⟩,⟨Z663,(R Z4747 u53 53),Z663,Z663⟩,⟨Z1580,(R Z5539 u29 29),Z1580,Z1580⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3996 u29 29),(R Z7547 u82 82),(R u71 (R u65 Z231 65) 71)⟩,⟨Z809,Z4883,Z809,Z809⟩,⟨Z1770,Z5656,Z1770,Z1770⟩,⟨Z2655,Z6812,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z367 71),Z4330,(R Z7750 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5048,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u98 Z1951 98),Z5768,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2961 121),Z6973,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4586 u63 63) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1317,(R (R Z5362 u63 63) u127 127),Z1317,Z1317⟩,⟨(R u121 Z2119 121),(R Z5853 u53 53),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3441,Z7155,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,Z7391,(R u65 Z26 65)⟩,⟨(R u7 Z710 7),Z4794,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5571 u29 29) u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6721 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z292,Z4062,Z7613,Z292⟩,⟨(R Z887 u20 20),(R (R (R Z4900 u53 53) u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1817 u107 107),(R (R (R Z5679 u63 63) u107 107) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2677,(R Z6847 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z436,(R Z4399 u29 29),Z7777,Z436⟩,⟨(R u7 Z1149 7),(R (R (R Z5234 u29 29) u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R (R Z5790 u45 45) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7005,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4630 u45 45),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1376,(R (R Z5402 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2198,(R (R (R Z5870 u53 53) u63 63) u127 127),Z2198,Z2198⟩,⟨Z3503,Z7199,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R Z7447 u28 28),(R u65 Z63 65)⟩,⟨(R u71 Z748 71),Z4833,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5604 u53 53),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u128 Z2490 128),Z6749,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4199 u29 29),(R Z7647 u28 28),(R u71 Z318 71)⟩,⟨(R u84 Z1002 84),Z4985,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u98 Z1846 98),(R Z5703 u53 53),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R Z2848 u53 53),Z6880,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z476,(R (R Z4466 u63 63) u127 127),(R Z7821 u116 116),Z476⟩,⟨(R Z1203 u20 20),Z5270,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2044,(R (R Z5811 u53 53) u107 107),Z2044,Z2044⟩,⟨Z3333,Z7038,Z3333,Z3333⟩⟩,⟨⟨Z589,(R (R Z4672 u63 63) u127 127),Z589,Z589⟩,⟨Z1424,(R (R Z5442 u63 63) u127 127),Z1424,Z1424⟩,⟨Z2253,(R u61 Z6075 61),Z2253,Z2253⟩,⟨Z3563,(R Z7228 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z163,Z3863,Z7479,Z163⟩,⟨Z783,Z4861,Z783,Z783⟩,⟨(R u98 Z1752 98),(R Z5629 u45 45),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2560,Z6782,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z335 7),Z4275,Z7698,(R u7 Z335 7)⟩,⟨Z1060,(R Z5027 u107 107),Z1060,Z1060⟩,⟨Z1902,(R (R Z5742 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2884,Z6926,Z2884,Z2884⟩⟩,⟨⟨Z492,(R Z4523 u45 45),(R Z7851 u116 116),Z492⟩,⟨Z1232,Z5304,Z1232,Z1232⟩,⟨Z2068,(R (R Z5833 u45 45) u53 53),Z2068,Z2068⟩,⟨Z3386,Z7100,Z3386,Z3386⟩⟩,⟨⟨Z631,(R Z4711 u53 53),Z631,Z631⟩,⟨Z1443,(R (R (R Z5505 u53 53) u63 63) u127 127),Z1443,Z1443⟩,⟨Z2285,(R (R u61 Z6227 61) u116 116),Z2285,Z2285⟩,⟨Z3616,(R Z7263 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R Z7343 u28 28),(R u1 Z14 1)⟩,⟨(R (R Z678 u30 30) u46 46),Z4768,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1585,(R Z5548 u29 29),Z1585,Z1585⟩,⟨Z2406,(R u61 Z6639 61),Z2406,Z2406⟩⟩,⟨⟨Z267,(R Z4018 u45 45),(R (R Z7559 u82 82) u116 116),Z267⟩,⟨(R u1 Z817 1),Z4887,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z5663 u107 107),Z1787,Z1787⟩,⟨Z2659,(R Z6816 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z389 1),Z4362,(R Z7755 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1125 u82 82) u118 118),Z5054,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5772,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3046 121),Z6978,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z548,(R Z4595 u107 107),Z548,Z548⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5376,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2136,(R Z5857 u53 53),Z2136,Z2136⟩,⟨Z3452,(R Z7165 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7413 u28 28),(R u65 Z30 65)⟩,⟨(R u7 Z719 7),(R Z4799 u29 29),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u128 Z1639 128),(R (R (R Z5576 u29 29) u63 63) u127 127),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨Z2463,(R Z6729 u116 116),Z2463,Z2463⟩⟩,⟨⟨Z296,(R Z4086 u107 107),Z7618,Z296⟩,⟨(R Z940 u20 20),Z4921,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,(R Z5689 u53 53),Z1825,Z1825⟩,⟨(R Z2691 u20 20),(R Z6854 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z453,(R Z4411 u29 29),Z7781,Z453⟩,⟨(R u71 Z1165 71),Z5240,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5796 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7019,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z576,(R Z4642 u45 45),Z576,Z576⟩,⟨Z1384,Z5409,Z1384,Z1384⟩,⟨(R Z2214 u59 59),(R u61 Z5971 61),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3521,(R Z7203 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3823,(R (R Z7451 u28 28) u116 116),(R u98 (R u65 Z70 65) 98)⟩,⟨Z758,Z4838,Z758,Z758⟩,⟨(R u65 Z1701 65),Z5611,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u128 Z2500 128),(R Z6754 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4223 u45 45),Z7667,(R u71 Z322 71)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R Z4990 u63 63) u127 127),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1853,(R (R Z5707 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2855,(R Z6899 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z480,(R Z4482 u45 45),Z7827,Z480⟩,⟨Z1210,(R (R Z5276 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2052,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2052,Z2052⟩,⟨Z3351,Z7049,Z3351,Z3351⟩⟩,⟨⟨Z594,Z4682,Z594,Z594⟩,⟨(R u84 Z1428 84),Z5471,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2257,(R (R u61 Z6095 61) u116 116),Z2257,Z2257⟩,⟨Z3569,(R Z7246 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3875,(R Z7484 u116 116),(R u84 Z181 84)⟩,⟨Z790,Z4865,Z790,Z790⟩,⟨(R u98 Z1756 98),(R Z5634 u53 53),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R (R (R Z2585 u34 34) u49 49) u54 54) u58 58),Z6787,(R (R (R (R Z2585 u34 34) u49 49) u54 54) u58 58),(R (R (R (R Z2585 u34 34) u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),Z4291,(R Z7716 u116 116),(R u7 Z339 7)⟩,⟨Z1070,(R (R (R Z5035 u45 45) u63 63) u127 127),Z1070,Z1070⟩,⟨Z1909,(R (R (R Z5749 u53 53) u63 63) u127 127),Z1909,Z1909⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6936 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z503,(R Z4554 u107 107),Z503,Z503⟩,⟨(R u121 Z1271 121),Z5310,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,(R (R (R Z5837 u45 45) u63 63) u127 127),Z2072,Z2072⟩,⟨Z3415,(R Z7118 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z638,(R (R (R Z4720 u53 53) u63 63) u127 127),Z638,Z638⟩,⟨Z1490,(R Z5511 u29 29),Z1490,Z1490⟩,⟨(R Z2289 u107 107),(R u61 Z6323 61),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3627,(R Z7276 u116 116),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R Z7358 u28 28),(R u1 Z18 1)⟩,⟨Z689,Z4777,Z689,Z689⟩,⟨(R Z1601 u127 127),(R (R Z5556 u29 29) u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2427 u45 45) u63 63),(R u61 Z6699 61),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩⟩,⟨⟨Z272,Z4030,(R Z7593 u28 28),Z272⟩,⟨(R u65 Z853 65),Z4891,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1792,Z5669,Z1792,Z1792⟩,⟨(R Z2663 u116 116),Z6835,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4380 u29 29),(R (R Z7761 u28 28) u116 116),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5198,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,Z6985,Z3071,Z3071⟩⟩,⟨⟨Z555,(R Z4602 u107 107),Z555,Z555⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5383 u107 107),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R (R (R Z2161 u34 34) u41 41) u46 46) u58 58),(R (R Z5861 u63 63) u127 127),(R (R (R (R Z2161 u34 34) u41 41) u46 46) u58 58),(R (R (R (R Z2161 u34 34) u41 41) u46 46) u58 58)⟩,⟨Z3470,(R Z7172 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R Z7421 u116 116),(R u65 Z34 65)⟩,⟨(R u7 Z725 7),(R Z4815 u29 29),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,(R Z5584 u29 29),Z1649,Z1649⟩,⟨(R (R Z2478 u46 46) u64 64),Z6735,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4100,Z7627,(R u7 Z305 7)⟩,⟨(R u84 Z947 84),Z4935,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1835,(R Z5694 u53 53),Z1835,Z1835⟩,⟨Z2764,(R Z6867 u116 116),Z2764,Z2764⟩⟩,⟨⟨Z458,(R (R (R Z4420 u29 29) u63 63) u127 127),Z7788,Z458⟩,⟨(R u71 Z1172 71),Z5248,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3317,Z7024,Z3317,Z3317⟩⟩,⟨⟨Z581,(R (R (R Z4648 u45 45) u63 63) u127 127),Z581,Z581⟩,⟨Z1389,Z5415,Z1389,Z1389⟩,⟨Z2245,(R u61 Z6019 61),Z2245,Z2245⟩,⟨Z3531,(R (R Z7213 u82 82) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,Z7458,(R u7 (R u1 Z100 1) 7)⟩,⟨Z774,Z4843,Z774,Z774⟩,⟨(R u98 Z1740 98),(R (R Z5617 u45 45) u107 107),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u121 Z2541 121),Z6761,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4239 u53 53),(R Z7683 u116 116),(R u71 Z327 71)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R Z5011 u63 63) u127 127),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1862,(R Z5723 u107 107),Z1862,Z1862⟩,⟨Z2864,Z6906,Z2864,Z2864⟩⟩,⟨⟨Z484,(R Z4498 u53 53),Z7831,Z484⟩,⟨(R u84 Z1219 84),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2056,(R (R Z5824 u45 45) u53 53),Z2056,Z2056⟩,⟨Z3359,Z7064,Z3359,Z3359⟩⟩,⟨⟨Z598,(R (R Z4690 u63 63) u127 127),Z598,Z598⟩,⟨Z1432,(R (R (R Z5487 u45 45) u63 63) u127 127),Z1432,Z1432⟩,⟨Z2261,(R u61 Z6143 61),Z2261,Z2261⟩,⟨Z3575,(R Z7252 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3919 u29 29),(R (R Z7502 u28 28) u82 82),(R u84 Z187 84)⟩,⟨Z798,(R Z4870 u107 107),Z798,Z798⟩,⟨(R u98 Z1760 98),(R (R Z5642 u63 63) u127 127),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2619,(R Z6791 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4310 u63 63) u127 127),(R Z7728 u116 116),(R u7 Z343 7)⟩,⟨Z1075,Z5039,Z1075,Z1075⟩,⟨Z1920,(R Z5754 u107 107),Z1920,Z1920⟩,⟨(R u128 Z2912 128),(R Z6954 u82 82),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z519,Z4566,Z519,Z519⟩,⟨(R u121 Z1279 121),(R Z5327 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2077,(R Z5843 u53 53),Z2077,Z2077⟩,⟨Z3425,(R Z7132 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z647,(R (R Z4730 u63 63) u127 127),Z647,Z647⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5520 u29 29) u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2293 u107 107),(R u61 Z6347 61),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3647,(R Z7285 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R Z7381 u116 116),(R u65 Z22 65)⟩,⟨(R (R Z703 u94 94) u110 110),Z4789,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1605 u127 127),(R (R Z5563 u29 29) u45 45),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2449 u107 107),(R Z6717 u82 82),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z288,(R (R Z4046 u63 63) u127 127),Z7598,Z288⟩,⟨Z873,Z4895,Z873,Z873⟩,⟨(R Z1813 u107 107),(R Z5674 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2669,(R Z6843 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4387 u29 29) u107 107),(R (R Z7766 u28 28) u116 116),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R Z5224 u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),(R Z5783 u53 53),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6995 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R (R (R Z4618 u63 63) u107 107) u127 127),Z564,Z564⟩,⟨Z1372,(R (R Z5393 u45 45) u53 53),Z1372,Z1372⟩,⟨(R u98 Z2177 98),Z5866,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3491,Z7191,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,Z7440,(R u1 Z40 1)⟩,⟨(R u71 Z740 71),(R (R (R Z4825 u29 29) u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z5589 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 Z2486 128),Z6743,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u7 Z310 7),Z4114,(R Z7633 u28 28),(R u7 Z310 7)⟩,⟨Z958,Z4950,Z958,Z958⟩,⟨(R Z1839 u34 34),Z5699,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6875,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z469,Z4444,(R Z7796 u116 116),Z469⟩,⟨Z1184,(R (R Z5257 u63 63) u127 127),Z1184,Z1184⟩,⟨Z2032,(R Z5805 u107 107),Z2032,Z2032⟩,⟨Z3322,(R Z7029 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z585,Z4663,Z585,Z585⟩,⟨Z1393,(R (R (R Z5430 u29 29) u63 63) u127 127),Z1393,Z1393⟩,⟨Z2249,(R u61 Z6043 61),Z2249,Z2249⟩,⟨Z3546,Z7223,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,Z7471,(R u71 (R u65 Z126 65) 71)⟩,⟨Z778,(R Z4850 u107 107),Z778,Z778⟩,⟨(R u98 Z1746 98),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u121 Z2548 121),(R Z6769 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4254,(R Z7693 u28 28),(R u71 Z331 71)⟩,⟨Z1053,Z5019,Z1053,Z1053⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z5734 u53 53),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R Z2875 u127 127),Z6913,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z488,(R (R Z4510 u63 63) u127 127),Z7843,Z488⟩,⟨Z1224,Z5296,Z1224,Z1224⟩,⟨Z2061,(R (R Z5828 u45 45) u53 53),Z2061,Z2061⟩,⟨Z3380,Z7078,Z3380,Z3380⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4702,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1436,Z5494,Z1436,Z1436⟩,⟨Z2281,(R u61 (R Z6195 u28 28) 61),Z2281,Z2281⟩,⟨Z3611,(R Z7256 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3974,(R (R Z7520 u82 82) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z805,(R Z4874 u107 107),Z805,Z805⟩,⟨(R u98 Z1764 98),Z5650,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z6801 u82 82),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4315 u29 29),(R Z7737 u28 28),(R u71 Z363 71)⟩,⟨Z1082,Z5044,Z1082,Z1082⟩,⟨Z1924,(R Z5759 u107 107),Z1924,Z1924⟩,⟨(R (R Z2927 u116 116) u118 118),Z6968,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z531,(R Z4576 u53 53),Z531,Z531⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5346,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2081,(R (R (R Z5849 u53 53) u63 63) u127 127),Z2081,Z2081⟩,⟨Z3433,(R Z7136 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z652,Z4741,Z652,Z652⟩,⟨(R Z1574 u29 29),(R (R (R Z5531 u29 29) u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2336,(R u61 Z6519 61),Z2336,Z2336⟩,⟨Z3656,(R Z7290 u116 116),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37067 ok37067)
