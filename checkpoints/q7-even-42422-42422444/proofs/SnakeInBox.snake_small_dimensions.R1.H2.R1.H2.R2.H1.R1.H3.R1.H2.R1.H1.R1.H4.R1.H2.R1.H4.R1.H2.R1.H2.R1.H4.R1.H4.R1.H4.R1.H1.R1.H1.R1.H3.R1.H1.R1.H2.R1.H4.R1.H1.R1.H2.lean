import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s37237 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260743) (lf 6493929528659879837704) (lf 155653)) (node (lf 10537361557) (lf 119860189790219) (lf 909828290939273254) (lf 10537361557)) (node (lf 12416622745) (lf 119857237196828) (lf 12416622745) (lf 12416622745)) (node (lf 14967070923) (lf 1026926274868330560) (lf 14967070923) (lf 14967070923))) (node (node (lf 13490004101) (lf 3219847) (lf 7305631306099873546252) (lf 13490004101)) (node (lf 1351717) (lf 131950455947360) (lf 7969885257028256448574) (lf 1351717)) (node (lf 5033746499) (lf 1035922479141011500) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 1117004865827684428) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715085) (lf 1035913683047514123) (lf 7305766418486741418004) (lf 10805715085)) (node (lf 129204361732267) (lf 1053942378563813400) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564335817) (lf 1035926877187522612) (lf 14564335817) (lf 14564335817)) (node (lf 2023603) (lf 17047568602) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 864791193073483830) (lf 7305658335394219212826) (lf 1253401)) (node (lf 12953460909) (lf 7379472334386467536924) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192783) (lf 109963645730888) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293463) (lf 111061009776666) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3178833) (lf 7969732104954111623176) (lf 1597575)) (node (lf 6375858207) (lf 112156629106699) (lf 891813892698193962) (lf 6375858207)) (node (lf 855786745484361882) (lf 1144039660147474460) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1576312652513787934) (lf 1053967670015983680) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 80999653353768227677749252) (lf 702645106632753163) (lf 909828289194442764) (lf 80999653353768227677749252)) (node (lf 125906229436579) (lf 1080990363466727526) (lf 125906229436579) (lf 125906229436579)) (node (lf 6778593349) (lf 1144039661221216300) (lf 6778593349) (lf 6778593349)) (node (lf 1974473) (lf 1144040762880344140) (lf 1974473) (lf 1974473))) (node (node (lf 12013707411) (lf 864785690750451723) (lf 8781623037976501747732) (lf 12013707411)) (node (lf 26941055082509) (lf 1053947876122034200) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 139650057109556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 25233924184) (lf 9150621013826612281444) (lf 25233924184) (lf 25233924184))) (node (node (lf 119307280507029) (lf 109963645616135) (lf 828752502127362080) (lf 119307280507029)) (node (lf 12282388643) (lf 1053941279320604700) (lf 12282388643) (lf 12282388643)) (node (lf 941365585509941392) (lf 139651668459596) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211553) (lf 118758396592166) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 7969849198544423469064) (lf 2483200005)) (node (lf 53328528777241) (lf 125353386082390) (lf 7674737344151785357360) (lf 53328528777241)) (node (lf 140200686117023) (lf 9150395803058917769260) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457250336) (lf 8855355999663247949896) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 253963) (lf 1026904286984699928) (lf 7969669061156398088212) (lf 253963)) (node (lf 10847144912192639614982) (lf 139654620708875) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 1026922981702271028) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735787) (lf 131948912312406) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3557007381) (lf 819754091852234763) (lf 7969741119849947774998) (lf 3557007381)) (node (lf 4228259887) (lf 8855355973274968883224) (lf 4228259887) (lf 4228259887)) (node (lf 13758980293) (lf 1026922981836488758) (lf 13758980293) (lf 13758980293)) (node (lf 3195139) (lf 81372987424776) (lf 3195139) (lf 3195139))) (node (node (lf 7969822186296669536392) (lf 15704997899) (lf 999900283084193824) (lf 7969822186296669536392)) (node (lf 1499191) (lf 1116994972639232028) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 131953878499424) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391789) (lf 108864805060676) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3342703) (lf 7453151215494289850380) (lf 319495)) (node (lf 725166411895472272) (lf 126458468032614) (lf 909835988728627270) (lf 725166411895472272)) (node (lf 175926223028272) (lf 981890283426283564) (lf 175926223028272) (lf 175926223028272)) (node (lf 195719848296484) (lf 1080973869248675912) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433759) (lf 864776899422322716) (lf 7305658332095684329492) (lf 1433759)) (node (lf 12416589989) (lf 774702705234247704) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 8412616116499787612212) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762365821102) (lf 139654083772502) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47830433718291) (lf 1026919680147488820) (lf 8191210135125922136086) (lf 47830433718291)) (node (lf 1450033) (lf 1035911484024815640) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 1117012566570106934) (lf 6375989319) (lf 6375989319)) (node (lf 3195149) (lf 108861046964236) (lf 3195149) (lf 3195149))) (node (node (lf 8043618171440365453450) (lf 119859652853771) (lf 828759099465662500) (lf 8043618171440365453450)) (node (lf 9076653869361651925142) (lf 8855337961075482624028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120967257) (lf 139654621249656) (lf 8120967257) (lf 8120967257)) (node (lf 3408183) (lf 5534689829625983565832) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 7674521149379438624776) (lf 548875)) (node (lf 10805813389) (lf 1026930675263766600) (lf 7305766428382346068006) (lf 10805813389)) (node (lf 16711688377) (lf 1080983767806246940) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 139650862334016) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 7379382255801213173892) (lf 85770966892555) (lf 828752500785184780) (lf 7379382255801213173892)) (node (lf 55528894341157) (lf 17046757472) (lf 7969930296323065118788) (lf 55528894341157)) (node (lf 15235326147) (lf 119858310938668) (lf 15235326147) (lf 15235326147)) (node (lf 1892581) (lf 1080983771027472460) (lf 1892581) (lf 1892581))) (node (node (lf 11879456905) (lf 1080949681536499740) (lf 7453367392674450538516) (lf 11879456905)) (node (lf 129204361715875) (lf 119859250921496) (lf 129204361715875) (lf 129204361715875)) (node (lf 12175202411205714526218) (lf 139650057027636) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135255098540210) (lf 1035953265466703968) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 18143619768329) (lf 100064618528822) (lf 891813891624452122) (lf 18143619768329)) (node (lf 132504104607917) (lf 8412490002516081475612) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 1035937877941076040) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162395) (lf 12349341728) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3391829) (lf 7969759126551875895304) (lf 1335443)) (node (lf 14966595743) (lf 1035940071326973963) (lf 1071957877793341482) (lf 14966595743)) (node (lf 11732417495893667069982) (lf 1117021360918298652) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202699612319) (lf 1053968769527627840) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 95117487743109) (lf 102264783036440) (lf 7969876222341210996748) (lf 95117487743109)) (node (lf 12148056197) (lf 1117019160754192486) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311491) (lf 1144050656337657900) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407411765419) (lf 1144046260438564940) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161207443) (lf 918828891312324652) (lf 6125039690877872898070) (lf 14161207443)) (node (lf 1351106279510409228) (lf 7527172385566955733016) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921869) (lf 9150611980239078457396) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905708208312) (lf 139653682069604) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 88520954912905) (lf 112162669387852) (lf 7674593220167616217120) (lf 88520954912905)) (node (lf 6863008549520194945170) (lf 837769596718465052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080978823225868432) (lf 15704997974) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3227941) (lf 108863462883376) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 7969876220142187741192) (lf 10000343173)) (node (lf 53330676293649) (lf 15704178699) (lf 8191327243009885143088) (lf 53330676293649)) (node (lf 140200551866543) (lf 1053942379905990700) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772459235) (lf 128656282927176) (lf 15772459235) (lf 15772459235))) (node (node (lf 81605370723245044590002182) (lf 1080947482513244184) (lf 828750302298767380) (lf 81605370723245044590002182)) (node (lf 12282355879) (lf 7379400274593406222360) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 7379562419573154644020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735759) (lf 128658162090070) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516339626131) (lf 864790093561856052) (lf 7674638250666331865110) (lf 99516339626131)) (node (lf 4228243495) (lf 83569326866456) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 981890284097372214) (lf 114912724033677) (lf 114912724033677)) (node (lf 3350935) (lf 93467615510536) (lf 3350935) (lf 3350935))) (node (node (lf 10404098780955983101962) (lf 131953878720624) (lf 7969885240535582031904) (lf 10404098780955983101962)) (node (lf 170428463505430) (lf 981890282352541724) (lf 170428463505430) (lf 170428463505430)) (node (lf 1777753) (lf 128658162794596) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 118760544075846) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3482023) (lf 6124994649384040972300) (lf 1368199)) (node (lf 864779649611399312) (lf 131956026204272) (lf 1071965575314260038) (lf 864779649611399312)) (node (lf 175926222913568) (lf 981894681472860204) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 9150611991234194735176) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 900805696709787676) (lf 828755799856988180) (lf 1187857)) (node (lf 1515685) (lf 1144008873553002520) (lf 1515685) (lf 1515685)) (node (lf 48933703852101) (lf 1144024268595068980) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856716849) (lf 131956025983072) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447049751) (lf 128654940471303) (lf 7674737329858134196246) (lf 47832447049751)) (node (lf 62125695672337) (lf 139648178061336) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448519) (lf 1080992565644099638) (lf 14027448519) (lf 14027448519)) (node (lf 3211535) (lf 108861583835156) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 1035933474257109003) (lf 891813892295540772) (lf 18143888236557)) (node (lf 106115288719541) (lf 8412634117704157593628) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901657) (lf 900825485033406528) (lf 8120901657) (lf 8120901657)) (node (lf 3277119) (lf 6493920521460625080328) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 7969687068957837836296) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 1080973870792310856) (lf 7453376409769309945894) (lf 2214846487)) (node (lf 105015911276715) (lf 128653330219036) (lf 105015911276715) (lf 105015911276715)) (node (lf 999919527894007962) (lf 1080983770222166080) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 352267) (lf 112159246352395) (lf 7969759128750899150860) (lf 352267)) (node (lf 10773348923200854310916) (lf 128658162376804) (lf 8191327255104513048646) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 1080983768879988780) (lf 14161633475) (lf 14161633475)) (node (lf 16712081637) (lf 128656551444556) (lf 16712081637) (lf 16712081637))) (node (node (lf 14027202705) (lf 1116978478823964700) (lf 7453376399873705295892) (lf 14027202705)) (node (lf 8633859947400709554314) (lf 1116994972370796568) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509478091) (lf 128657491656756) (lf 129206509478091) (lf 129206509478091)) (node (lf 17114783975) (lf 139653278367840) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945329673) (lf 1035927978913873974) (lf 999900282681540634) (lf 48929945329673)) (node (lf 16174686353) (lf 1144008873821437980) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298487312) (lf 139651400024136) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3293467) (lf 130852622024736) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3539285) (lf 855785093397463048) (lf 1089541)) (node (lf 12819095703) (lf 1117004866834595916) (lf 882806693846089776) (lf 12819095703)) (node (lf 106115691405495) (lf 1144050655263916060) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144036915530023070) (lf 1117021363334217792) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 112711552835717) (lf 900803497418096664) (lf 7969930265536739541004) (lf 112711552835717)) (node (lf 125906229502117) (lf 136355146424440) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 8412535051706494795828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 129207784521898) (lf 126458467762262) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1220629) (lf 1026915282100977708) (lf 7453205264187376533526) (lf 1220629)) (node (lf 97318390243469) (lf 8412616101106624823320) (lf 97318390243469) (lf 97318390243469)) (node (lf 12248998395249496195084) (lf 1080992565509881908) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773386943) (lf 1117021365884354662) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 119309428007061) (lf 14631256199) (lf 7305703374689027883040) (lf 119309428007061)) (node (lf 169328347742228) (lf 8412535038512355262492) (lf 169328347742228) (lf 169328347742228)) (node (lf 22817734724) (lf 14631256160) (lf 22817734724) (lf 22817734724)) (node (lf 3260711) (lf 13154844740) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 7969903241739952013320) (lf 11074117765)) (node (lf 88521357631641) (lf 136348770959446) (lf 972881985465417790) (lf 88521357631641)) (node (lf 7084410014100092207262) (lf 119859251085356) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504007363) (lf 119860189986888) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 774704906874748956) (lf 8191075026037589147668) (lf 1433745)) (node (lf 11879637157) (lf 1053928084912439320) (lf 11879637157) (lf 11879637157)) (node (lf 927851487757353094) (lf 8412580087702768582708) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407411994799) (lf 128658296324182) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516339626117) (lf 918833285130780683) (lf 891813891356016662) (lf 99516339626117)) (node (lf 12819243183) (lf 1116976278525362200) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 9150485880549023481910) (lf 1695823) (lf 1695823)) (node (lf 3547567) (lf 114358336749576) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 17047175175) (lf 7969930276531855818784) (lf 102814874558611)) (node (lf 105015777091735) (lf 9150449837458353291292) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401625) (lf 128658297012326) (lf 5973401625) (lf 5973401625)) (node (lf 3309873) (lf 118761215164496) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 8781325796003048243212) (lf 40133852274697)) (node (lf 12013838499) (lf 17047437319) (lf 972891881070067792) (lf 12013838499)) (node (lf 106115624272048) (lf 1144024268058198060) (lf 106115624272048) (lf 106115624272048)) (node (lf 196819494158374) (lf 1117021363871088712) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 5435957261) (lf 85767678558219) (lf 7674638249566820237332) (lf 5435957261)) (node (lf 1515657) (lf 981883685014241304) (lf 1515657) (lf 1515657)) (node (lf 12101460473106039095364) (lf 8412634130898297126964) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 202317723467824) (lf 128658163056740) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 84023517546408279781031942) (lf 1080962874132037643) (lf 8191291199919214952470) (lf 84023517546408279781031942)) (node (lf 11216124835161333678096) (lf 1144039659879039000) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972619) (lf 105565599219776) (lf 14966972619) (lf 14966972619)) (node (lf 3326223) (lf 91269531746326) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635348) (lf 1116998269764829248) (lf 7969876235535350530084) (lf 1279039888305635348)) (node (lf 12953526455) (lf 1144026466007744540) (lf 12953526455) (lf 12953526455)) (node (lf 66526426767385) (lf 9150485886046581620800) (lf 66526426767385) (lf 66526426767385)) (node (lf 3440961) (lf 7305577260705321746440) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 8191075019440519381000) (lf 1335429)) (node (lf 4228112411) (lf 112159246434380) (lf 8191327237512327004198) (lf 4228112411)) (node (lf 104466155454634) (lf 8486529180390187106332) (lf 104466155454634) (lf 104466155454634)) (node (lf 14631403676) (lf 128655746138176) (lf 14631403676) (lf 14631403676))) (node (node (lf 1400971) (lf 131950455947275) (lf 7969786150348663422988) (lf 1400971)) (node (lf 12148056227) (lf 1117018060974129252) (lf 12148056227) (lf 12148056227)) (node (lf 55530505150531) (lf 128654403960876) (lf 55530505150531) (lf 55530505150531)) (node (lf 2040037) (lf 8855464088253328293964) (lf 2040037) (lf 2040037))) (node (node (lf 1812111379) (lf 810742494416699403) (lf 7674755343157132083220) (lf 1812111379)) (node (lf 1417261) (lf 864774697110732824) (lf 1417261) (lf 1417261)) (node (lf 120410416439491) (lf 1026919677798645812) (lf 120410416439491) (lf 120410416439491)) (node (lf 2039929) (lf 17047568480) (lf 2039929) (lf 2039929))) (node (node (lf 10330573015638421438472) (lf 139650190983175) (lf 7453376403172240179226) (lf 10330573015638421438472)) (node (lf 12550840499) (lf 981883685282676764) (lf 12550840499) (lf 12550840499)) (node (lf 114912724066449) (lf 1026932877709574220) (lf 114912724066449) (lf 114912724066449)) (node (lf 3473693) (lf 118758262374436) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3293535) (lf 936849886690279432) (lf 4630585349)) (node (lf 1318945) (lf 14630436875) (lf 999900284157935664) (lf 1318945)) (node (lf 106115691372719) (lf 981883686356418604) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332689952801) (lf 918844280918343752) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046280383705464964) (lf 119856969080856) (lf 828744804740546580) (lf 7527046280383705464964)) (node (lf 56628540137507) (lf 1117024658043895920) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026932878649892996) (lf 918836590645182516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13503521126143398363182) (lf 17047437398) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004497941) (lf 1116987274648551468) (lf 828752501456273430) (lf 29139004497941)) (node (lf 95119165653132) (lf 1144024266716020760) (lf 95119165653132) (lf 95119165653132)) (node (lf 1495239061920055308) (lf 1144050656874528820) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203706269886) (lf 139654084771952) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 119309428007049) (lf 125356808921188) (lf 891813892027105312) (lf 119309428007049)) (node (lf 101167217918100) (lf 119859250954268) (lf 101167217918100) (lf 101167217918100)) (node (lf 186922882859028) (lf 136354073100408) (lf 186922882859028) (lf 186922882859028)) (node (lf 3195179) (lf 14497022040) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 8781623031379431981064) (lf 13221798021)) (node (lf 106113677893785) (lf 14630518795) (lf 936856486981271620) (lf 106113677893785)) (node (lf 9371810785588483047582) (lf 1080966176693944364) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876069) (lf 1117012567778066504) (lf 1876069) (lf 1876069))) (node (node (lf 1695883) (lf 819740903148535836) (lf 7674584206371291693076) (lf 1695883)) (node (lf 11879637129) (lf 7084324427007554584600) (lf 11879637129) (lf 11879637129)) (node (lf 1035941177349128326) (lf 7527172400960118521908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452463) (lf 131957099724886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810731505810817156) (lf 119858847449095) (lf 999900282413105174) (lf 810731505810817156)) (node (lf 16040452267) (lf 128657491427352) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 128655074967606) (lf 7449747535) (lf 7449747535)) (node (lf 3260681) (lf 87970325725196) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 900825487650652224) (lf 7305658340891777351716) (lf 120409073868947)) (node (lf 105015642742935) (lf 981894680399118364) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 136355146842232) (lf 66526426882121) (lf 66526426882121)) (node (lf 3473717) (lf 5460866824533992112136) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205143286557491204) (lf 3473785) (lf 7010456379322219577356) (lf 9740205143286557491204)) (node (lf 15235080355) (lf 125353386082400) (lf 1071975470918910040) (lf 15235080355)) (node (lf 106115221553312) (lf 9150503889449974857772) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040911015) (lf 1144050658216706120) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288604689) (lf 1026906483658555399) (lf 909828289731313684) (lf 3288604689)) (node (lf 10994466657705893576714) (lf 1053941279052169240) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14564270279) (lf 1144026467618357300) (lf 14564270279) (lf 14564270279)) (node (lf 16174948529) (lf 1117019166055792742) (lf 16174948529) (lf 16174948529))) (node (node (lf 711652314142883974) (lf 139650057429044) (lf 7453205266386399789082) (lf 711652314142883974)) (node (lf 132503030849709) (lf 139653681446936) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 128655746875456) (lf 16040845519) (lf 16040845519)) (node (lf 3162391) (lf 114359276273686) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 918844284206678088) (lf 7305703377987562766374) (lf 88521223397525)) (node (lf 16711622839) (lf 128653330137116) (lf 16711622839) (lf 16711622839)) (node (lf 16644776088) (lf 8412634137495366893632) (lf 16644776088) (lf 16644776088)) (node (lf 3547567) (lf 8191020976244990836744) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 828744803935240200) (lf 286725)) (node (lf 10537361549) (lf 119860190339144) (lf 936849888703545382) (lf 10537361549)) (node (lf 16711622837) (lf 1026940572277702684) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 1035933474257289280) (lf 14967070875) (lf 14967070875))) (node (node (lf 10268844169) (lf 3416479) (lf 7674566187574735667212) (lf 10268844169)) (node (lf 29140078338083) (lf 136348502524000) (lf 7969930293024530235454) (lf 29140078338083)) (node (lf 13356277955) (lf 128654403878956) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 119860458422348) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879456909) (lf 128653330538524) (lf 7674701299961603538964) (lf 11879456909)) (node (lf 102815948431523) (lf 900822190256619544) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270217) (lf 128654940749876) (lf 14564270217) (lf 14564270217)) (node (lf 1859795) (lf 1117024663613931632) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 900819985864507399) (lf 828755800259641370) (lf 18143619768341)) (node (lf 11879686289) (lf 7527046286976412385308) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 119860190724168) (lf 53331750395977) (lf 53331750395977)) (node (lf 3408153) (lf 118757591285786) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3211601) (lf 828753600028393480) (lf 1204363)) (node (lf 10805829787) (lf 1026932874287022156) (lf 909828291207708714) (lf 10805829787)) (node (lf 1564735) (lf 1053968767111708700) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 8855464081656258527296) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 81000833945388945089052676) (lf 774702707851493400) (lf 936849886958714892) (lf 81000833945388945089052676)) (node (lf 12148121765) (lf 1080990361923141643) (lf 12148121765) (lf 12148121765)) (node (lf 6778626117) (lf 9150620983040286703660) (lf 6778626117) (lf 6778626117)) (node (lf 2040009) (lf 1117021364139524172) (lf 2040009) (lf 2040009))) (node (node (lf 14161191059) (lf 900814492534374444) (lf 828747003898052630) (lf 14161191059)) (node (lf 1351106279510458404) (lf 8855301930079440338968) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058124478226456714) (lf 8486529193584326639668) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16712130777) (lf 1144040764490956900) (lf 16712130777) (lf 16712130777))) (node (node (lf 88520954929289) (lf 109963646132296) (lf 7969732118148251156512) (lf 88520954929289)) (node (lf 12282388627) (lf 8855247889082935050268) (lf 12282388627) (lf 12282388627)) (node (lf 8855378520966094717072) (lf 12483035222) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3244321) (lf 12349423658) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 8191210127429340741640) (lf 4630683653)) (node (lf 53330676293661) (lf 126452897726550) (lf 7969885249331675054128) (lf 53330676293661)) (node (lf 105015911309487) (lf 1144013272941756460) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738332016672) (lf 9150503904843137646664) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 385035) (lf 1035911486239457304) (lf 8191029990041315360788) (lf 385035)) (node (lf 10847144912193109417990) (lf 6346382606463792283672) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687883331) (lf 128655344173108) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192090831) (lf 136347495694422) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3556941829) (lf 102266662084660) (lf 828755799991205910) (lf 3556941829)) (node (lf 7449485359) (lf 9150503878454858579992) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 128655344189494) (lf 112713566560397) (lf 112713566560397)) (node (lf 3227907) (lf 82472499068936) (lf 3227907) (lf 3227907))) (node (node (lf 7969822190145161576584) (lf 15704998027) (lf 1071957877122252832) (lf 7969822190145161576584)) (node (lf 34638307581975) (lf 139650460254236) (lf 34638307581975) (lf 34638307581975)) (node (lf 1540282755513507910) (lf 136351925076064) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3440941) (lf 114362363281476) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3408241) (lf 7674512144379207122956) (lf 581639)) (node (lf 864779649745649816) (lf 126458467762187) (lf 936857586492899398) (lf 864779649745649816)) (node (lf 175926223028256) (lf 1053947877464211500) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789637) (lf 1117002666804510792) (lf 15369789637) (lf 15369789637))) (node (node (lf 1695903) (lf 864776894657298443) (lf 7674593213570546450452) (lf 1695903)) (node (lf 11879620745) (lf 1053936881005592600) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852103) (lf 1053952276047659060) (lf 48933703852103) (lf 48933703852103)) (node (lf 9372026984762097385646) (lf 139654620708950) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 30238650343447) (lf 1026919677798285323) (lf 7305793441184017317910) (lf 30238650343447)) (node (lf 62125695688749) (lf 128653061783576) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731143) (lf 128655075049526) (lf 7449731143) (lf 7449731143)) (node (lf 3244301) (lf 114358605185036) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539877081226) (lf 1026926277217255488) (lf 7305703376888051138596) (lf 8043618172539877081226)) (node (lf 9076626847213796245654) (lf 9150485866255372320796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288921) (lf 7527172407557188288576) (lf 6510288921) (lf 6510288921)) (node (lf 3522871) (lf 5903624711100845686792) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3490121) (lf 7969669054559328321544) (lf 286739)) (node (lf 10537312397) (lf 1035937874518523976) (lf 8191210143922015158310) (lf 10537312397)) (node (lf 136902151184537) (lf 1117012564825276444) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066907) (lf 119859653115968) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1138699) (lf 98965106622475) (lf 7969732107153134878732) (lf 1138699)) (node (lf 55528357404677) (lf 17046790240) (lf 8781623064364780814404) (lf 55528357404677)) (node (lf 13624729795) (lf 1026940573351444524) (lf 13624729795) (lf 13624729795)) (node (lf 1974503) (lf 1117012568046501964) (lf 1974503) (lf 1974503))) (node (node (lf 14026940553) (lf 1080949679992307723) (lf 7674728321559367811092) (lf 14026940553)) (node (lf 129205167055019) (lf 102264782716952) (lf 129205167055019) (lf 129205167055019)) (node (lf 1486229663507824650) (lf 119858847809588) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 17114800375) (lf 128658162090080) (lf 17114800375) (lf 17114800375))) (node (node (lf 48930482233367) (lf 119858982346806) (lf 909828290133966874) (lf 48930482233367)) (node (lf 132503030833297) (lf 8486276978811053899804) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843385361) (lf 128656283746376) (lf 62127843385361) (lf 62127843385361)) (node (lf 3195163) (lf 108862389141536) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3424597) (lf 828759097586614280) (lf 1597587)) (node (lf 10671579287) (lf 128656551764044) (lf 7674737340853250474026) (lf 10671579287)) (node (lf 1432179870104207390) (lf 139653681479708) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 139652943790286) (lf 9150620994035402981440) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 95118293082253) (lf 102264782127115) (lf 7674737324360576057356) (lf 95118293082253)) (node (lf 15369412773) (lf 139653412872294) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 837769598329077812) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857656139978) (lf 1144050658485141580) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12013756563) (lf 119858311258156) (lf 6493974572352735019030) (lf 12013756563)) (node (lf 97318390292645) (lf 900803494129762328) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1144039661758087220) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204310388959) (lf 9150666049822886068324) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 101715631349909) (lf 112162668904459) (lf 7969741125347505913888) (lf 101715631349909)) (node (lf 1482805) (lf 7379517370382741323804) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 131953878499414) (lf 14698569923) (lf 14698569923)) (node (lf 3162407) (lf 114361021104176) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 7674737322161552801800) (lf 11074084997)) (node (lf 87045020344130017658339344) (lf 131950455947350) (lf 882809992917844030) (lf 87045020344130017658339344)) (node (lf 140200551866527) (lf 1144014372453400620) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789635) (lf 1080973869248593992) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187979) (lf 1116976279532273688) (lf 7305631310497920057364) (lf 1187979)) (node (lf 15503581351) (lf 702645111196188696) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 7527136372163099492404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203907735727) (lf 1080989262411497558) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657349) (lf 864790088797028363) (lf 7969786155846221561878) (lf 86321931657349)) (node (lf 7449468967) (lf 1026904284635775000) (lf 7449468967) (lf 7449468967)) (node (lf 14027432077) (lf 1053947878135300150) (lf 14027432077) (lf 14027432077)) (node (lf 3449251) (lf 12349145096) (lf 3449251) (lf 3449251))) (node (node (lf 1270030489893355530) (lf 136351925198968) (lf 8191246169420499304480) (lf 1270030489893355530)) (node (lf 170427993604118) (lf 8412580074508629049372) (lf 170427993604118) (lf 170427993604118)) (node (lf 6510288983) (lf 1080989267377651812) (lf 6510288983) (lf 6510288983)) (node (lf 3211569) (lf 130855172161606) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3506545) (lf 828744804203675660) (lf 1630343)) (node (lf 2617548835) (lf 136354072682616) (lf 936859785516154954) (lf 2617548835)) (node (lf 106115691389089) (lf 1053952275510788140) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 1144039663100264520) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 918820094950866972) (lf 828759098391920660) (lf 1140957193)) (node (lf 1351817) (lf 7379508360984463310872) (lf 1351817) (lf 1351817)) (node (lf 44535120437257) (lf 918833285802065972) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713616) (lf 136354072559712) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84022336846697872777953286) (lf 128654940471307) (lf 7969885235038023893014) (lf 84022336846697872777953286)) (node (lf 62126769446929) (lf 1053967667331629080) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966989007) (lf 1117021362663129142) (lf 14966989007) (lf 14966989007)) (node (lf 3244303) (lf 114359142055956) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 128655746457664) (lf 936849888569327652) (lf 15944730714125)) (node (lf 12416639157) (lf 1053954473460334620) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769417) (lf 8412616123096857378880) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309887) (lf 828743704423596040) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 828750301493461000) (lf 1106053)) (node (lf 4228128799) (lf 1117002667811340360) (lf 7674737338654227218470) (lf 4228128799)) (node (lf 105015911276699) (lf 1080949679992864796) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794253) (lf 1117012567241195584) (lf 1794253) (lf 1794253))) (node (node (lf 614411) (lf 9060401163) (lf 828759097855049740) (lf 614411)) (node (lf 10773348927598900822020) (lf 128658162089995) (lf 8781623065464292442182) (lf 10773348927598900822020)) (node (lf 15235375299) (lf 1117012565899018284) (lf 15235375299) (lf 15235375299)) (node (lf 16175112393) (lf 1117004865827766348) (lf 16175112393) (lf 16175112393))) (node (node (lf 7674638256168252833928) (lf 139648446816284) (lf 7674737328758622568468) (lf 7674638256168252833928)) (node (lf 8633913991695816810634) (lf 139650460221464) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410282221763) (lf 1080983769416859700) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114783927) (lf 1117019159478976608) (lf 17114783927) (lf 17114783927))) (node (node (lf 48930482233353) (lf 1035927976698888203) (lf 1071957876719599642) (lf 48930482233353)) (node (lf 132504104607889) (lf 7379508363183486566428) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912858317001) (lf 112162668986444) (lf 114912858317001) (lf 114912858317001)) (node (lf 3326235) (lf 107763145932836) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3359063) (lf 882806691161735176) (lf 872488965)) (node (lf 14966579351) (lf 1117004865827602443) (lf 891813893100847152) (lf 14966579351)) (node (lf 106115691405487) (lf 7379508371979579588652) (lf 106115691405487) (lf 106115691405487)) (node (lf 139652943691934) (lf 139653681774656) (lf 139652943691934) (lf 139652943691934))) (node (node (lf 112711552966797) (lf 918817895927611416) (lf 5903633724897170210836) (lf 112711552966797)) (node (lf 125905692565637) (lf 136355146301451) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 1053942380442861620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071985919098699946) (lf 15705260118) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1677893651) (lf 1026915279751708683) (lf 7674566193072293806102) (lf 1677893651)) (node (lf 96768634470564) (lf 1053952274168610840) (lf 96768634470564) (lf 96768634470564)) (node (lf 12248998395249496195084) (lf 1117021362528911412) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140204243271902) (lf 9150666050922397696102) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 101715631349897) (lf 14631256075) (lf 7969786161343779700768) (lf 101715631349897)) (node (lf 101716973740181) (lf 1053942378832248860) (lf 101716973740181) (lf 101716973740181)) (node (lf 22817734676) (lf 125358956822628) (lf 22817734676) (lf 22817734676)) (node (lf 3309863) (lf 13289062470) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 7969930263337716285448) (lf 13221601413)) (node (lf 106113677910173) (lf 17046757462) (lf 1071961177267748926) (lf 106113677910173)) (node (lf 9371810785588751548590) (lf 102266124894252) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15504007331) (lf 1026940575230492744) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 774704900767711243) (lf 6125057704176870785044) (lf 1695889)) (node (lf 12416508069) (lf 8855139800492854706200) (lf 12416508069) (lf 12416508069)) (node (lf 8486430125394151096454) (lf 1053947878001082420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773485263) (lf 1080990361923141718) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6641530511650192507012) (lf 918833289358835764) (lf 909828289865531414) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 139648177979416) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 1053954475205165110) (lf 5436465227) (lf 5436465227)) (node (lf 3178761) (lf 118756383326216) (lf 3178761) (lf 3178761))) (node (node (lf 120409073885339) (lf 17047175303) (lf 8781587015776552484896) (lf 120409073885339)) (node (lf 135802505339063) (lf 1144019868937879580) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348809) (lf 1117019163908309094) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375413) (lf 122059750096976) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 5903651734897633214476) (lf 9739988966106397196292)) (node (lf 15235063971) (lf 17047437447) (lf 999913478834339920) (lf 15235063971)) (node (lf 106115624272032) (lf 981896880496148524) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040911075) (lf 139653681840200) (lf 16040911075) (lf 16040911075))) (node (node (lf 2214731785) (lf 119857237516316) (lf 7969786154746709934100) (lf 2214731785)) (node (lf 828759099600830600) (lf 810731502253277208) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101460473106039078920) (lf 1053954475070947380) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175194321) (lf 1080989269525135460) (lf 16175194321) (lf 16175194321))) (node (node (lf 100615582834835) (lf 1080962875944468532) (lf 8781623039076013375510) (lf 100615582834835)) (node (lf 11216124835161333661712) (lf 9150620972045170425880) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040714443) (lf 119859653853248) (lf 16040714443) (lf 16040714443)) (node (lf 3178773) (lf 12349259798) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305635340) (lf 1116998268757737483) (lf 7674737337554715590692) (lf 1279039888305635340)) (node (lf 106115288719513) (lf 119857237114908) (lf 106115288719513) (lf 106115288719513)) (node (lf 136903761928345) (lf 1144024269400375360) (lf 136903761928345) (lf 136903761928345)) (node (lf 3473729) (lf 7453151213295266594824) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 828752500516749320) (lf 1597573)) (node (lf 6375596059) (lf 112155958018059) (lf 828759099868315690) (lf 6375596059)) (node (lf 104466155454618) (lf 1053967667600064540) (lf 104466155454618) (lf 104466155454618)) (node (lf 1826911) (lf 1116998268757999680) (lf 1826911) (lf 1826911))) (node (node (lf 1663115) (lf 136348502523915) (lf 855785093665898508) (lf 1663115)) (node (lf 15369281699) (lf 1117018059967332363) (lf 15369281699) (lf 15369281699)) (node (lf 6778560579) (lf 1116987273641721900) (lf 6778560579) (lf 6778560579)) (node (lf 1876169) (lf 9150611993433217990732) (lf 1876169) (lf 1876169))) (node (node (lf 1812127763) (lf 102266124468235) (lf 7969930269934786052116) (lf 1812127763)) (node (lf 26941055131685) (lf 981890282084106264) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509461699) (lf 128654940831796) (lf 129206509461699) (lf 129206509461699)) (node (lf 25233924184) (lf 1117024657037197408) (lf 25233924184) (lf 25233924184))) (node (node (lf 88520954929301) (lf 139650191646774) (lf 7674737332057157451802) (lf 88520954929301)) (node (lf 12148170915) (lf 810733701276532764) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 128656552181836) (lf 132505178579089) (lf 132505178579089)) (node (lf 3490077) (lf 96768163708966) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 972878683709308936) (lf 1409392645)) (node (lf 35736342749209) (lf 9060483158) (lf 7305766433879904206896) (lf 35736342749209)) (node (lf 106115691372703) (lf 810742497369554988) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 981896882375196744) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046286980976582794) (lf 119856968171531) (lf 7010438369321756573716) (lf 7527046286980976582794)) (node (lf 56628540203047) (lf 1117024657037197323) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 102266661683252) (lf 1630279) (lf 1630279)) (node (lf 13503521126143398363182) (lf 125351037239382) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1946361877) (lf 1116987273641295883) (lf 7305649325995941199894) (lf 1946361877)) (node (lf 96768634421388) (lf 918817893310365720) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724082885) (lf 900822192269885494) (lf 114912724082885) (lf 114912724082885)) (node (lf 1148553160883421374) (lf 139654621642872) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6789122479188201341064) (lf 125356808634379) (lf 909828290536620064) (lf 6789122479188201341064)) (node (lf 828761849185206420) (lf 102265051152412) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232775721031) (lf 17047437498) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244331) (lf 14899675230) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3162479) (lf 828743704692031500) (lf 1105927)) (node (lf 106113677893777) (lf 125358956118023) (lf 972885284000301124) (lf 106113677893777)) (node (lf 9371806279240076607646) (lf 1116994973712973868) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 23891583044) (lf 139652608098376) (lf 23891583044) (lf 23891583044))) (node (node (lf 1302663) (lf 102265051471900) (lf 7969732111551181389844) (lf 1302663)) (node (lf 1450151) (lf 7379472332187444281368) (lf 1450151) (lf 1450151)) (node (lf 1646665) (lf 900818887292551220) (lf 1646665) (lf 1646665)) (node (lf 9372026984762366017742) (lf 136355146301526) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 810733704834072708) (lf 119858848129076) (lf 1071957876451164182) (lf 810733704834072708)) (node (lf 12819226791) (lf 1117012564556840984) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 119858982027318) (lf 5302214727) (lf 5302214727)) (node (lf 3293449) (lf 90169349013516) (lf 3293449) (lf 3293449))) (node (node (lf 6862900449933387776138) (lf 918839886160166976) (lf 828755800930730020) (lf 6862900449933387776138)) (node (lf 135802505322647) (lf 900805693824106524) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106505241) (lf 17047568570) (lf 48934106505241) (lf 48934106505241)) (node (lf 3506485) (lf 5903588682303826657288) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205143287027277830) (lf 3506553) (lf 7305604284502109274124) (lf 9740205143287027277830)) (node (lf 12013887651) (lf 126452897726560) (lf 7305793463174249873470) (lf 12013887651)) (node (lf 1597507) (lf 1144026467081486380) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 112156629188684) (lf 16577781959) (lf 16577781959))) (node (node (lf 5436088337) (lf 1026906486007955484) (lf 936849887495585812) (lf 5436088337)) (node (lf 1342096881098178570) (lf 9150395792063801491480) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 114912455598217) (lf 119858847727668) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507124760752) (lf 139653413552230) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 819738705199775878) (lf 139650056749067) (lf 7674566195271317061658) (lf 819738705199775878)) (node (lf 12953460911) (lf 9150666008041444212760) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 1116998273187381312) (lf 1712209) (lf 1712209)) (node (lf 3211543) (lf 118757322850326) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 109960223178824) (lf 855785095410728998) (lf 88521223397517)) (node (lf 12953526453) (lf 1080949679992782876) (lf 12953526453) (lf 12953526453)) (node (lf 136354006106264) (lf 9150503900445091135552) (lf 136354006106264) (lf 136354006106264)) (node (lf 3162439) (lf 8781316786604770230280) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 7010438362724686807048) (lf 548869)) (node (lf 88521223348365) (lf 109960223260744) (lf 972878685722574886) (lf 88521223348365)) (node (lf 136901614280857) (lf 1035947771532460060) (lf 136901614280857) (lf 136901614280857)) (node (lf 14698569931) (lf 128655746056256) (lf 14698569931) (lf 14698569931))) (node (node (lf 13490069641) (lf 3383707) (lf 7969714092754625363980) (lf 13490069641)) (node (lf 55528357404707) (lf 136347495694347) (lf 7674737355146901635140) (lf 55528357404707)) (node (lf 13624713411) (lf 1116987273641639980) (lf 13624713411) (lf 13624713411)) (node (lf 16711999717) (lf 1026940575498928204) (lf 16711999717) (lf 16711999717))) (node (node (lf 14026940557) (lf 128653329661963) (lf 7969849205141493235732) (lf 14026940557)) (node (lf 129204227498147) (lf 918836588766134296) (lf 129204227498147) (lf 129204227498147)) (node (lf 7969930299079227113608) (lf 1080962874132316212) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1859763) (lf 139654084640880) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 900819990092513334) (lf 828759098794573850) (lf 13745439023113)) (node (lf 16174686381) (lf 981879287236100124) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 109963645812808) (lf 62127843418185) (lf 62127843418185)) (node (lf 3490073) (lf 91270202834976) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335435) (lf 3342673) (lf 7305658325498614562824) (lf 1335435)) (node (lf 10805829783) (lf 1026932871938015243) (lf 936849888971980842) (lf 10805829783)) (node (lf 35738356211759) (lf 9150620974244193681436) (lf 35738356211759) (lf 35738356211759)) (node (lf 1576312102153994270) (lf 9150611986836148224064) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 81000834017446539126980612) (lf 810731504870522904) (lf 972878683977744396) (lf 81000834017446539126980612)) (node (lf 11611185285) (lf 1117019160485757030) (lf 11611185285) (lf 11611185285)) (node (lf 6778560517) (lf 1117021361992040492) (lf 6778560517) (lf 6778560517)) (node (lf 1117024664420122824) (lf 139653681872972) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10403111059) (lf 918828891043889196) (lf 7305604289999667413014) (lf 10403111059)) (node (lf 1351106279510458380) (lf 9150449835259330035736) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1679437) (lf 1053967669210677300) (lf 1679437) (lf 1679437)) (node (lf 16712130745) (lf 1080992568731107428) (lf 16712130745) (lf 16712130745))) (node (node (lf 101715631349911) (lf 109963645616139) (lf 828753601639006240) (lf 101715631349911)) (node (lf 12550824099) (lf 9150395794262824747036) (lf 12550824099) (lf 12550824099)) (node (lf 1080978823360118928) (lf 125356808634454) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3277089) (lf 12349472816) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 7305793433487435923464) (lf 4630814725)) (node (lf 35736342700049) (lf 126450683002891) (lf 7969930285327948841008) (lf 35736342700049)) (node (lf 105015911309471) (lf 7084369473998944649260) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401054597152) (lf 1144026468960534600) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 385055) (lf 1035911484024225803) (lf 828747003763834900) (lf 385055)) (node (lf 11745419427) (lf 837755302798655512) (lf 11745419427) (lf 11745419427)) (node (lf 56630687948871) (lf 1080966177230815284) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192090799) (lf 17046437974) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83417800140907063963435012) (lf 102266661404683) (lf 828759098526138390) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 1144026465739309080) (lf 3154468903) (lf 3154468903)) (node (lf 13758980237) (lf 1116994974384062518) (lf 13758980237) (lf 13758980237)) (node (lf 3293443) (lf 84671522357256) (lf 3293443) (lf 3293443))) (node (node (lf 7969822190145161560200) (lf 131953878687856) (lf 7969876233336327274528) (lf 7969822190145161560200)) (node (lf 1396149973036613654) (lf 7379562406379015110684) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1540282755513507862) (lf 17047175264) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3457325) (lf 118760409858116) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3441009) (lf 5682272791614206427148) (lf 1122439)) (node (lf 864779649745649808) (lf 15705260043) (lf 972886383511928902) (lf 864779649745649808)) (node (lf 1441187619047604256) (lf 9150449846254446313516) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369543845) (lf 139651399286856) (lf 15369543845) (lf 15369543845))) (node (node (lf 1695919) (lf 900805696441352220) (lf 7969741118750436147220) (lf 1695919)) (node (lf 1450149) (lf 8855211858086892765208) (lf 1450149) (lf 1450149)) (node (lf 44535120453641) (lf 8855337974269622157364) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372022478413690945710) (lf 125358956118112) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47832447000599) (lf 1035926879402246196) (lf 7969876227838769135638) (lf 47832447000599)) (node (lf 62126769446959) (lf 1080947480969609240) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449862223) (lf 1116992771199860790) (lf 7449862223) (lf 7449862223)) (node (lf 3293453) (lf 118756651761676) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 1026926274868150283) (lf 7969786163542802956324) (lf 1286173)) (node (lf 9076653869361651826838) (lf 1144024266984456220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 900825484362317888) (lf 8120901705) (lf 8120901705)) (node (lf 3162431) (lf 6051198663690790535176) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548883) (lf 3162443) (lf 8191029983444245594120) (lf 548883)) (node (lf 720662262378037388) (lf 1035937872303685643) (lf 7305793449980110340134) (lf 720662262378037388)) (node (lf 16711622809) (lf 139652607737884) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 1026940574693621824) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 106507) (lf 100064618266635) (lf 7305658327697637818380) (lf 106507)) (node (lf 10773132750418740527108) (lf 1035953267681312868) (lf 7969930297422576746566) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 1035947772606201900) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 139652608131148) (lf 2040039) (lf 2040039))) (node (node (lf 11879587985) (lf 1116978478555529244) (lf 7969876226739257507860) (lf 11879587985)) (node (lf 129205167022243) (lf 1026922979823222808) (lf 129205167022243) (lf 129205167022243)) (node (lf 1486230763019452426) (lf 1026940573888315444) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16712130791) (lf 1080989262411497568) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346057) (lf 100064618610742) (lf 936849887898239002) (lf 48929945346057)) (node (lf 12953460881) (lf 1053936881274028060) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192721) (lf 1080973874214862920) (lf 62128917192721) (lf 62128917192721)) (node (lf 3244315) (lf 114359947362336) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3473749) (lf 7305703361494888349704) (lf 1597603)) (node (lf 12819095707) (lf 128656551280651) (lf 7969885246033140170794) (lf 12819095707)) (node (lf 1432179870104141854) (lf 9150666010240467468316) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 122610177917086) (lf 1144040762075037760) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 112711552868493) (lf 102264783069208) (lf 7969885229540465754124) (lf 112711552868493)) (node (lf 15369281669) (lf 139653412601867) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 7379517383576880857140) (lf 125907840311429) (lf 125907840311429)) (node (lf 130857656139946) (lf 14630518870) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14161240211) (lf 119858310512651) (lf 828750302432985110) (lf 14161240211)) (node (lf 97318390292621) (lf 981894680130682904) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1053968768722321460) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204310388927) (lf 1144046262049177700) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 119307817394325) (lf 12483354710) (lf 8191102054232423186464) (lf 119307817394325)) (node (lf 20669964324) (lf 981884784794320924) (lf 20669964324) (lf 20669964324)) (node (lf 14698569875) (lf 136351925076054) (lf 14698569875) (lf 14698569875)) (node (lf 3211559) (lf 118759067680816) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 7969885227341442498568) (lf 13221568645)) (node (lf 87046200935750735069642768) (lf 136348502523990) (lf 891817192172601406) (lf 87046200935750735069642768)) (node (lf 140200551833775) (lf 918836590108311596) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789603) (lf 1117002666804428872) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187975) (lf 1116976279800709144) (lf 7674566191972782178324) (lf 1187975)) (node (lf 15503646887) (lf 8412417942723020161048) (lf 15503646887) (lf 15503646887)) (node (lf 113812943986883) (lf 981890283963154484) (lf 113812943986883) (lf 113812943986883)) (node (lf 140203773485287) (lf 1117018059967332438) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 99516339658901) (lf 900818890580885556) (lf 855785094336987158) (lf 99516339658901)) (node (lf 7449600047) (lf 128653061701656) (lf 7449600047) (lf 7449600047)) (node (lf 13758931085) (lf 900819986804178998) (lf 13758931085) (lf 13758931085)) (node (lf 3482023) (lf 108860778528776) (lf 3482023) (lf 3482023))) (node (node (lf 1270031589404983306) (lf 136351925075979) (lf 7674755349754201849888) (lf 1270031589404983306)) (node (lf 1396149973036613654) (lf 1053947876390469660) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 5973401673) (lf 1117018064396681316) (lf 5973401673) (lf 5973401673)) (node (lf 3244337) (lf 118760812511306) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3539313) (lf 7305586270103599759372) (lf 1122313)) (node (lf 2886000675) (lf 136354072559627) (lf 972888582535184458) (lf 2886000675)) (node (lf 106115691323553) (lf 8855337969871575646252) (lf 106115691323553) (lf 106115691323553)) (node (lf 196819964190790) (lf 9150620998433449492552) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 2214731789) (lf 918820090991050763) (lf 7231916391796985692180) (lf 2214731789)) (node (lf 1515697) (lf 7527082313574408159256) (lf 1515697) (lf 1515697)) (node (lf 48933166948361) (lf 981896881033019444) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713584) (lf 17047437408) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517438318590189256710) (lf 128654941184052) (lf 8191246163922941165590) (lf 84023517438318590189256710)) (node (lf 11215908654132681342992) (lf 8855464059666025971736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040730831) (lf 900825491073204288) (lf 16040730831) (lf 16040730831)) (node (lf 3260687) (lf 118757188632596) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 128655745875979) (lf 972878685588357156) (lf 18143888187405)) (node (lf 101717107974297) (lf 8855355975473992138780) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287234073) (lf 1053952276852965440) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 7010429355525432049672) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 7305631303900850290696) (lf 1138821)) (node (lf 6375612447) (lf 1117002666804314123) (lf 7969885243834116915238) (lf 6375612447)) (node (lf 105015911211163) (lf 1116978477548699676) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794205) (lf 139652608032832) (lf 1794205) (lf 1794205))) (node (node (lf 1155211) (lf 14630838283) (lf 7305703363693911605260) (lf 1155211)) (node (lf 10773348927599370608644) (lf 1080989263955099748) (lf 8191327260602071187536) (lf 10773348927599370608644)) (node (lf 8338874188302428700867) (lf 139652607868972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974501) (lf 139651667722316) (lf 1974501) (lf 1974501))) (node (node (lf 1204243) (lf 139648445939723) (lf 7969885233938512265236) (lf 1204243)) (node (lf 8633913990596238000266) (lf 7379562404179991855128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206375243971) (lf 1117012566435889204) (lf 129206375243971) (lf 129206375243971)) (node (lf 16577781943) (lf 139653412601952) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573015638421454868) (lf 1080963975187660854) (lf 7305793443383040573466) (lf 10330573015638421454868)) (node (lf 8855301943827497320592) (lf 7527082315773431414812) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178595533) (lf 119860459159628) (lf 132505178595533) (lf 132505178595533)) (node (lf 3391773) (lf 108862657576996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 891813890416492552) (lf 1409359877)) (node (lf 14966841503) (lf 1117004867103031372) (lf 936849889374634032) (lf 14966841503)) (node (lf 106115691405471) (lf 7527082324569524437036) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690018385) (lf 9150666030031676768320) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 6346382602072256233604) (lf 83571944112152) (lf 6051207677487115059220) (lf 6346382602072256233604)) (node (lf 8412526040113556504708) (lf 136355146457208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 9150404814656219037748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 131956025983062) (lf 1957999) (lf 1957999))) (node (node (lf 1946329107) (lf 128654403534859) (lf 7969714098252183502870) (lf 1946329107)) (node (lf 792728653582860428) (lf 8855337958876459368472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495239061920104460) (lf 139653681676340) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140204243271870) (lf 1144046262183395430) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 119307817394313) (lf 14631256203) (lf 8191147090228696973344) (lf 119307817394313)) (node (lf 99517816152213) (lf 900822190525055004) (lf 99517816152213) (lf 99517816152213)) (node (lf 186922882859028) (lf 15705260218) (lf 186922882859028) (lf 186922882859028)) (node (lf 3326247) (lf 13557497930) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 8191291192222633558024) (lf 11074183301)) (node (lf 106113677910169) (lf 14630518791) (lf 891820490707484740) (lf 106113677910169)) (node (lf 9371810785588751548574) (lf 1026922981165400108) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15772442819) (lf 128657491820616) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302667) (lf 810733703893778460) (lf 6493992585651732906004) (lf 1302667)) (node (lf 11208532105) (lf 9150287705672744402968) (lf 11208532105) (lf 11208532105)) (node (lf 1035937878814244998) (lf 9150449850652492824628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203773485231) (lf 1117019159478976598) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 702645114753925252) (lf 98965106901044) (lf 936849887629803542) (lf 702645114753925252)) (node (lf 11745452199) (lf 119856968761368) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 9150503894947532996662) (lf 5436465223) (lf 5436465223)) (node (lf 3211529) (lf 122054918258696) (lf 3211529) (lf 3211529))) (node (node (lf 102815008776339) (lf 17047175179) (lf 8781623044573571514400) (lf 102815008776339)) (node (lf 105015642841239) (lf 7527172387765978988572) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 139653413290086) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391797) (lf 122060286967896) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760533807327459983364) (lf 3424633) (lf 6125012663782550487052) (lf 79791760533807327459983364)) (node (lf 11476983971) (lf 17047437323) (lf 1071971072872398928) (lf 11476983971)) (node (lf 106115624206496) (lf 918828888426643500) (lf 106115624206496) (lf 106115624206496)) (node (lf 16577847527) (lf 9150666034429723279432) (lf 16577847527) (lf 16577847527))) (node (node (lf 3288473609) (lf 119857236639755) (lf 882806691967041556) (lf 3288473609)) (node (lf 1400875) (lf 8412526029114077249560) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 8855355988668131672116) (lf 13490512069) (lf 13490512069)) (node (lf 16175194289) (lf 1117018066544164964) (lf 16175194289) (lf 16175194289))) (node (node (lf 100615985504407) (lf 1116991672695062580) (lf 828750302701420570) (lf 100615985504407)) (node (lf 11879702701) (lf 1080992563630833688) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 105565599301696) (lf 14966972615) (lf 14966972615)) (node (lf 3195157) (lf 104463671476246) (lf 3195157) (lf 3195157))) (node (node (lf 1279038238836817932) (lf 139650862735424) (lf 7969885242734605287460) (lf 1279038238836817932)) (node (lf 136902151184567) (lf 85768350122012) (lf 136902151184567) (lf 136902151184567)) (node (lf 16644776136) (lf 981896881838325824) (lf 16644776136) (lf 16644776136)) (node (lf 3506497) (lf 7674512142180183867400) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 7231862342004387381256) (lf 1204359)) (node (lf 4228112407) (lf 119860458258443) (lf 7305703380186586021930) (lf 4228112407)) (node (lf 104466155389082) (lf 8855464061865049227292) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690001999) (lf 139650862415936) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1155085) (lf 17046757387) (lf 882806691430170636) (lf 1155085)) (node (lf 99517413499043) (lf 1117018061242564708) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167980613) (lf 139649520238636) (lf 5167980613) (lf 5167980613)) (node (lf 16712081609) (lf 1144039663368699980) (lf 16712081609) (lf 16712081609))) (node (node (lf 10134659219) (lf 102266125246508) (lf 8191291198819703324692) (lf 10134659219)) (node (lf 26941055131661) (lf 864774697781821464) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314800843) (lf 1080962874132398132) (lf 129207314800843) (lf 129207314800843)) (node (lf 3080313) (lf 139654620708960) (lf 3080313) (lf 3080313))) (node (node (lf 84122774184073) (lf 105565599621184) (lf 7969885237237047148570) (lf 84122774184073)) (node (lf 12148170899) (lf 8412526031313100505116) (lf 12148170899) (lf 12148170899)) (node (lf 132505178546321) (lf 1080976073238118476) (lf 132505178546321) (lf 132505178546321)) (node (lf 3522845) (lf 12349390886) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 999900281473581064) (lf 2483134469)) (node (lf 53330676293663) (lf 6443155467) (lf 7305793455477668479024) (lf 53330676293663)) (node (lf 140200686117047) (lf 8412526040109193527340) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 918844281589432392) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046286980775231620) (lf 83571944194072) (lf 7305586274501646270484) (lf 7527046286980775231620)) (node (lf 10846928735012479320070) (lf 1117024658312331376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 119859251150900) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648378493358686254) (lf 126450683084886) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 3556974613) (lf 1116987274916986924) (lf 7969732112650693017622) (lf 3556974613)) (node (lf 3288719403) (lf 8412634115505134338072) (lf 3288719403) (lf 3288719403)) (node (lf 14027432139) (lf 918836590779400246) (lf 14027432139) (lf 14027432139)) (node (lf 3162371) (lf 1144050660901060720) (lf 3162371) (lf 3162371))) (node (node (lf 7969714099905612644488) (lf 126456320278539) (lf 936849888300892192) (lf 7969714099905612644488)) (node (lf 99517749035156) (lf 1026922980091658268) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232775720983) (lf 125356808634464) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260715) (lf 15973417070) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3285391) (lf 7231790286609372577804) (lf 73735)) (node (lf 106113677861009) (lf 125358956118027) (lf 999906881764573252) (lf 106113677861009)) (node (lf 1581121) (lf 139650460385324) (lf 1581121) (lf 1581121)) (node (lf 23891583012) (lf 1026930672914923592) (lf 23891583012) (lf 23891583012))) (node (node (lf 1433735) (lf 102265050595339) (lf 828753600833699860) (lf 1433735)) (node (lf 1515687) (lf 7527046284777389129752) (lf 1515687) (lf 1515687)) (node (lf 44535120453701) (lf 981894682009731124) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762366017710) (lf 17047568470) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 810733705035423876) (lf 119858847449099) (lf 7305766419586253045782) (lf 810733705035423876)) (node (lf 16040452263) (lf 139652607705112) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 1026940574022533174) (lf 6375989323) (lf 6375989323)) (node (lf 3326217) (lf 96766418878476) (lf 3326217) (lf 3326217))) (node (node (lf 8043492070650799079562) (lf 105562176667712) (lf 7305676355290286866468) (lf 8043492070650799079562)) (node (lf 7010591510958326464662) (lf 8412616103305648078876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882073) (lf 1117024661466447984) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522869) (lf 828739306377019400) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9731907717) (lf 3539321) (lf 6125039685380314759180) (lf 9731907717)) (node (lf 15235113123) (lf 126450683084811) (lf 7969876249829001691198) (lf 15235113123)) (node (lf 4765294659) (lf 119858310856748) (lf 4765294659) (lf 4765294659)) (node (lf 15503777959) (lf 128656551362636) (lf 15503777959) (lf 15503777959))) (node (node (lf 5436219409) (lf 1026906483658555403) (lf 972878684514615316) (lf 5436219409)) (node (lf 1342097980609806346) (lf 1144013271599579160) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14564270277) (lf 98962489655348) (lf 14564270277) (lf 14564270277)) (node (lf 2023651) (lf 131957100593264) (lf 2023651) (lf 2023651))) (node (node (lf 819742003801809030) (lf 102266796302390) (lf 828752501724708890) (lf 819742003801809030)) (node (lf 16174686383) (lf 1144046256948903960) (lf 16174686383) (lf 16174686383)) (node (lf 44535523156041) (lf 139650863153216) (lf 44535523156041) (lf 44535523156041)) (node (lf 3227927) (lf 130851950936086) (lf 3227927) (lf 3227927))) (node (node (lf 10805813403) (lf 119860189790215) (lf 882806693175001126) (lf 10805813403)) (node (lf 106115288703129) (lf 1116978477548617756) (lf 106115288703129) (lf 106115288703129)) (node (lf 136354006106264) (lf 119859653034048) (lf 136354006106264) (lf 136354006106264)) (node (lf 3211591) (lf 5903633718300100444168) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3408201) (lf 7305586267904576503816) (lf 155659)) (node (lf 10805813397) (lf 109957605818379) (lf 999900283486847014) (lf 10805813397)) (node (lf 12953526425) (lf 128657491460124) (lf 12953526425) (lf 12953526425)) (node (lf 14698504347) (lf 1116998268757917760) (lf 14698504347) (lf 14698504347))) (node (node (lf 13490135177) (lf 83571943604235) (lf 8781370831999322030092) (lf 13490135177)) (node (lf 55528894275619) (lf 136348770959456) (lf 7969885260326791331908) (lf 55528894275619)) (node (lf 14161584323) (lf 139649520156716) (lf 14161584323) (lf 14161584323)) (node (lf 15504023753) (lf 128657491853388) (lf 15504023753) (lf 15504023753))) (node (node (lf 10805715081) (lf 128653330571292) (lf 7305793440084505690132) (lf 10805715081)) (node (lf 129205167038635) (lf 102264782635032) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 1116991671688151092) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 139654621511800) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346069) (lf 918834388602028086) (lf 7305703371390492999706) (lf 48929945346069)) (node (lf 106114751766673) (lf 774704904257503260) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 1026930678686318664) (lf 62128917192781) (lf 62128917192781)) (node (lf 3522841) (lf 96767761055776) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597579) (lf 3375445) (lf 7969741112153366380552) (lf 1597579)) (node (lf 12819112095) (lf 1026932874555457612) (lf 972878685991010346) (lf 12819112095)) (node (lf 35738356211743) (lf 1080992563899269148) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699612367) (lf 1144039662563393600) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81000834017453136196747268) (lf 819738704125280280) (lf 7305793435686459179020) (lf 81000834017453136196747268)) (node (lf 15369347237) (lf 1117019159478976523) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342723) (lf 9150666019036560490540) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407411962027) (lf 9150666036628746534988) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013723795) (lf 918828887084204043) (lf 6051252714582900473878) (lf 12013723795)) (node (lf 1351104630041640972) (lf 1144019868669444120) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921925) (lf 8855464075059188760628) (lf 44535388921925) (lf 44535388921925)) (node (lf 16711884985) (lf 1117021365750136932) (lf 16711884985) (lf 16711884985))) (node (node (lf 119307817394327) (lf 109963646165064) (lf 7305658338692754096160) (lf 119307817394327)) (node (lf 12550824083) (lf 1144013271868014620) (lf 12550824083) (lf 12550824083)) (node (lf 1080978823360086160) (lf 126456320278614) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3195173) (lf 107763951239216) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 7674728314962298044424) (lf 9463472261)) (node (lf 53330676293657) (lf 126453166162006) (lf 8191291214212866113584) (lf 53330676293657)) (node (lf 140200551866551) (lf 981884785868062764) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504023779) (lf 109957605933128) (lf 15504023779) (lf 15504023779))) (node (node (lf 647199) (lf 128653062103064) (lf 7453178241490100633620) (lf 647199)) (node (lf 12282290339) (lf 7084252369413516525592) (lf 12282290339) (lf 12282290339)) (node (lf 98530627489893313900199942) (lf 1116994974249844788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735783) (lf 1035953265466703958) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190675) (lf 102266662117428) (lf 7305703369191469744150) (lf 99516071190675)) (node (lf 4228243499) (lf 119856968679448) (lf 4228243499) (lf 4228243499)) (node (lf 14027432133) (lf 7379562420672666271798) (lf 14027432133) (lf 14027432133)) (node (lf 3318163) (lf 87970057289736) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 131953878499339) (lf 7674737335355692335136) (lf 1269787)) (node (lf 170428463505446) (lf 7527136358968959959068) (lf 170428463505446) (lf 170428463505446)) (node (lf 1540279456911376406) (lf 1035953271103864932) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3522861) (lf 114362497499206) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3457393) (lf 5903633720499123699724) (lf 1237127)) (node (lf 864779649745617040) (lf 131956025982987) (lf 999907981276201030) (lf 864779649745617040)) (node (lf 1441187619047604256) (lf 7527172396562072010796) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 125909249589412) (lf 1053967670552854600) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7600842271574581133446) (lf 900805692213133323) (lf 8781397857995132813332) (lf 7600842271574581133446)) (node (lf 12416491657) (lf 9150359763266782461976) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964745) (lf 9150485879449511854132) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 15705260128) (lf 1974385) (lf 1974385))) (node (node (lf 47832446984211) (lf 1035926877187244043) (lf 7453376400973216923670) (lf 47832446984211)) (node (lf 62126769446957) (lf 1116976278525444120) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448523) (lf 1053967669344895030) (lf 14027448523) (lf 14027448523)) (node (lf 3162383) (lf 12349243412) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 1035933476472012864) (lf 855785095276511268) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 918820092333621276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 981894682815037504) (lf 5973286937) (lf 5973286937)) (node (lf 3244351) (lf 6124985639985762959368) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3195211) (lf 828747002958528520) (lf 548899)) (node (lf 2214846491) (lf 128656283328584) (lf 7969876236634862157862) (lf 2214846491)) (node (lf 9150449853405433594008) (lf 1026906483659112476) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 120410684874907) (lf 128657491755072) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 221195) (lf 105562176487435) (lf 828755799320117260) (lf 221195)) (node (lf 10773348927599370608674) (lf 1035953265466703883) (lf 8191291226307494019142) (lf 10773348927599370608674)) (node (lf 15235342531) (lf 128657491591212) (lf 15235342531) (lf 15235342531)) (node (lf 1892553) (lf 1026932871938179148) (lf 1892553) (lf 1892553))) (node (node (lf 14027071633) (lf 1116978477548142603) (lf 8781532965983954173972) (lf 14027071633)) (node (lf 6862972516324592599178) (lf 128655343943704) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 1035947773143072820) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712130743) (lf 1117018059967332448) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 1026920779659116598) (lf 972878684917268506) (lf 18143619751945)) (node (lf 16174817457) (lf 9150359765465805717532) (lf 16174817457) (lf 16174817457)) (node (lf 101553310987325458780586000) (lf 1117002671233892424) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3277083) (lf 118757993938976) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 7969786148149640167432) (lf 7158066364012550996100)) (node (lf 14966579355) (lf 1080976069815566412) (lf 8191327239711350259754) (lf 14966579355)) (node (lf 1432179319744348190) (lf 1144046257217339420) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 139652943790238) (lf 1080992566315188288) (lf 139652943790238) (lf 139652943790238))) (node (node (lf 95118293049477) (lf 864774700399067160) (lf 8191264172823892541452) (lf 95118293049477)) (node (lf 99517413499013) (lf 131957099724811) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878649893058) (lf 981884786404933684) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130857655943338) (lf 125358956118102) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7748434236364146507923) (lf 94564442800139) (lf 7305631311597431685142) (lf 7748434236364146507923)) (node (lf 95119232770189) (lf 900803494800850968) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495239061920104516) (lf 9150620987438333214772) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140204310257855) (lf 1144050660095754340) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119307280490633) (lf 12482953227) (lf 828759099197227040) (lf 119307280490633)) (node (lf 20669964308) (lf 819740900531290140) (lf 20669964308) (lf 20669964308)) (node (lf 119860928987282) (lf 17047175254) (lf 119860928987282) (lf 119860928987282)) (node (lf 3227943) (lf 12752191550) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 8191246156226359771144) (lf 10000375941)) (node (lf 87046201075363972785569808) (lf 136347495612427) (lf 909831590682116158) (lf 87046201075363972785569808)) (node (lf 140200551833759) (lf 102266124812332) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772475619) (lf 139651399204936) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302673) (lf 139648178380824) (lf 7969714097152671875092) (lf 1302673)) (node (lf 8486322024707295297670) (lf 8486204919017992585240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520195) (lf 864790090944610356) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411994831) (lf 139653278367830) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 99516071190661) (lf 918833289090400308) (lf 882806692101259286) (lf 99516071190661)) (node (lf 11879702699) (lf 1080947480969527320) (lf 11879702699) (lf 11879702699)) (node (lf 936861435992506508) (lf 1053952276181876790) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3514795) (lf 111059801817096) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 136351925231736) (lf 8781559994178788212768) (lf 102815008792731)) (node (lf 101717107957927) (lf 8855301932278463594524) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 139653279072356) (lf 8120901719) (lf 8120901719)) (node (lf 3260721) (lf 122059347443786) (lf 3260721) (lf 3260721)))) (node (node (node (lf 40133852209157) (lf 3252619) (lf 7969669056758351577100) (lf 40133852209157)) (node (lf 11476967587) (lf 136354072715384) (lf 1071967774337515594) (lf 11476967587)) (node (lf 106115288670369) (lf 9150485875051465343020) (lf 106115288670369) (lf 106115288670369)) (node (lf 196819964190758) (lf 1080992566852059208) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 3288473613) (lf 85770967367708) (lf 7305703368091958116372) (lf 3288473613)) (node (lf 1450121) (lf 810731501582188568) (lf 1450121) (lf 1450121)) (node (lf 48933703852041) (lf 918833286473154612) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792661942320) (lf 1035953273251348580) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517546408279848181766) (lf 1080962875676033076) (lf 7969930271034297679894) (lf 84023517546408279848181766)) (node (lf 11216124826914795126800) (lf 9150611964845915668504) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13893198023) (lf 918839889582719040) (lf 13893198023) (lf 13893198023)) (node (lf 3293455) (lf 87970996813846) (lf 3293455) (lf 3293455))) (node (node (lf 10477894764999764770828) (lf 1080969472745799744) (lf 7305766427282834440228) (lf 10477894764999764770828)) (node (lf 136901614297269) (lf 9150503880653881835548) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769369) (lf 8855337980866691924032) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408193) (lf 7231790284410349322248) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 7969714090555602108424) (lf 1204357)) (node (lf 2080595991) (lf 139651399606344) (lf 7969930279830390702118) (lf 2080595991)) (node (lf 102816351084699) (lf 139648446496796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1679517) (lf 1026926274868412480) (lf 1679517) (lf 1679517))) (node (node (lf 1269899) (lf 9060483083) (lf 7674638245168773726220) (lf 1269899)) (node (lf 11611185315) (lf 1080989262411497483) (lf 8781623070961850581072) (lf 11611185315)) (node (lf 1613893) (lf 1026915279752134700) (lf 1613893) (lf 1613893)) (node (lf 16711983305) (lf 1053967670821290060) (lf 16711983305) (lf 16711983305))) (node (node (lf 1543675923) (lf 810742499986800684) (lf 8781541973183208931348) (lf 1543675923)) (node (lf 8633913991695749628042) (lf 7527136356769936703512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 139652607934516) (lf 129207314784459) (lf 129207314784459)) (node (lf 1144050661371723958) (lf 136355146301536) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10330573011789929414664) (lf 1116992772206690358) (lf 7969876230037792391194) (lf 10330573011789929414664)) (node (lf 12282405043) (lf 810733700605444124) (lf 12282405043) (lf 12282405043)) (node (lf 132505178595529) (lf 112162669068364) (lf 132505178595529) (lf 132505178595529)) (node (lf 3440925) (lf 114360215797796) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 909828288926007304) (lf 2483101701)) (node (lf 8191210140627843104918) (lf 14630838358) (lf 972878686393663536) (lf 8191210140627843104918)) (node (lf 140200686117051) (lf 810742496698466348) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690018337) (lf 1144050657679835200) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7526974222789667537028) (lf 83568655269899) (lf 6124994653782087483412) (lf 7526974222789667537028)) (node (lf 1368103) (lf 17047568395) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 900822192135667764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856897071) (lf 136354072559702) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3556941843) (lf 1080958477629521964) (lf 8191075027137100775446) (lf 3556941843)) (node (lf 96768634470540) (lf 9150485864056349065240) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495237412451287052) (lf 9150666023434607001652) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140204243140798) (lf 1144050660229972070) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 119309428072601) (lf 12483387488) (lf 882806692772347936) (lf 119309428072601)) (node (lf 101167217918116) (lf 918836589034569756) (lf 101167217918116) (lf 101167217918116)) (node (lf 22817570836) (lf 131956026589296) (lf 22817570836) (lf 22817570836)) (node (lf 3162411) (lf 13960151120) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3424615) (lf 8191327221019652587528) (lf 13221666949)) (node (lf 88521223381137) (lf 14630838368) (lf 909834889216999492) (lf 88521223381137)) (node (lf 9371810785588751483038) (lf 128655344107564) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772442787) (lf 1080983770759037000) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433739) (lf 810733698323546123) (lf 7305649324896429572116) (lf 1433739)) (node (lf 1368229) (lf 1144000077459849240) (lf 1368229) (lf 1368229)) (node (lf 1035941177416278150) (lf 1144019870548492340) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203773452495) (lf 139653412601942) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 810733705035423890) (lf 98961818288139) (lf 972878684648833046) (lf 810733705035423890)) (node (lf 12819226795) (lf 1026940572009267224) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 1144026467752575030) (lf 6376005711) (lf 6376005711)) (node (lf 3227913) (lf 81373255860236) (lf 3227913) (lf 3227913))) (node (node (lf 120409073901723) (lf 17047175307) (lf 828753601907441700) (lf 120409073901723)) (node (lf 100617327796375) (lf 900805693153017884) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 131957100331120) (lf 53332287348761) (lf 53332287348761)) (node (lf 3424565) (lf 130856380121176) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 828747003226963980) (lf 9740205138888510980100)) (node (lf 12013854883) (lf 17047437451) (lf 999917876880851032) (lf 12013854883)) (node (lf 869299194036617376) (lf 1053954474534076460) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911047) (lf 1144046260170129480) (lf 16040911047) (lf 16040911047))) (node (node (lf 5435957257) (lf 85768349646859) (lf 891813891221798932) (lf 5435957257)) (node (lf 10994466657705893576714) (lf 8486313005409049673752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027399367) (lf 9150503893848021368884) (lf 14027399367) (lf 14027399367)) (node (lf 132507191877809) (lf 139653279334500) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6715326495144419672198) (lf 1116991671687872523) (lf 7305631313796454940698) (lf 6715326495144419672198)) (node (lf 106114751783085) (lf 1117021360649863192) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 1026926280639807552) (lf 16040714439) (lf 16040714439)) (node (lf 3227925) (lf 107762206408726) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305586188) (lf 139650862153739) (lf 7969930278730879074340) (lf 1279039888305586188)) (node (lf 12416639129) (lf 1026906483659030556) (lf 12416639129) (lf 12416639129)) (node (lf 14564262040) (lf 918839883542921280) (lf 14564262040) (lf 14564262040)) (node (lf 3522881) (lf 7969660047360073564168) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 7674584199774221926408) (lf 1335431)) (node (lf 6375596055) (lf 112159246516300) (lf 7969786166841337839658) (lf 6375596055)) (node (lf 102816283967642) (lf 9150611967044938924060) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690001951) (lf 8486529200181396406336) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 42334217805837) (lf 702645113813434392) (lf 891813890684928012) (lf 42334217805837)) (node (lf 125905692565667) (lf 139653278367755) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 9150611975841031946284) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040049) (lf 9150621000632472748108) (lf 2040049) (lf 2040049))) (node (node (lf 10403094675) (lf 864785695515344940) (lf 8781587009179482718228) (lf 10403094675)) (node (lf 24741897609229) (lf 8412580072309605793816) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 1116991671688233012) (lf 129207314768067) (lf 129207314768067)) (node (lf 25233924184) (lf 8855473108646722584676) (lf 25233924184) (lf 25233924184))) (node (node (lf 101715094462613) (lf 105565599039499) (lf 7969930273233320935450) (lf 101715094462613)) (node (lf 12550856883) (lf 8486313007608072929308) (lf 12550856883) (lf 12550856883)) (node (lf 1080978823360118984) (lf 1117004870257147980) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3178785) (lf 108862791794726) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 1071957875511640072) (lf 4630618117)) (node (lf 35736342732825) (lf 9328918614) (lf 7969876242132420296752) (lf 35736342732825)) (node (lf 140200686117039) (lf 8855247897879028072492) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457315872) (lf 1053954476413124680) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 139275) (lf 83569326358539) (lf 7674521155976508391444) (lf 139275)) (node (lf 10847144907794593103878) (lf 139654620831864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 102266661765172) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507192090855) (lf 15704260694) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1946329093) (lf 819754097288069172) (lf 7305658333195195957270) (lf 1946329093)) (node (lf 3288719399) (lf 1053954473191899160) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 102266795982902) (lf 114912724082829) (lf 114912724082829)) (node (lf 3187075) (lf 76974940848136) (lf 3187075) (lf 3187075))) (node (node (lf 7969822190145161576596) (lf 15704997895) (lf 972878685319921696) (lf 7969822190145161576596)) (node (lf 101167217803412) (lf 128655343976476) (lf 101167217803412) (lf 101167217803412)) (node (lf 48934106488855) (lf 15704997984) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309867) (lf 118760007204926) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3309935) (lf 7305577262904345001996) (lf 188423)) (node (lf 7084274890716363292816) (lf 125358956437604) (lf 1071964475802632260) (lf 7084274890716363292816)) (node (lf 35738356162593) (lf 7527136367765052981292) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848296484) (lf 128656283009096) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1695879) (lf 102265051504668) (lf 7231871355800711905300) (lf 1695879)) (node (lf 1368201) (lf 774702704563159064) (lf 1368201) (lf 1368201)) (node (lf 48933166964805) (lf 900818887963639860) (lf 48933166964805) (lf 48933166964805)) (node (lf 8855513644349823500462) (lf 1117024657037197398) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 98965375418420) (lf 7969849206241004863510) (lf 1237015)) (node (lf 16040583343) (lf 1026904284635856920) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 128657491673142) (lf 7449731147) (lf 7449731147)) (node (lf 3178765) (lf 12349177868) (lf 3178765) (lf 3178765))) (node (node (lf 8043618172539944263818) (lf 119859653435456) (lf 7969759141945038684196) (lf 8043618172539944263818)) (node (lf 9076653869361651925158) (lf 1053952274437046300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288969) (lf 139654084378736) (lf 6510288969) (lf 6510288969)) (node (lf 3359031) (lf 7969624018563054534664) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10268778629) (lf 3187075) (lf 828750301761896460) (lf 10268778629)) (node (lf 8338730055520019054755) (lf 15704260619) (lf 7674737351848366751806) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 94564443144236) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 1080976068271849548) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9731940489) (lf 1035913685262712860) (lf 1071957876316946452) (lf 9731940489)) (node (lf 102816082665643) (lf 7084369463003828371480) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490495625) (lf 1026919677798563892) (lf 13490495625) (lf 13490495625)) (node (lf 2023635) (lf 136355147104376) (lf 2023635) (lf 2023635))) (node (node (lf 819742003734659206) (lf 102266796335158) (lf 7305649328194964455450) (lf 819742003734659206)) (node (lf 132504104607919) (lf 1144050654995480600) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434569) (lf 918844287629230152) (lf 62127843434569) (lf 62127843434569)) (node (lf 3277079) (lf 12349292570) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 119860190306376) (lf 891813892429758502) (lf 86322065875085)) (node (lf 136902151184565) (lf 139648446414876) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354006106264) (lf 105559559422016) (lf 136354006106264) (lf 136354006106264)) (node (lf 3227975) (lf 6124994647185017716744) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p37237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc52269c06b09a505de033817682ff019c0bf408980ca022205bc095016d02d604a80b48177025405d417980ce05e2952c0972549077604b81dc83b7025c0ed41e1812e078226ac06b09a9135e03584d6833f067c9b352d189164b4294fc069253d4f2e3d1824aa793067c9e25381a70201ca9e3c655005d4f1608e817b80ce05ea9e1c7d90f8b21a43e247ad81ea1eb29e0c22502fb019c0be478f811e1e3a9dfc22904c1136603584d88f1f07343c782fca77b136c9ddc7270bf91eae36087388f1f1eac3c747eb90761faa999c34900c2086421487af26654ee621787af8f5e21bc3f3533fa4020f0c8a94817843a4cfa3d9c7ed102d1e2643f87888e8b00443a287b2a76f045c0c1816aa55f05cc097476d81324aba27dc04d09f50afe03082be81931db406453b582224ece2b580e6a7630dec07353af86fa039a9d6c7fb0ea54eae43687f90fee11a29d4c78b0ff94b7e02e92dea74f0fdc1ef53a5890214329d1c34526654e863fe880f9102203a9cfc099069e039a291c09b0a454e761c580e6a7370434130535381924d4c0b6539987b2116a9cbc4eb0b1d05c610c808f02e14e561e1933e82e3046c1e18170a72700cc05253918eae1eea96fc37125be4cca3b8c77101911d9e064876710fe1d4c03b538f80ba06240b6538d8ece032299bd337057d1d963b287b2a71301749c4538b8eae1f3203dc05d00f54e2601b8072a6b70624079833f267f01749ad883b0f660af40058003267d4d6e02e875b0f024d6a3f4c85d0fd14e1e3be878ca687004406493430e811efe41d87bea68b02649a2538580ce08cc0bc5367823a4d9a402c7ed10091da63b480c8a56f03242c792b70ecd4e0e9bf8468a7034d8c12547bd8eae1d8a17bc09105ed1eae42e87bc8ecb20ec3b24331812a040c19887aaa6ff21d43f8473f8e7e20929bed37b15f204ec5d0537b827a0504568474590761d129bcc471035611d23a7c74f105d4dde2d4863e90eb21dc43a476f8ede0322414c88310514dd6174833aa6e70b441ef5371845a116a9b7c2ed08e94db61728470a69f11e4080934ea6d715b407353698af218c2433c0cf01aa219a9b3c06704620f440bb47b790fe1eda9b2c86f0f5d4d8e3d1875790de1d5a3d6c0610f594d760c4824a82e3017c064935302e14ca6071845aa5b30eb45c5d3290e391ee602492d88f5b00d4039476191021d823d5c05101690be6048806104da4d7417c87ad11021ee23a4c0ef06420dba3a3cb8b173e0a2460c473f81921d243b840058f561ecc39f87470ea6200c002476b8ed60322002c00500ed1ffe43787fea6c308c403383d102f94d7e3d9883b10054d7613682bea6b701cc000816aa6b302841b693578ec222043e553558136159c0735351a6a203223bec86f0ef94d4e3be886f0ed54d463b692d702d51f463a387d0800b0014264534f812a0814433477990fe1de29a6c05f006e03cc0c4934b80e64cbe064932f0ea54d2642e878ea67b4cf43d5534790fe1eaa3c5c8810f154d1613783168ff721fc3fd534391021da29a0c79f0499077e04b81de8eff1dfc42e87b0a67f05ac0398779267b21fc3a9477591021dd299ac09926694cee3a387b2a67303ec12553378f6603243a3876ea66b0d5c18941e3812e078a999c26d0579078e09281e2a6630db406487c9265f21fc3b34867809e02d23a6c74d10cd1f8e15592e088ab025c0f1445388aa038422947518d8e1cd213cc7510fc509de13b82790e111d3e3a7887aa65b08e423c532b848218fa994c8730fab220c3ea474b90ea1d2c3f88460a64f0d842305325821e0992991c4c10b854c861cb83b8a63f1fd43a788470c7d4c7638783f50e5109ce139802ea637210c41585b2a633211c3a787f508c54c5e0a69314910b091c23147df910a1f7a98ac399080a0ee2989c82911062102988c24308c51f5e3eb84630e961fc2987c16507914c362048728a6171e5c415c87710554c263858734a60f043c23c47858e9e1e12982c5c32607209c419c88510654c0620d841d074a0c4297fc79725fb21dc3eb437f87260dfc07352fb84fa0d6418852f98bae05942e252f786ae0c3a97ac36b048a11a2979c35506214bc638d863d0b5321d443b88428b3f167c06985a8a5df17342d852ed802e00ac25852eba1520c8491f427184e209bc20f52e98836107c973c09904de0d5c18852e5886e106a971c26304c2089c238462f891618ba970c3fb076d4b7e3d5887f0f914b7606780d30c591f9643f87e4a5b7034c071826089a301ac26852d980ca041c0d48088a5af21743bf52d587320eda969c0d901be00ba139c27104e61c22968c06b0ade1342967c70b0c554b3639381b70bfd4b2e2bc80e6a593048c2d752c7845218b2962c02b090e12240ad83b50e114b0e083822503460982960c11d02a909a606680db04c9098e13480cf04c54afe3858728a57b15ac2d352bb81c2099295cc10d07294ade43f8820a56b1c2c38886a4a5670d4c371462f813615bc290462b8c5e038c31544fb80ca042c27d8088a56317bc38f52af86b20c4a956c275061d4aae38e92a98cba21cc426c88310994a9e2ee871ea54b04b40ee52a38bc2173c76052a186ce1bc294fc27506aa0b3a94cc5d30b064a6294ed29d0baa17646f4529d9bca17ac6ff432386ce0c8a94dc5850b123a4a94cc4c109e1) (ReplayFast.packedGroup 6 0x4176294852720b952c637694af8e9a21e2a56c1850322452a873c33f0686439aa55c033295314a40515387830a4e1a0e4c21702360722a53c35108a14e069c08762a94b02641ab80e6a9471d043aa535380be4d4a9c3c11703d6085c9c342f784da0bdaa50c6510e2a1c22a4fc387015a0cdaa4ec6e906e1526e115812502fd12e62b784b8a933105497b54978e1e0fbc3945495a5fa1fc2a49c20708e55246218839f0831523e1a8845aa91b147c308548b8b9616caa44c84d0cb9521e1c08478a90b1014a41c14d0771520617581c2a8ff0a8c1db415d823e076a0abc15d002e055aa3ec4970b6151ee1f783e0a8f30d5c22c5477820a1692a3ac40b0e5112e624584d2895f12bc00d84b8a8e7041405c547180a6150c24284b0a8df1f741d6546d8e0a199aa35c399083d51a6426865aa8cf128c29b5465905216c2a31c2b1077951861cc83bca8bf0ff41df545d85560eeaa2dc39707752ab6183841e918b2314556545990ea1c72a2bd4510b65515632486aaa8a7210431e45a98b521c6aa28c82f10f61c6aa27c38f08f15136439871aa897125c32d539d8c9a192c0174f818baa1c6a551c37927392a3e36580e694fb1c6c531d37f08c528a61b38324918b231453e4a0d828207d24f4c42308c526f618386ac92030c1c20c48c5918a512c48048c5918a27a44b38799103a298c049808d0c2628a499f85350a6e2a8c2c184a3141a1a4c54748c5918a023c04989bd086e1cdc53186030c023e02a25c61514c551261378310a67f024c0468992954f0e042384a45a88e1e5a4c9c5870a69259e047808d03e52316522870b154e1754047808d118a27a438f88730f2a298c30a890103e7090c0f948c5948a1c2c55385d50e261c04a248a631326024c4de92e50832181c0e981d703b24a7c480817f267e1c6c43988290b6604ec0a088c507fa259aa24c4371379511e43a871aa6e30d5c20a9370a88b024c2af8848a887025408080e6a883014c05b543f8ec21ff284bc0f701d603d484b543d89924eb403b543b8452043c9d954398c9e1aaaa1bc0ef0a5600fc05254358072138426493ad00e948f6a19924309da48f2a19c4e109ce48faa18c047016d50be115812503b550b630592a4a85704ac1cc81daa8530fdc0bf5427843a0f0c0b5535f81ea0d14136935ea84b03c401f852d0149508e3a98076a7d31ea49f48010a84308c40bc53c78cae4f1aa0fc26d068a0bf43dd936507864d9a3c7c11b0f1d5076247848d0e11506e2a58209016d1dfe1e1811726ce1dfc0b5533fa67e493aa0cc48909610d1e3f48346a82f0bbc81b54158d921ccaa09c26b27124cf415e5411872e0edaa07c0670462039aa06c03309d614b403a87bd0145502e3698732a8131b04357540781d600cc039540581ca1682a01c23508a1500610c81c8a7ff0e7c20f53fd886a039a9dac351046a4ed2965c23525954fee0aa815d02420eda9fcc6e30dc24fde32786b0898f11f426353f58d86039a3d0c11d02fd093612680a30ec21e829f9c48909694fc61ed83d50e114fbe2ba84d8a5970d7c96553ed8aea135a9f5c6490d614fa624d8292a7cf4d8c12653e5875a1f543f78460a7c70414105854b016d4f8601684b2a68321249a053df86be1b8a9eec149053200ba9c3c16d270e07229edc2350c594f369e68450a7b3120c26c53cf84da4f3a9afc31d00664d7a9c8d39105ed4f5e118817ca7ab1d5c03b53d38aee4f4624184d2a79f1edc17e53cd86be1cca9dbc231023a05da9d2c48309ea12d2410c8210b1d4e5e398835f08b14e4e014812707720ad29c7c66509694e3608d820f0ebe1e240e453818eae01ca9afc2f7272201ca9adc10f04c1122624484870e114d6619f934d81de00f419092dea66f043c2d043e5823a05e21eec3dd0e020f92971c2c326be132296fc08d26b14b1603093369107015c9624881867e4b7a002c063000921fe108934c90ef03dc9cb486f81264e920b8c34902e121a630b92e290c308449db485f84224e3a42ec21126b5216e046939285f30d1417c407780ba01da039c05d00e501e602e807880eb017403a42bd80c20af2052c08d0149029e04680a685f7024417d41c9811e07220e6c08f0399132603184c88143023405044c780c6131a265c06309950b0603082c085870184161416d80be05b20b7c05f02dd05ae02f816a8a13024c284450b8126142a051c08d014521662c3852e85fb024417e450d812614320e5c08f0395215e43b8856906f21dc41b484f90ee213a40cc88310311f0644187c08f2b220c3ca401190de00423d4c86f0f511dde4378776909321fc9c6473d90fe1cf2406c87f10b51fe643f880c8fef1fe43fb47dd8ff21f723e3c7f90f8d1e763fc879c8f0f1fe43c348479092211a417c849105d207e424881e90172124405479b90921e6a428c86910b12076434881c901321a4404483d90d221423f6c7ed10c120ee3f6883c904b1fb441247a79076217a3d2c85d0f491d0644087408e8722043d340118e8600423a0c74100211cf639e8010885303cc02e9380868f08641a38428a747017410780f5031e00d40f39380a6cf01849d152fb81324bea979c09925e54bde04c92f68a43026c29040bd812a02f205cc09501710b3e03482ce862f026418b430f81320c3a188c09906210c4e04c8312a55b026495643158132)) (q (ReplayFast.packedGroup 6 0x5656abc9034aa2b42dc39187270b9212fca8a86a3116228144fd959d10a621ac502869f0d3228442c3959513f150f60078003287956760338065105e211ca45863f026208e40dd559b871211e2accc4a10cb5565e2da94e7a9ce20b2acaca0901be036c03480650cba0a0417983610dda1ad450b87330c2618b2ac4c14111c9561eab09032a20f01948194fef80d63fbc27284eb220d3fbe03580651fe213747f7557f80ce0194abf55858d3e292aabcc4e509d64952a8ad0b703025452abac13d0b7142deac49579097e55d4abb958708120fe485b557780d6019482b84e5252142de06d80cd04ce019c032868d0d3e561485b95932016405cabb8165078641049cb92831485564e035806709ca45ac0c491c8ab0b22f42c488c8aaeb1a8cac4957901b6033403388b12b0a10241fc82672aea261489a816513f55626abc840d2b11563e9c4875305762122abcc4bf2b1e1034ac387290d461c2cabc900d09de285aabcc9fb09c655e2ac7c6a32b1d50d623e9434aac701ac034806509c613bc81254ffa9fe172c2ef89faa9ff28142e68a3aa51f53fc32d44bfa51e103425f528380d6019482c866b2099413e06d806b00ce45bc94683c30cd64a0c9cb9296897f558c827928f01be036c066806b00d2019c03282670d460bb4174868d0d3e169cac7905322de485c94691f723a249140c49575067e221c46184bf10fd564689e90210312468a85bc06900ce01948139141031246aa7ffc06900ce0194ac88fff032242daac8c06900ca06340c38fe6ab1f563cac88a3b0bda27eaac8c5d70bb62812ac7c8bd1162174c45a504f88124a3a806c06b00ce019482b900d0b7e413aac6c6a32a2d4a3eab180652b0e40f4ab195872b1945c6033806b01be03342d3929522e24a3c27385bf13f55636033806b24ee499c8ac84e70b7e562e35189faab0f037c06d9586ab0b037c06d80672b0a56240c6958722b1562606f80db24ee561e394870b0c65561606f80db00ca1ca438586332079560e81d818b200555fe864957f1fd6019c03295818306400aabfc0672192019480950c9a19206240c790b8a19343240c2912caafb037c06686130b4155ee0c2915490d3033406f85a70b421be44344ff980ce0194806901903063fe2abcc06b24cd558e3939562aaef26341238980aaeb2814458824713b155ce0c4818f217d55c697e8842aadf185c2585543886e11d2aa0d5412a8555b63168736aad701a40338447073e0f9aab1c6a32ac555a6035806700ca454481a81892371559e158946da8da0edaab2c06900ce0e5c1f155638d3e037c06685a71f6d558634c84b4a8a754a4a29483fa64618f4419883eaa2f037c0669516aabf01a4033843d07b94c0eaae930325f1557609e948a800b001415f555b873e106aaacc26b2aaf0d2c15f5555808e03fc04455538aee134aaa8c64f0d654e661ad9398aa9f150caa6c4850a41205638987348c17182c22a47a78a121ae43d38814aa9702d430b80b88927124c384419b833605e23dac1ff02b90be6335809304da4b1415f82f90f6a0da43f686b8aa93091c53e554790561fc2aa2d545028204f4566554595ea04ec5ce5543913e05044525541827604f446a553fa8d221caa9ec09f2a4154ee3888732aa731c3c1fc8728aa6f16d4a9ac8310fba0ec2a99c3ed264154c6389843d0e6d54be24f865aaa5b540c3ec83b0aa57089ca525529894251a2a93c8630de1549632d852f103e214aa91c0b3066d54860fb930b0b6d547e02980bca7ef026c04c93f6a4bf497c81f84e124d1536e4278864a8df1974a0fd46f10a93dfe3ea83b093934bf41d6497f92fe1e3a4e1c09501320ac419c497f812a02641c082a30669247615183be8f1f24744e788ad12fe536c4e184230e3a026404b88710fbe3e8c7b98f7f078e0d1413682170f1d270e4eb88ad29b6035c04c802513860b3c7d18f9d1ee6507c7d749c38e221cd436689c2936f186c320491d915a1a7c48e89c9136e036406586a3134e169c2c480950132428c912831d063e48d417291ea8ea31c443a8551d88461cd2a8dc321211d54662c286eaaa2f1bcc2d355158d4617daa89c4a30cb5544641785b0aa1f128c2d850c58c5a1ce282dd0c9218a07a482d550d8bd2542e09e9506aa130504a83c3af0fba541643e871aaa0720f432e55018cba53fe41e87d8a9fb21cc38e54fb812a02641c48336a9f304e41d748ad8812273c20383fb128e22b44db92b110e653de3ea94f5827a0ebaa79c55f20f31aec3d3876ea0eb0a249555065a0ca41d41e19078a9e317442d954ef82ca174409d85c5260616caa76c5b329d70ebca74c7dd106119ce3398708a9cf20f432d41a588e2069423a54e381320254a7154e581360264a0454e387020cdaa70c2a30671537e1e4871b04f221f2a6ec25908e5536e01180d502fd536636086faa5534aa438d54d780a602e2a6ac27b04fa1c22a69c1110b491cf6030826b0e79534608d9352a99f024c2ae8848a0ab0d24110876a9fb703bc07c8fda8c7718dc31d9054851b09ac14654cd829e0efaa65c22d082a076aa64c22701cd531e08694c58452039aa61d25b09d649c2a60c57709ad52fe1a7832b297b09bc18754bb844e0d442368450a97311bc235923aa96f012c04454b5a94a039c04b841ea96752cc4fc84a1144552ce251849d1411) (q (ReplayFast.packedGroup 6 0x4054826863b200e16f451d426d84da4b128ecd5c50b4545c655c836713e1423607a806b00d24764846803706424e0442d511d843a4e5229dc021002614ea871c06b00ca40d481d84e3207143669b282be97172e2c1d750bf8042004c2a384b0a09f06c49dd4a8183a6556a363c7132ad514ee91684b0835756dc0d5853b097e2a0c26d80df01b601ac03490d909ca139c82790bf14f61c6c4398879109a1d347a890e30c661c4434186b50d8e1bac54050e38d1645c286cc06521b23d4a85fc4c11475413e27084e509b6037c06680692512483c9e790bf0b4d06ae29d84bf1506136c06f80cd00d601940d585e52b6e413494384eb09424a348bb8a78835714ec827911d0af612fc54190e3112e136c035806700ca008400984b50bca56bc878904d24ca45ac17490cd0d2a0bb454092430afe0cfc43f91c9035648b28bbc6950b4d447629d84bf1506125c86c910f89e22024881c8790e35436629d84bf21b22a0a878c06b00d24854ab19212a19b47d427791f2a09f14ec827806b00ca3fc4866911321ee13bc88a8727150645dc51d50e79fde438e26d90dd8042004c25850cd8a76136c06f80cd097e2a0c2d3868b14f6433486cc5d91475433625f8a830e3621c441993231475413eace84e109ca14ec26d87a7209e447285fc66b0d1629ea827c4e709ca036c066806900ce42fc87d90e32236413c45e8189219a099c23583f122060f0c4c6504fa1b2101c176910f21e1407e0f495c69fcf01940348fe7067e3fa61768fe89ff73fdc2718ff48b6b51442da4f51892e198c32d8a788a77136c032853b097e56e47a885f51fed002603380651fc2084406f80cd0b4e01a47f3806b1fe2016c37c95171fd23fec87380f90ac619ac80f84cb001200349a9501f90021ffc96b876b000e05b27a8d5b9097e14ec26d806b00ca3d4481a95b320993d4625f95bf21ba413cabb853b1ea2136c032957305d2407aab9c0df019a48b42d050dda09e12fc29d84db00ca17f481d504f897e55dc29d84db01be0334034806521ba40e481185a72a2e413c81f50dd83623d4429d806505d240827a8c4db01be033429d8f510b4e12fc37c90dd2b660a04034806505e548b600e80130c2e055286ec0df019a136c29d8f510b4e545cabb84bf2b7e01a40329059204e413e335868b21b93da6486824313e13d46abb80651ea114ee26d853b1ed2413c25f95b2a09f55dc91684e725e2413aa79c349272951161769244a09f48b42738f690a7655dc26d84bf01be0334034944522e2169c90b82e923ee00dc13582ed248a03d419f94f3119601cca09840707ee1d4c8279347057d53ce0349217067e019c8b780db019a06040c491d104c2099c0f2820508ba4d348585445a45a12fc3458aa5098229329e7d2892a2e4a2a916c4bf2b7e14ec7b4957709b612fc06f80db019a01ac94685a72a2e1be4949924325e20ba434a91f5245a57248e4522d806e01ac034921501ea0d2c033916b01ba036c0c4821110ba232c9ca80730782101c20092810ea62ac49e795a308a20c1c91653978802056a86ed2f115493da686e806b1ed1447e29f905ea1bb55dc86e50d985d24362887c06921c60cfc07a826b00ce42fc06d90f5219a55cc108885d27124e541e0875322064d1c9cb82bf0cd6447a87ac0db019a56c286ec4e709b613843d395b522351e9e06f80cd0b42169ca8b854700d2437c887866b0696158c29286e70a7a574c884453baaee136c06f80cd00d601a4a2290fb21ee43742d385a109c21b9c29290f50a76545c87c90ff0ab612041a5866b0f4d5116a2295d5035a53caaead57709b6037c066806b00d256e4902926524e213842d385a12a2e496c373852524f214ec2b1834b0cd649b4ae9c4810f4d56e625f95bea9e7136cadc544589b612fc0339445030217b42ff94f2aba306248db54f3a2ae06248df5445aaee136c25f80df019a01ac034806700ca016cadb81c31196221c2f5926522ae481493891bf09c208442d385a101e6496c37386f30a7649e4936834b0cd653ca84fc52500d601a4033805b09c200e48ff9151237248cc1a580f3042201cc3a987550eb651143b087d124c20dc429f82430146427aae7d2632b9b138492c538f8042004c9c755c780664e04051557789b612fc2c485832b5256f42fa9576a2ef1c8443888330b8541ee83d917703d6420283dc1ed03ce41eaabbc4eb09de136c06f80db00d655dc943862d0c26571aae5c7210e9e4bbaae4c1ab040e0982ae3c021002628bcae2c6950965570e30995aaab83145c35555bf8bd6174c52655bdab523d36032806b1e9956a62c484bf09c61374ad48ab90e4221cc41492ef149556ee2358266ab7312fc2fe55b789b656d625f85f4ab6306dc1335377a6ee1c82ad4c4bf2b5256c2ad9c1b10bf956c603284dd09ca138c82495af89b617d2ad6c4810a11534610b94d0ab57036c00e861703b9569e01080132b4d56a6010801309b6569e34a84b4a0f301a4032902700b64164941834b20f1569617686faab4724e44ba828915315686439959f8faa0eb2acec0651e81561e1448660aac3036c066818104ce55faa8ac065011a024c4488fdd0a8640da85bc89326a51bd61a5833f207e1bd481544bf897e42dc393951509b601ac03280210026561c81a95612af1561e26d80650042004c27284dd2b0d) (ReplayFast.packedGroup 6 0x2c457942714f91d7612785910e4e06dc46585c9092e443a2c8c24f1e9a136c035875d259a164243fc36708d1217e25085cd250d1d76176863b08d61d723dbc0df01b603340db87a784c2185c2d0475d80d6136c06f80db019a01a403385a10c2e09849668181247a03d43d384ed22c648343ae927a8f4f03d4035806900ce45ac90a92810ebb0cfc88e463b89b6037c06682f70b4116462c884ef09da4a122c8d28709d64a3217bc0db019a185c1324293843a53ca127c24f00d63e2a127c0091e9a00d426d806b00d2019c079818f0c760bdc3db8293018e084489f9169228e13ac31187ad22c61d543ac875d0e861e94412824f00ce01ac034913f0042004c9c784b1096a44ec292865904d616441b3829085273d34004818f09b601ac03480670f4e498c90991692482045c3d687530ef2217c149938125191e9e7a68009031e03cc01a86230f4d1ede17b8f4d01e6002401a806b00ce1edc31182ed10fe45427b5c21108511ede31d806b05da498a17bc63b1e9a00240c780f3019a01ac0348067002607940f681e71ed6484c8b490ab2336084405a831905ee0cc419691f324564e24135834527210bde00e806700d645a4034921324823ddc3d693950ea649fc3db94cb05ee48aa7b5c00903ca3d342758f6b03da01ac7b080db003a077406680131f83184c05b4f7780d6007419f8349068a48eca65921c9ed7079c0f2818f01e601ac066806900ce016c009907b230246248929195016e08442a1919905da024c2a991870f5a0cfc997487f842221fa402c789039118ee7a68009006a136c06f80db019a01ac00e85a10b4e149431d86170c26151c0ee907b100a128434a88fa900b01ac03390a722c646549c6853a8c77037c06684db0a961682311c6392aed14ee0f680ed01450a4e2de81ab8ba6176425f8a828013136c0358065035618ec29d8623052600248278ff08013136c03380650e4e4b348278fe11fc6170400481810bf90a4e06f80cd09b6188c2d3853b052606ac035806900ce019402d80131fd640d481190032066158410f85c108fa545c37c925f205619ac26588051ed64f8c7ee46238a760a4c03580650c4640d481984dd2071188e149853b0c4618ec0d893bc9ed7023419f80ef0ee1188e0328fef1fe914ee31d84db00d601a429d862323fe413c8704897803a004c0ad46239ed614ec31d84db0c46225c03592cd209e432a44bc53b0c76136c03590f7237206b4434462381be3dac06684db0b4e1b9c2d08623007214ec31d81ab00d6016c11c80f3042a3ddcab495170df201cc934909f0ea615941a5889710913dde10a80f301be03342d0806b00ce016c82790bd031243bca8b91170aca01cc3a994cf10924444046911e9ed7188c275853b0c76136c0359263209e444a43fc1890f4f4f9c039473f86420292311c2930a7601ac7e0453b8a76060427284e1052618ec26d93bb0302136c03580672b9e453c43495d08a7713841498fb1035618ec14984e10a7601a431181b121be0bb4ace90ec8c4706ac14984e10a76170445a453b80ce3dda149c4db002600842588ffb0c76136c827853b0526136c24b87a71ed514ee0d582930ac23fec31d84db00ce01942728fe10b8214ec31c92cd1fc514ee03286231fce019c7f0821f0a4a016c29d873f01fa3fa239fc73f0b2114ee2c5853a8c4702340498fd90a863fca29dc0651fce019c7f0821f00b6188c3b842939ff6136c31d81ab00d6511429d9113052618e496690ca852701ac0328ff121de1c9c03390bd043e155c07b806921c2136c02d80210026439c82f876b0ee21d5c3d49365104a0a4c25985250b221b9c352866905d20afc13590d68527196433290d7006e09ac9c4829310fe0af40c083ab21960f041e1840f08d64402873c61321cd43be034806b21c20cfc17690eea0bf037c035808d0126417caa791108a773fec31d84db036214eaa22c4db217d4e062fa840d0bed188e41d86229ff7136c31d81ab00d6008400984b10a8e184c9c08ffb21ee498c29d81ad14ae18e48dc538180ca008400984b10c26151c81c8feb0a7606b452b863920253fee26d8021002612c430985470356019c27291550b8228da31dc4db01be033401080130c763fec9c094450a8e4762a22c06b00ca4e5e9cb903509da49529cbc4e709be40ca9c0cffb0c76136c03580652076499485f84e124b546763a785b0a03f17945264ffb8c76136c06f80cd0b42151c7fd944500d601947fb911509c244327fdc4db0c76037c06685a12afa56ac2a586170a8e14942bd81ab00ce019400e80132b6648b40ad818107fa51147fd901f0b82402c2709164a03f28ec47789dd2636090c3224ffb80d6019482691c9215a4674079901e8c7706ac26d806b0042007400990e31ff656cc9c0863b288a4a348e484eb2b2618e494388bd0962185c9cb544589b653fa9c0d5b309b653fc03480672702139490b916f23a20624ace9444ab67036c06695c8ab6313947e8559d8ac2016c10f85c11126000607a833f10924d4c3a9800100e5561626d80df019a169c51d86e70bd656145264ffb80d63fecace911509de444aacec4e72ae7139488d4ffb80d601947fd8ff0a1c701ac8719563aac6139cab5c4e524e1558e932955b89de498a9c0c06700ca405c829900b0c724b162e08a3a8c77186c035806700ca)))) (q (q (ReplayFast.packedGroup 6 0x211c25a863d0d1229ea31dc00906de061403884e509ce04c40338065147622d439081bd10f608e42c8c8470c891526526840d11690dbe004836f030e01c42df80a5116a103480f44bd881a29321b7c00900e204c4033806506de15240de8591097a22d22c8c36f00ca002409880670a9206f44439017014a136c31d8065001204c403381bd202e1644829463b8422019406f80cd05da40bc07c85a72a2e1b9c83c4549814a01c42a486f50012045c1b7806520a6155431d80df01ba036c066805b04ca079435c879120821d743d383c108a21edc06493532692170480681c9258e074c80847b780ca152482987a7043e05a4ade8a3a8f4f0294038854900ca414c004811706de155431d875d01b6033413286b904ce1bd402d9351043e56f41fb898c8deb01a40329027067e1bd23aec0650eb91e4603280db019a18ec13286b900d2409c02d8349078608749a8875d81fa1bd6176902e8d7302340478fdf03f6404231dc06900ca409c02d846f08d640bc820833f01fa0f0c10e9351110e0fcc446454980ca01a481380a50012136c31d846b208215241e183f307fa096446c8141127d0dbe03280710012136c0c08183202e0dbc82484dd20a6152606f80db019a1e9a1b7c0650012060c80b818109b6036c0668021002655bc13040a580120294032807109b6019c1b7900309c213948a790bf2af50dbe00480a5030a0dbc032800902620294abf818100e2136c88384dd10d240e21b7c4db0042004c25880a5001204c4abf818101b6033430b8260814b01c4004806700ca0294801811706de40e42aa86b9043e17043ae902b0a921edc3c88065014a136c00480672006045c1b7903900e2137481986f50ef601a4811805b271e406c13587410902150481b47b780ca029426d836f207201c426e90dd20651e46052806500e20dbc81c84dd2066136ca8a852521b91d760328067200601a4811833f01fa42da35cc0a500ca01c41b7903909ba40cc87185c900d2408c0358067207a56a435c898d07ba2a24398872f207e0f8c33587050d0629ea35cc4bf1506019481e8067200601a4811806b07861ae481846f5814a0194038836f2072137481990e30b9200240339003022e01a4811806b284e40c4127903d2b5212fc54186b995121cc4397903f0cd629ec3418f510c4720f488145918c4622f22a4c04105ca406a1b7c4db01be03342d08065014a152c7ee853d00e2019405290370ab6024c2929445206611f4033900300d2408c26d80df019a016c1b785a70dea1be4ae1902b201e03bc10b876886df203c28442bf81be03342a485a0814b029407980f501d601c4272836f246a424c15f91ae86df136c06f80cd06de1be42d3436f814a03ac03884e509b601acae7836f21450296004803500e602942c886b909b60084009854109611ae6004807109ca019c8aa811700d2480c3a9803509b649ac04984810e7a4e3c8f54591a88a0292127c21f0b8205b2052c07109c201a48fe84e524b21d4c40684db01be033403580650b4e545c37386f924be48c42b1866b06861ae2038c00909b6037c066806b00d2019c7a6824f00e247fc8a88185014a55e493185a10b4e545c37386f924d248cc1a180f50f5a1d6c3e8837108ba0bda052c4db014a008400984b505231a642fa40a59e9a0024033806b00e2093c032813109b6558c0e0886880e3093c7a6800909b6037c066806b00ce008400982ed0b2201c414894ad248613bc92091d900d60afc84a80eb006a1494052875500e50296075806b00ce451c03491f9006a00743b080a3014a0ba40f281eb23c6461c18f8f77243a504ca6583c324750a4603884db0b22093c0048f4d05220dbe2a690dc85230dbc0c280f5006a136c03590bf21e21eb43a987550ef21d843a182e9219a0a4485584ef21590a46135802100261d74190852505221964259475d80d6007c05180a503d61cfc18c831d1fce45fca4c91dc86df03d401a806b09b6019c8b584ef032245a403987550eb61d843e882bf20da0dbc29280a506420ba489d436f80ce01ac034913f067e037c06680210026168c25986e70cca0dbc190913a857f0334009941a80e3136c2c880091e9a093c176806b00ce06dc3db872705d20afc0c2807122d2451c89d8fd922ba1e4483688b30eba07ec08c91248f23019c0358069030a44fc0db8035019a016c04683210afa079409c93bf051a45b43d4855720a915f6190826b067e4d342be845d0ec61ea49b2828d057a0eac1e0840e8ebb019c0358069227e0cfc26d87b722d206dc066805b002622cc0fd875d224a1e449a4808f04321f44064857f0aa60dbc8b383190a8602e2459c0db019a09823aec06700d607940fd9401224915f619080a0857f3d34004824f05da01ac2c88727036e172401a80670eba03dc03987530ef215f415f9147022e509ca5c90f48afb01ac17482ed006a01a48fc806700d601a489f80f7036e221c02d80730ea63f649048341043a21242be8553116642342a192109fb311ac87a42bf81ee232c11c8131067e1eb43a9875b0ef24d1c3e882e91fb20f0438d887910fa21443fb8fe11fce09ac15f8fe90cda118ca4e4fe9a68e0cfc13582bf110e016c336949d0ab2109c4244fe780d6019c89d91ef022e509a7f0c0dd01b611ac2289461081d3f660358067114e504c15e83f12276) (ReplayFast.packedGroup 6 0x7e40ee4c8f8e3621cc3ea95af191d57f6121863eabf717542f58e488ca71c543298708abf3091c9bb55f78eca1062afac41f083657ce1ab8310abe3160c31e55ef8e0a1062947d28f075d57b609c900903e957ae1cf844308311d2e3a5871cabd3116420c4421873e1082af3d075191d5796a8888529c7f128c2508e3eabc704f42d955e18bbe12842d855df80b212d2a34c4a328d1568616695a0990f173c7624c4b9896321c0b28ae8abbb07740148310abb704ec57e55d9886e3fcaaebc70f07ea0f7aaeac5cd26fd574e3508ce2aba31a84673532788464c9aae7c38f08e1572638a83e2ab8f173c2f28e46ab8b183c38455c3813a07daa75d4eb1fb14ebe1c786fa87230e449d755bf8b9e33f2adec70b0e6556e6144946eab6f0a24a0fd41f0cbd56d630a8ba0ab67014405e55af85120eb2249c491092556ae04f8536ab5315cc07355a7873e10c420d55a18e2a3f82ac9c13128ad561634f8f3aaafb199c34984b0aaf7014405b5577870a0ccaab7c5e12ad3128cab1d53f0e35555e2f09456aa93041405b554785020eb2906c5672419427e2c1909eaa6f467438d55358946545aa99c1411715549638092e4aa2f0504a8ac3af255b4ab43ed54ff89460292a79c44729d31c4c39b54cb8946565a9ded3bd1e1d530e1538332a97312148b24ff39fe61cda5fac5cf17e952b61cf84450831527620c822d03b952660048a04a92b1a842fa544581620cdaa1ec14103ea50ce985948aa863090c11f8b5e9eff3dfc38d513ba2762f2aa16c0e308b1506e1218ad0a8270fc41ee540d8bd6176475f54018012285a9f4c0091425276600489d8a7cf04c488f53e38056006c0ac53dd805211529e7c5cf0bc23aea9dfc131075d16662cc80e6a77b172c7665383a7061c6a9ddc25101cd4e6622387130e754e562db9393905e214a9c8c7110d054e362f085e51cbd4e262e78ebea70f0f849c0c22b024a07729bfd4e90b654d4614084970ccd4cbe08785a6a5ff0a0497dd5a10e414bce3eb83ae947710dc51d52df8bc21c7a966c141258b090c0fb52ad905e16da940d5350b6549fe43186eaa28f0e048a350ffa1fe1ba487d527d828204f456b51038bc6440a93dc5c1270d3dfe7bf8872a4d30504934511da23a173467e526984860ebca4a8468a4bf1c0420d523ba01207da915d37f0e394876a61903aa4270e24908c2e908e148362b986faa41317842dc51fd9512070a8fcc387067547cea28948aa3df16a432251e389424bba8eec38106751bd62e5814104861bd4a4551d98bbe172c72451afa9d6522a8cdc14129d94666aa3948aa32b173ca8451878bc254228c0c24314f945fe25682b30ccd45ce54a80090d3628428b6c141185945a611180e6a2cf0e2437d5165854e199a8b1c0091299453e2ef85e11cd1451e153833aa277090458f5125828254da88fc24303e144762ef85cb19b50d5613a8355062d28ee39c87370e2228ea88bc1410486433a889c70b0e6d444608f815aa21f090c71a51078bbe17842e58e4ca207177c2e58b2aa2030504878d4eb0b7143be2e58daca1db088c13250e787060cea871c3590dc1437e0048a0ea19b17842e58d0685f30cf417c50bf8bde552285bc2a927b942ae08e9392a14f03bc96f509f893e549282ac06120a91dfe10e877e910303d4440473f807a1cfa146c03705191eb6078940c8c77154c3d6453b845e18ea01dc03b0a75066e112819aa12b08c49cc4fdb81ea3f6a846c2292649218602f886090b703ac42d507b87321062305c22f0c1541e60a69532a0bf08bca16504f8d4e4bea81bc355255940ae02882b4800b19ac002501f8af240361ac80e6a0134bfc1d74ffb8b0e18f27fac1392a593fce38084189fdf0a24193474f9fb21d3c9534fe985124aa27f3c091011a0a2419389c993921f0a7f0c39f07bd3f6609e94f09eef10dc39a4f51887a20527a6c39908352a260be87a1038929ee08280ba947715cc1ac86a90dbd0016a1e8004931b15e411a87310c6122f602a815a9167173c2e3486999c205045ee460b825a182a406c26b06920af23dbc0ff28611eb623f85270a111e9e20f845a8f2319dcaa9476584ea4bca36ec6550a2a1aaa36dc6db01ca1b723aec30706650dbe047811b042e4d0a17bc04327d10afe2f085cf147506ae06f80cd00d6019401080130d361a8425b85a50a090296a9f871c80e319acaab400981be0334034806709b6002403880a505ee0dbc0d584e7006a1384272914122ca45bc15f82ed20de452c07585a12a2e14948b9866b05d244f439f87652ab106ae03380652016138c80495850b7606aa37cc1fb016d1bd641488410c891aee2c8887a8d731d2c390463b8c1a07722a4c21101f24d4a17bc2f706df029439395ae85ef00241b7818500e2029431d82f70b82152217bc0710c761ae41b784e7001206142728117014a04c4034806700ca12fc46581bd0472190c42587f705ee485c20389f105da49143d687530ef2509c23142f7897e136c27384e101be03342d0806905ee151c23583f3241e49f41e189968d732a0c96284be8c77037c06684db0c76169c373800906de061403884e509c2139c03486f90d7250cc90793cf0f5a0cfc2b1866b0ea6203435d46b989b6037c066863b2b4e169a31dc07106de139427384e12512136c01080130c7613042e0871b10f6)) (q (ReplayFast.packedGroup 6 0x546c8ed521fa7ba0c3a8f2d227246e0c7485251df81365c3a84cc2350835422e845921f21320c7c8f2509184720832845d08b06360c84848508ba1160c748ef5719869e0d4c3565717869e0c3ab39c0cf2ce55c561158178ae270e641dc5711845604940bb4455845a1152b87c485005d5c362f085e51b0955f600c802d2af95c2e072830eae134e8c8678ff703124302b83c38906754e8e9d1900b031e44d29d1c183030a405a8cbd1c5209248fc88693a3232d5b0e1ab8316a9a31244290542187c650841ef52498e0e1c14b61522f8b825342882d057245e49244409218a083410488256fd8e2a5bf43845633806a01d2b18d6332c615c160948708ae071ac4362830eae03052401756ff87360e7401756fd87420e8c01752398ad61682816d02d0b824002000c0610001481e903903d2472456442e91c0adf7160c32256f58b96294ab6dcb192db55bceb7996f4adf305341df56f78e0e0f7ab7ace790bbe3c72b79c5e522bf17847325041a082457ab78d251246e117c8df5041830a4102b77c7170e115bb64c6823307b95bae09081230e115ba606980e304cd4eee1d183de84af095c9dd56e78e4e4962b72c5832dc938ee2c4961d1c755b9624e85df25115b8e3968708a973185430b83070c921ac43568573297214829fec43327f95b860e7841cadbf02ac1c383369633173c2f48b18adbb004c010806500d612dc28256db9c0e174459256d98b9e17a45a656d78b9a179c57756d5adaa2d342e68b32adab179c2e88e48ada7512483d56d19bca351c0b28b14ad9f352c59081651c095b362078fb88c47188ca9756cb8012248ab64c0d1019e1162b63cca3051234bab62c28105e55b0e24a962ead83120c26a56bf87f6513ab5ec16522ad5aee1a88458ad675a7c1db560b89465aca9f2c367051256bc9f287d908461d34b0556b9994e0a2469b52eba5d647c2b5bc7c1064d1f1e3e3832890470ffc239480f901e208ab5ac44b039e106ab59c4a11c855ac622486cb0e695896224962508315abe0b28f72ad5b2134a9756ab86fe11e2329c653005d5aa60e9841aad4f186c39c56a587e2573ab51c4470e2657dab50c24702ca44b2b4fc299055200bab26c28125c138fe203944e930759344c18e3ead3304c4a45551185520ef2647c61b0d6a1cea4c1cc8f13065a6464c8ebf0512173c97d498393063c5a647d5110bc218546479699ad325a0aa88d699130634cc6528edb0512172c30b83ad1d461f6c2519510ad331854b4c8ee6969317a42e78b48ad3b1784b4dd53709463a1ab4cc6150732260c77f85e10e3e555c4398131109a0ef4b4bc2810cb95a5624f80a4ad271b2c1bf967fac32039a720c4a30942390271ec4a3094238f24c1c9832c9a59fc7854835875e20d42e2567f930659fc68d95b919315a46211930eabef0e7cafb8fe0accf215442687f710c61184b3386ecad1f444c7c9862ca8a7177ca29480b9016214ab46c5cb2a1d5a2e16b83e2aca70d9cb2956898fde21fa4c1c9832d0f185478047c78f8e21524c1c61713055a16a448862ac2f0d9c9d5d3ab0de1582eb059308a8a71624a29527f8b1254a493f47838faa1e0a7c9d3090af2444a2ccc5710c59164e2c985988b5f00b42d74b5988924c241ac907a9307585c5ac43cd80c20f344c14b59acfe1a8cb268b591c7f18547784b59895e5a0471f8f930bbe185471f8b591f615a0e30a8d109f2731ac67182891f260ba47d856818c2a383ab3fc39908060edc1dc820125d1585e98081d32c2d59f69c98660acf704f48785679908a59de3a692a0acbf597c72385d1165d59d63a687f2ace7038c2d056718bce337ab37d4d3022203941ca566d81ca0d64862566b8af218b2b34c0e30b49599e35a8423261159960048a10acc71004a415661848e18fab2fc5cd0bce2d22636c58718d921ae423886aac97161c2c18dee96b33a1cb258e551082160c3228247081a2d62a3cc41f28f2106aa75c13d29d5593634c964cacbb034c3195301886e4c0298dd31b0c79596e24e92eeac9b185434d964cacb3186c39b56578b9e39eab2ac4070389594e12384688a5f177c24e85830b6214bcb28c81d10595936b268efeac9f006401684b0ac9b185c77385e1289a592e41485b11d0e127472a564986ce1d2ab23c4a90ccd591600488b0ac8758bc20c55c7a20e571cb214817a2ae481481d923721fa49441a483c3030a03d440b56439cc6173476156418c9a0a6c333563f8b0e162466c563d8baa336ab0bc70b086e588498485790c5a0354b0b45238a4658ee2b885732b7958e620d841d013258bab1bc09701321072b1ac579258d58ce2f785d50bd62caab18d6310bba17c47235631965e17645a4562f874a0e9c0175301883a106c04c870126015496a929620ac5b10dc239562ba2e224e2b14c5892541589e1b38460ac2f08bcb0b5301886e4c0420e962586b21cd2b11c0e50c59413e20c904f0e11588621b8736ac3f1a64783561d8b0e160c72b4c6d8b0631b2b0dc2e50ccd586612d8474ac2f038411a93008faf1f5c1d65615873e111c20d5613873e111c20c52ada55a58460a083aeac07161cb01560f82822f7ab06d48b1c09582e35a86ecac13161c04f8534ac0f5424615560586ce1bb27adc09f1eb5580e04f8f62abb30b5c7f048358faa20d251dca3b2bb1580614092d8abff) (q (ReplayFast.packedGroup 6 0x5040a185c50b86084423e80fb04961a6c3d189e300221526143865c82db28140b0807502da1c6c43e87f710f6211c43887df00120604380889312aa27744fd89892bfa23bca838a530e22290c31f81370c7a171ca6f83c708c20aec2a485810d42292a2e3c423135a106c0e98a3682c31c6403a816102da103c2e395611169171e0b081312a0e25520b6c71314a5058603a80cd01b6099c50280df00d601a4033806502da1c543898aab13ea18cc4bc889d119e091c0049137235a472c80c938302c2130c0c280f50e7a3dfa0b6c16d00ea033406d82670e32281406f840f0b8e27d431988cf104f091c8e045c7940a01d438d887b108e033406d82670b8e22bcafe880d8c2a227a2e3c7190e3621c4419840f0e020074009957f02a63eec39792f92d5225f2215c06712925a8449f416d80ea036c502871901be18b40b68713081e3eea0b6c9f52bf2233a03ac5c702da209c03a8a0501be036c15f842b0c5a1cac39786150c061c4c309871b10f6211c0668013016e18f431f857b1072541c40688eb0b0e4ebc4844839930e161c2c189950d422612215c075140a209c15f816d085626c430a871b10f6211c31f8239003a004c0ad806700ca541cbb39540901b01a403381e703da4192215c16d104e01d4502842b0bc21c6c439887b1052211c31f8a3704723f64b168407117110aea92816d104e281403a86150c26181c15f871b10e621ec3ea8829108e18f4215961111dd10ae00980cd016e522c2d8814111d614b429390ae82db209c50280750856171c406816d0b8220e440648898c2a222246cc61511b120e6035902482db06043898711140a01a403288931486262400489fb057e1c6c439887b1052211c20386a1149620e40b68645047258b44d6416d843e05b496b87590aae16349a982bb00f6408a41cc1170b65203640685d50bde22d2406c71b10e61f544069541075d203638986151316185451b81651171171e2e38a528f5f17bcb9a45c780ea28142ea8a73104e1854a8489128857209c5028075085629cc2e397570f5e101c46747af8baa1c6c43d87850f5e04e431247af832a0904312c6151225171e529842b80ea10ac15f871313121c44521861b08ba1c6ca6f887910e2108c42887df0e720f2c35a866d057608842b08625085a1fac41c442b8e261c444138a0500ea175430f842b13221c6ca6f887310e21f543ef83cb08ba0d241d6842d04d643643f3442b940a187c03a85d5104e117403380650e3621c443d87df1066211c2e384c108560f2ca6f82bb1e86541c21680350fce1d5c03c8077031e03dc322442b8baa1c6c43888330b8e21cc3ea845d2eda019c3358f7d00ce3dd41d6842b0f5e2032413c955140a209c4bc807522c6175438d887310f221c43a687df21c2415438983cb127d415641985d50b8e1f7c42684db0c3a1c4c49f871112ca222c335869b0d4225844b7865b0cba1bb4375804501fa4152870c713127e01ac2e08165114a40962038fb2904f01d450289550baa25e4389893f0e3621ec4238871106621cc414806700ca4be4452948b0c7e04c411c976680eb01d44ba870b12f101d698197612eca1c4c4cb902503022934ba7845d140a01ac0348067104e485489f85f502d2136c03a91fea04b2934ba78067003a004c46581590bf2059409e90c0904f01ac20390252916209c41985c707865d74926502580ce0194098814103760964486407580d601940349025036206dc87091a70282050c079824b26c601d2981d761149a4c0c53597650e222a942e084c114265da42fc976b2edb01a40338f70aed71c4455280670cd6101cbb58f7d8e5a3df2bb5c067003a004ca6e890d02b6050485c57698c2606aa981d761149a5d3c50297650e26265cbb48841260618fcbb688310fba0ebc11c88cb00ce0194bb5576d84724c0c465806700ca522cbb5c1312ecd5da698188cb00ce0194414948b0262050448682592ecf101c0dd5765aec22afabb1c4970af61412bb0c70b2ebf1a8ca00575d886e272abadc68f0e2d52660528960a84717849bb4a8384b229e620381c294af05042dc4a1f8e0a1bf41f14a05a9322a0c0048a050d3629e405284a3143e184c52b53d5a04619ac81a473d806e1cf4a115055879220cc03380650b8a41549ea8f42aeb304c45c5575780ce3dcaa4cc6a329315d5605b833aaea718043555751937a0c1caf7574f857e172c541474584d61d14406473f81de1cfa0cdc11d033515f6075857cab1f0184ac7574d89d600e403a5485adfe52121bbc38706ee039aba5c05725da0552ba4c70b0e660d7c889574780920222ba2c7110db21cd2ba1d45910c95d0635a86eaae7f015c258573d82fe5cee1ce83b8ae73043c9b5478b8f160722b12c73506b2589420e812b03b95cde1b396672b0d298e531871cae6b04e4a834a8f8d922a3aa28c5cf28a253c2b99c4712e630d4ca63572f888210fc073572da1fa40ec0c29156a3f302ac8fc527ba4ca455c852903b231e43f493d9276ae57034406986e0ae531ab481b8682a6b348dc8f690a526b24812b93c17307c503fe07f80b8ae4b1c1437e83e0ae47193414d9721858e09fab8fc20d293606eaabec64d2af958e601781d12c715c761139478ae370e5ca5055818d8a5c6437d50c9a192404cac08feaae1f1304771551b812e026420f53dda436) (ReplayFast.packedGroup 6 0x21740b345498ee6059403a84bf0c361cdc2118a05079215243f0477380ea12fc30d800911621dcc3d1962111511e8e50288b901b60334035806704ce22bc30a889f2a82090c86585c121651b1e21187370c3617122ddc5bb2c42250a312c4232cb116ee30d92f887f3036c1fc861b097e28140b085bb019a099c2fc86250bae1e8c36389cb0bae4a9c43d88472cc226723d1c40f1302091c8df45bb87f2186c25f8161140a1e8c49f88a7132e16ec95347a387e2557a1fcc16100ea20e40b087a3140a0fe412389810d8e26721fcc3f9019a036c13387a300d6019400e801310c2170480a818502b2432a430c0cd01b6099c0338f6e90bb1fc443a92a70e4e25d241cd6212a6225f2413c06b00ce44d42e091c88f4718940b043f982c20fe4312c8a70d8e22a21fcc4bf02c20fe44cb86c713950fe61fc8a050bae01d438d86250f4658844be47a3897e281406d80cd081e260413388268c4b21cc3ea80db019a54c413393bf0c490fe649f86c7128505860b08978847b1a844644161847a0fe452985c9140a1c6c4398829291605040b089128ef7193c4de4773803a004c2f9815887f30fe452685bd8012562a1fcc9790ee616f411e806707f2059455f813d0e4e42e21fcc7730b7a01d41fc8abe8c4b019c7fc862521a206248614625830a063c89b43f9933618941fc95608c4b0fd431247738b7a060400e801302b11896034806707c60e7c4e945bd919e2afc11e85f3280108f603a8a0500ce019411e85bd038218943b988cf0bae5cb23b9c7291499189603380650382189445a85ef2e591896033806503821754b9688ce8b7b08f4033806512f216f40de82390c4a103455f46258012285c5298a0500d601942ea871b10e621ec4148847107116f65298a0501b603340338065119e175cb84826708122afc38d85bb90e61526414955c857316f42dd8637225d08f600e801302b6058630a8a72828749dc2df926680eb050c38580752dea28120a1c075057e01d4ba78a4c80eb01d406d80cd02c2050c25f82b90a9208f430ec62504c908f625f8a05047a1c4c4cb80690c3a3da4312c61514d5187631f8843109620dc3fb85c508c60f0c7c2454982c2050c25f8abe857305840a184bf1499050e0b08143149a1c2c529414380ea058411e8a0501b603340339761157e1c4c4cb81431196099c20796a082875d840b08abf0e2625d403a93e90e222a9453585490c3a1704261976903022814034806721ea06c47b893e909b6265c44d806700ca016c15c86251ffa42cc09b8143294601e2312c6151ed1187603a816112ea281400e80130c2a09a40ad806b1ed224340a090ca8a932814535806b0a9218547b482692371152603385c11ee50f1e035806724ca17048ab423d93e21c2c4fa416180ea05844a489df2a0e050430a88e082c315240b08a05047a00243b988b914e61c44312871b10fa1fdc43d884710e21f7c43988290faa01d4035806700ca016c51b898b14c227fc44a861f0c3a0eb4a83828102621e8c42e81bd10c218e412483c708be1094424875300f61dea430c8950012019402d846308d2191421280fd10921d4c03d8f4690bb28140358065047243d441cc5b12ec619123d1c06900ce01940dd82390f451dce2a48625140a08f438d887d0fee1c6403a806900ca0604123846906c2103cab081312d8a3dfa312c71314e5171e2fc97088a9328142e382430ee6171c50282470486203450281610c3a08f42e38215048e092412186252a0e04c438d88730faa0eb4020863904721e542a488710fbe0024035806700ca016c0dd81bd0c2a244c472871111fe20e41e3c06b00ca0f1ca6f958f0b821404825483988be1094424875300ee1dee176902c8c4b236438986248b8f058411e80750b8d1dce30a88ee8b8f281438d887d0fee118c2348341044221cc3ca854910f6211c004806500b619142ab80fd10921d4c97d9507008201dc7a38f4b21ea3d4a2a4c967111108f6502871f10e621ec43e87951052211c3fb895b047a108c4a1861511aa090c322925f038e07cc309894f098b14b42d8423d8c2a059e98888d482c3058403a80df01b6059c389863313ea0f0438d887d0fee01a40338065047a118c230823906c2481c1e9920b208621748b0423d80d2019c21183f707b9059e0b3871100121a3c50b4167940a1c6c43d884702c21c64033806502ce458ca8381310c7e17d411c81bc82db045c2e24167940a1c6c43d88470b8e05b4438883310f22144439882902c215244b2893f111657f40c0805b291618fc2d885c50b8608f4124804302ce13140a286a10ee625bc42486b7057619ba2a4c16d140a1c6c43d884710e220cc43988290faa002402d95070a9223141d685b1026e050c31e85c308fa1554264869b0ffa2a3414387408a9328140b6871b10f6211ca838871106621cc414884d00b620e4446863f0b6204dc0a185c50b8611f4430877b0d361d042a4898e907328140b685c702c21c6c43d88472a0e04c443888330fbe21cc41487d500d2019c03283ad008218fc2d881370b8608e411e824908fa13140dd82ed0d4220e41e3845f1f3520e640c805b05760ae49a1808d0126225444c89930c2622423d1c46906c20bca2e3c16d02c2281403a888f1292276438d887b108e21c44198873105221340c0805b2916508c2d881370c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x4dae088936aaeef1aa455542bd87860af2bbac41b062d5dce39986fd0d555dc62ac834d0ed55dbe2b184c98cd613229b5c35326d55db626e84c68def1bdc2d3576ba9aa0c5abb4c5010b4d5d9e07b875aaecb15dc26c5705846205fa99ec1272e091ffe99e80768017002c15e46758cea19ac401933b2ab109b607b807680e30244136400f8cd6158c3ff93650992003c03846758cd611f42b184ca8ce719d4339535d81ce2a3ca0a856b0df5446638984470e6a1b04afb510ba21641242729288a21713742709052a1670e14a6d505b8bc2385a0f3c1e720b5418e8df9013031a44b20c9c18d0322064c859506181e64d7244ccbd10282335244ac8991129417682e910a92db25b488c852b20c525b6296852720c1241e483814112d95d861128178aebb016425b5757809e056aaedc05702b52e7e20f822d08312b3e567813d173d49f693e95db174d5d1e082854b24715ce61c282810eb91dfe0c2877e825704ac0ed410b82165d1a4d8c5410c0226c2b99c019005a12d2a14c1c5285206f2b98c3ed28b55c5604f923a947f173c2f08a3eadef161c32241f7813e05040fb56f58b9e16caa70c09501325382b73c09501320ce2b50c46b115959fe01384d092ff51ac4bf555181360264aa85661813e14e2b2cc09501320cdab2ac4072b1e036406b809b01320964a278479070257143c789832bf34fe435753ff8132025c9ff558f915a563aae2c43707021e3a210c099012e111c21055bb81360264358558fac6e2a9c3c748ad8132025c20e88aca8d7026404b946a875300b401583a8ab1b0a8cb7c558b865a0d4420f822d01cd560e324802b060e0e9c4de93eb083e15cc0ec8520aac3026404d93eaaabf0c1c3ae955d8672040c05b551d882e1c22a6dc2a30665528e34792d0a8ef085421454018ae64f7a3dec7bd10b54f8608394b6a77f0adc33753b38a221aaa9d6d4fb0f1d4e7e682858919b54d8e9c58370858309ac160535383a6569a9a1d16713054c461bb967e96c32d545b053058a7e04142b385a2a60717a45775267860e5242905c2db08e1481e1778478a39705045ed51c1a75a01e28dac0f72e9946c60a08be2a35b050460a514fa29e3c3a8d3d14f1cb945d657d828916dd458609e8ba4a27f0964b2a513d8bd22d2a89bc3fb2b9d44d611482232a493e4e21b8f93222644d4984504f882e417c8275135ae6658b2897c6cd0d5943d6223839f2c2a244c1f350e386ce599a870d6eb005d2d565b186cd28721c44399860116a9436621e8aa6a1a321e438e50cb886e11c2861c4472b4142be1b386ed08c21ad4a8e5099adce4a22832c01927c1415602780bca0870a04955502d8d9a3d42812c10704c140662c286f0a00f15e4b98500189b658c27fcc22f21313f6602e805f00c6401a07fc04701fd3dc698285b08a77571420f41eb860e107420c8705025614ec35841e79ee207ac0f34f7f87d650427bec6bf28713dd604c83592e713dc60f681e69e870d241614e1d8dfe5bda002c56300091dc610980fb0ee12f4e36d86df0af21cda555c359062d29ce2b484d694d75cbc39b4a61881211da4a3c141128d079e83f81e720ed07ae0f5917494a75d0c3784a37ab06064c0c4915693c7278c0c981892295278e800818b205d028601980a093a7535418749b18ae255324cdd4d525ed2656240855b0991264604f8ae6930b005c4c24987846605f24c2c02b09652606016802b075212224bec33d06e1259601e80a2929347fc1e1924c92871a8caaa4913824a5c52484c04902b123fe0be817b019e005c044456f8ade122c26c48e591ca3874593824117a523964728c17047e2da2472c24704862b5a1e5c05f00c20f2a470d55505e5231620395ce91734ff483d939f08e1227e12c8e3e913b5bfc01781470771226e2b88520913317a42f08ae0912b326c2f18ae69127161424f88918dd62236a6d865a9117483436186aa9113095421d847690c30e043ae485d87e6096423b483987d24c82413c3e9282120361c48474900f01648ef47e18a7e51da3d1c30b05fe260a3b3c22303b51d6e02e87668d8f042c0328235276509f6189830f04fa1aaa2dec6a921c516ee8da91b10b8244aa2a4c6490d5910ae36086ac87f31a6c54c43c786c25b1215cc23908da596431f41679052201a0a1c14312aa059c5268a05116a17bca83814312aa04f445a41678b7a050e0b08075140a01ac03383f902ce050c25f92bf0c361cdc39983c705720f1c25f8009140a209c31c842b02ca1a8c458442b80ce56348b743c781b60334add414387f200240b08075140a16ec0a193e911624a9c0b2887129be20cc3634143940a16ec2a4842b140a0fe40b285bb02ce0f0406f80db019a01ac133840f115e46fc1e3814304862034316442b940a0fe42dd854902ca10ac0b3816100ea01a445484370e6a1d6c3b9d205078649423adc8cb01be0374174868f0d361a8417686df11821d747f488a28b7717542eb88ca8a93059c1fc83c100120334034806700ca004c805914122ae103c22e82e905da44f48a58037067e03d403b875b0fa20db418c83212a9641ba215c16707f20f040b08075140a019c8b188a50bae05948ab86a312ea103c9538871106616ea0b3c3f90782058403a85f9097e186c39b84230ee615244ad894300ea281406d80cd2c42099c4a4842b0c2a) (ReplayFast.packedGroup 6 0x28618e80a08967014c242854309652e861ac86a928912be61a592e28997132c88584e709c6137c82344cb89962be427684e920952be694284ef2089132e265928692d7565493149698dfa1c1474447798ef209041238bcc8ef3506c59047778bde16a499546718bd657c4b568840898b34d46618d1b0ef2334c4228d330ce2340c2ea93770c361c6c43d88470c8a344443988290f2a18545318ba108461cdc92f81c70c2607cc2628cf28ce3346c3bb8d250ce21de466982431742211469995630946185c679477783661a5469846719a3621149058d32836721146998d1b0bc21de4669896912d63444a2b871b10e621e443d88290e9a211c2d892990c8a5bdc31f85890b021634679861719c62e8409d87771a5a12ec0d98f472e9a340c3a9861f109106ce3bc8cd31a36211469985e10e3621e43a687771a5a12eca2b887b108e344494c96f719e621cc41485b10c8a185c5d0813b15f21624671858d0b0218fc4b4896b036606dc0da8d030c3e1dac3ab974d1e9512ee1b286b70dd906ce2bd84970e3621f43fb887910a206cc2828f5309765d34338866d0ea60d2c374822108c91dde4228d331a361784a2b871b10f6211c68892992dee33cc43988290b62191430b8ba102762be42c48ce30cd21ddc7a395b51ea606ce0d98fb8ab6b06dc0da8f4a9e8f3d1c2818f8ea5331de466995b51a35202e4059298ae835a34ae9d3932a252116ae98cf31a3621142c18ce30b0e1a746984845afde2114ae98cf3093a346c3bc8cd31a2216c441488410c8a56d612195b4acf359e432255d38c263442659c40d257d21166818d351a36175c57c840d2ff11de669a95d31a661c2c6888cc32c42186cc018d1b0ef234c42c397412ba634cc3858d030c7a2104414884515f251d42f9965b19c5211668d87791a62161cba0863d108a1d3442188371a065e6c35a8f5125f232caba0d5d31a661c2c6818d1b0b92175ca3a8af8aba73444c028d031a3617543bc8d310e3621e443d874d108e18f430d97412ba5601668d87791a62161cc01c61319e560061f897d6af1f0594bc757ff82ca45baae9d5d30e715ff61c6968384b611e2a22c417288a58ba3bcc7791a6a1a7c6998d031a365a0c5d0871b10e620a4661948b027610dc4628af8a82b189ca0a57fbaa5251329e5d4e70b611dde69684eb0d1e338a0b6c5e10e36508c439887110f620a441988472dea16c42e2816d0c7a010c1088183028a03ec3bb93caaff3346c2e485d5257e34cabfbc2470bc618fabfad4e723c55fce16482cd0dbd4e1e3899615073e111c9c354b1a9621c72bf8c2cd28255fbe3518ce2ad7b04eca2b55d3886e330aad4c56d299154f62ee96bca98712bc88654518946539ca87534b82765142905c5d51a051feead483dc8ef3340c34f8d330bb2574a37bc4a3027654f2265d20b25190aee1c094c2849f0d6c94f841882df15b437b400d81d600cc03987530ef21fec046805d043e158412785c1269600340b782bb09954b8e2b1866b25c50fb61f6889d029e4c82bf6c0e70c4e1b4cbb957eb8c4e502abf4c6cd28715f9e2f48b52acbf1ac435583590dc5440e881965eafcb0fdc1f581568f0705943c157e3861a09fa9dfd3bf07b95f86179835b86b60b3abefc22d08b15f761ff83b72fb71c0439457d9887a4dcabebd7c90e6d5f5621b97c92c415f4e12e97cc95b717842ef8adb0b96321256dc5e315b61724351840d257e31c256dc6a315b55d0eba186eaab3f0a24acf515fa2be39e2be8d6f126b15f3e8eb91e7078644e2be6c38d08f15f2e280859e831706240c58fde931b18544c64f6b83123daabe4c47308e2401c39a501d813a0c749ee403f806600f401f901caf8f507426857c5803200a40aa4ce199c233662518cd8af87015c9f94acf959e04ec0a08af6af83040405d57bf8d823d42bdec3fd076d5eee3888736a79b4f3439b57b99b0a091c6b657b78ace1482bdac22704ca034422857b3880651fa329c3972e36194abd8d39d0562199abd7c11f03b955260279548af5b047c11181dcaf570404bd4c04f016d1e0e09c81950f060ebabd3c3ef26413a26a0e84d49037206c427952e9c7738ecb0e8e88a73f4e7c67e554f8d620ce42b9954eaf4b00b4187831506b21b72bd1c51728115e8632b95feaf3f1004b7c47c78f8e1972bcec30706715e6e2c386eaaf330544a3057978d821cd29fac6c527e95e56b7f83bcaf270e5c1f6814f07755e4611f8a7caf1f1c840ca878510f5012e02a804b03815e361518f7ea6e70e5c41383e926e611c2bc5c02b0036054abc4c13b027a2e62b96cca71936161c63c45d18bd21742ad4c09b00d20d74ad454c5813615c4a6245d18ba2178c76150fba2aa43ec0c29038a1732d245b385cb16a1166611785989fd75cb47f590b90322400a7f5c18d030e3faa5a4c5e116915e1e16d8476abaf0e24238520ba21613ac8265063ab9e1a92636c64f0c921a92633d20b2bad0d166368c6680e30d140384a37946e418abc2c6b50a915e0e2e7950eaf0308d4319577f860e1ac2affc5170d61487e111921f2e26047caff577d8e0a1bf41ef42218aae088442454c986be53223a2c11707861d12bbdc6db0dc615cc35847ff807213ac13642c1858200dc3ff57798c92199a9ecc67727b21e44352848f0ccd5da608786f30ada5da2a67c215299d)) (q (ReplayFast.packedGroup 6 0x1fdc0008466828b010c02d861d123e08e4121806700ca22d44aa88ef029a06ea021c5e10c3a247c25f80dd01b6019c032871b10e620a42d98131008608e40dd88a5114e17e4b89915708a2223a021c5e10e3621cc41485b30b62010c24b813110f6211c30e891f078e12fc06d80cd00d6019c03294230c8a279c2bd91b50a0a1d542fc8775037609940f287ad028a045c08c906b03f6448a30ec05b00ce01941d589df0262281403a89ef038206ec2e4823902c227c430d861d0e3621f43fb846308461cda30ec4bf13be036c066806500ce04c44f7861d037527c603480650c7e210442587d50fee11a41b096c5075927be1d5814293d703cc07a938293cf01ac03380652006170481a49df93be555c50249df897e277c526974f1f71277e2e4945713bb29348d78a048ee71dcc8ab49db94fa016a48fc4bf123e0604033806513b317e451b499da5aa272a48fc0db019a060413343c7897e0f1c9f4806700ca247cb2285fb146d247e48f813100ce01940e185c928ad0f1e11c84bf27d2016c45780090e3e0f1c43991631052268cb8989fb129304c4b7a491f80ce01940dd90c92c890f1e38d88730faa01a403283ad078e4e0a447c88f00d601a44a483c30b7e4812447c067111e45342df9250915f17942e789fa911f01ac0348067111d12fe25f975e90db1c34394477f941227ec502974113fe184c4fc44bf8d1a1a6434f86a300b60374066806900ca0024b328a09115e0bcc1b08395123e458c4ce870b0efe1ccc30d84be8eff037c06e806900ce019435a86df0dda0c1c431886d0faa1fdc1d78f731e963e747d1877f08c1267635180091345247e34f805b0d4659940048699141222bc96a89a2915f0a0432e88550fba0eb48b182a321c65b2a447c94922b9016e02d89ee8f3f1754978405b80b612fc02d89df140a27c44ee871d10f6211c2ea8ffb0c26276a02dc9d900b61a8c4f8405b93b2016c4f3461f80d601a432786cd2721016e5029841308627ac35b85650d6a1c7443988290e32186c457818113ba187c4ef86130e3a21ec4238873103227d444780cd00b6004c4ed96f70b0e294c07c836110921e7c12581e5016e5dcc4ce943f0a0e582448f48af93ba036c0668267115e019c03285f92746522ac21c71d10f21d34502979b13b6184c4ef49e78d1e279ac20c5d513b927be4f786a113b160fe38385ab307b0c3420f583b886e58dcbea58398ae61ccac1bd72f2fad5f4e20397d2b06b1aac358835913a541161ab9044b0670394c125831b06235fc2c38d8cb063160c2c48d9cb05f17546c04987930e4f5c889582d82765bd2c15c4472f2d60a62f085cf18fd42de015801d2f5642dc7bf5169812e45a291acce1093a33c2078c0f1214603f484940f181de03c491a5827813e3d5a844c31b21116096399845a8c1318242b894d0904318e4410582381aa51ac22b50b98ba242e2671c08f19c5124604d849107d9608638485ab8b5a16ac017571ba4f21ba491b449189225c6ac0fc3fd08ed60763248cab2cbd606e45e95db0ccd19b635a866ca8831534a205819aefe15cc4de5817815a5e72c0ac64922c9533e1208bc0a5474a8c78d85cb1dbd491e6f78be104863982920d2470b824902a1fc307066d3496692943f2849407e04c901e9043154c07d94cf1041104e11684130255604e0758004b023033c07185a6a99311c423c825d2991603e21b8418a1c3019402490e0b01b0f641ad580b8dfa1ab2c04d7132642114ac03c0870d49601602482eb27f5600e2f18f1caff308940bf50078e6a401c39b57ef8e260f8a0f1c1e304191156106861508a95f2635185f883c718540f141118222169a8e0d6311cc6175c59b44c7898e00e48e043e9aa6210f41f497c8af5b0c1c2a457ab87d64c82bc4d63116a239342f68ec2ae431734977816709e10c1618286572e415db604182f2ace35f1c34146258faa18929abd3570bc659c29abcaeb0bbe2bca3a4c5870de11cfe39f93570e915d3639b88470c3657f2442c5e11a15189642087ef048e1894442566d8bc2305a312c6250c7d58962d884972ef112ae2559778a177089c9e64fed9fda063485d55c5812a0cd2adac23f03263f8aad4c013003a0194ad44cab8da250e25d4ccab02822ea2ad4c15b0381565614b82a5005d563697695daa84f5e240a08af0a2c3509c09d9160a84f2b540a08afaa83717846cb52f39856461c78c4bf19d2a461c5f852e39a322e741218cd0a533091c11f8bbaa45f48bc262528584860504979522f82822efa905c2db06aa0cd288ec24314c5443e3bc8e19182208fc5b1510b96ca2c8c1218ad2a1b33c6c8878c2ca1572b245e2824717b541863db82f2a0974a7c167835d0a91411e60e8d272a123caa822c7010e0e5daa806ce3b1f6d3d1e09397049d0716242c28e829a67043cad442bd86920af2698d5c52b1d34b6108906099a70384669416f822205ba692c5552ed9346e200958c9a230fc486c4d0387120cca3f0c5670fc116f62b985bc91130fcc4444205840a5eaa115c1f92f59078e11581e299e71124b124ce38ac248ba1e6c05f07990dbe02f836e99a710fcb36487789b6447217cc56305f1203e00b90aa8efb1aac358857720191be608094408b33040437c455d8c1a1662139c05504e50c762ae85270c7218ec407887680171df49b2800b284d) (q (ReplayFast.packedGroup 6 0x1ac034806700ca17fc7f588b105e64e3c26546438c36187e2bd92f08b7f3fecbcd85bb8c361ad439944c387fa5c4c0d6962c897f25d48cd890c88cf019c032801d0026056c0dd814286d7404c81e863920710ca62f482c18276532a146c4a12fe9099e04f832884bf059441a423d80d23ffc87241bd8732603a0d5d2ab137105c638c85f881b7090c38d8a7d10e605c43ca911e808b0ba4a30404389861cf2000c045008600040a184030bf101de0b28f6e80b702e410640458012037c066804500ee016c50581930b4e036a02dc05b0002002402280770356010c35182e90d1e230c55280db0af6290c95385dd14a621e443d836506d61d3442386eb04be06f411e425f80d6019c032825f209a1704805425f80d601a4033825f242a45ac8fa81650581097e0348067000a17048a0423d80d601a403290572432001494841bd8af6010c461805b0c3628141238642835728443478aa083271a343478a1281b7002402280db0d121a6c50540db80d6019406d8505092e1c74439884d008a1a3c0de40db8e3201dc00484be80ef0114004868b0d42282a022c077008a010c000805b00d6019c03281ab051a232c54c86a105da2ae406d89392c5608f206dc05b008a0a3402188cb01b6091c50240db808a0a3400082e905da01dc54c819301b6010c06682668327097c2338a310086232c033806503264e8ca65419383ca010c465800100d2019c03281930b7644ac8948ffd224e00dc2be820b20cd16ee0358065031a40542df8a4c8327019c03281931ffa061c7f14467819a004cbaa425f8086232c02d80db019a007400984bd04be24340aa806700ca5c2409d95b4851b1a8c0d5423d851a278c9d587ef0af62134a25850483570114021800127d2100c0a14077808a1a6c34c93e8808b011403b917303560024504800100121c7443e87f700865914176828d12460ba406d80cd00ce019400e80130bd2119c25e825f0479119e01080130962605486f41ab808a010c0d5869b118106ae34d804500ee45cc000871d10fa1fdc176828d035624c2146c05b00ce01941b389e310fd06ae00082e90bd2010c06d80cd00ce019400e801304ce06ac11ec1552e1101de02280090d421a5450440458002011403b823d05d21c744398467109a2714a308043003a004c0aa95130c2e28ba11ec6590d42029402180db019a019c03294b30bd2185c916825f2e1101de021823d2c89011602d80010e3a21cc42686590e3219a4021806b00ca1b9c32e865b0502011424b85bb081e0eac30f836106d60d9c35285050af65d0c03b85e91146231c3ae88a880ef1ad400480690eea01dc3aa8743051a3e823bac06900ca4a0c813461f8dce196438c86690eea1a922ddc00107d6119e0a1804380020fdc00080090086119c2068a1288cf000402185bb08ce010c34a8009141241d4491838521be4b6414080090eba268a233c0090086119c8b1861f0e3a2e2c4399589109a185c50494b30cb5187e00080090086119c8b1805b0e32284417682e90e3a2e2c43c95890e9a27fc5078c6d2ef2437425e95c12d961ad4b0245bb8802458a25fc6a5142e187c86f43f98baa4dda0dec65b1519010e02d84bf00860d840de83f90d42119c34d871d10e60afc2dd87ad152a3fa4a348937097a28ba3d6c05b06c20d9c3d6893115221d744dc47ad8e3a21cca3487ad0c2a24aa3d6c4bd0d2f28ac3ae89a88b770d844b7896106ce51a448b84bd129d0fe61748000837b010c1b084bf00021a840de81b707f245c449c82e9035712f40d543f981be033434b86170b4a5b720dec001081a010c350846706c212fc000806700ca45c44ba89390d360ba454c83f9037a04c41d787d9107a544c51884bd81660cea1fcc887140a185cba08a3080871a8425e84bf0002103450280430c2e28c4ba083f88087000402184bd0f5a06dc502840d2e9e3e0443888330a020bb42dd85c500b601a43a583c31f351eb6000840d2e9e00041768fac897b1eb425e8000910f17cc52647ad897e28145258a530b0e185c50c477580d60194052976314a516ee03580670c3616ec31c9241229112fe0008401097e1dd42e4871f140a21cc41485c90d361eb48c388ef11f65e0c475861311e51eb64b0950f129e184c4ad4775802600740ad80db019a019c03282650379187614088db0eba240a25fc001081a2434000840112ea05044ee446788020002134c4230f5505162e795368087010c2f98997140a262c46c8001230e100449f40438086019c03281bd0262262450280010b96522c417887b0e3610344cb404381b6033413286151315000602d84bf000218744ba891f1196010c06e80db00d6019c0328a05028a41e40a681bb03825c4c11c85c908a229348a6924d08c6170498f4145897e281402d80010c3a25d448f88cb0086019c03282691ed206ec2318a4d02624662021c42313965c4c7a68131029a071c4868a4d140a50cc88f4001940a187448f806700ca17840008043047205141e3d5930375051645295650e26233a021c06700d200041ee84230bc2276a000c5e10c3a010c0a2800112aa508c1e3814d2e2626b21e3c91f00b601ac034806700ca09a489691b9234a404cace93828003051402185e100b6247c06d80cd00d601a40338065110e099c453912d23724694809871f0786508c43e8561043e) (ReplayFast.packedGroup 6 0x363c38597eb1b12135c7c5866b1f0a4a7cbd0835a857311ac12e81938bee4afa0c4c13f0d3e363a09fc0011b2201ac6b68d8b1b06269c0c497bf0d82064c37e8711085657043558d89253e1474968813f0f565cbc1c986fb266e3e2c7c8866b1f0904fe09f8d808327362c6c881891b021b0409f873283131c646c186131b0a167cc18970d0bea3f4209fc61b07f2361206ec43d29b901ae6c186151b0a2ed412180dd1b1e01ac65b89a1134a06240c0813f1a765c3438d938314fa21ec2128427108e100431f86451f123ee42ab80fd035a06d44248f671e961d4cb194189976a090c06e8d8f08ba2c0c13185ef0bfa3e3a09fcd910e262ed412180dd1b1e04fc23184230e6e186c1fc8d80827f03746c787f110ea3e046c040dd80d632dc6c8870b0312101495f8d8501ba2ed41218f89035a069c09f83972d165cc209fc1891b2201ac65b84051b0a4afc06e8bb504863e240d68f67027e069c7b981b51e963604385845d1b16269469d97b502d2444cbcb8faf211a36342128fb70b025d9a0c4cd830c2a2c0c22e97b900d632dc13184031f1105861b3846102b31fcc3a696048287361c6bf98310b3e12bc066c4a31f8501ae6c28d9100d6363c38580cd1606037e09e85e30c4a0eba066c0cd0faa0ebc0a08bb501bb18546c140cd9b0a36440358d8f1b161fbc42080cd0b92037430d95fd0c7a2ed42bd81432612108c23083610df6037c6c241438d82037e30b983081bb36146c8806b1b1e360c889842308c6090c30a8bb4819b36440358cb31b1d01ae6c58d832e1a4bec38d828110e620a42d884972ef2361c25186131afd01a698c864480cf108c20a909108c50196327912e80431704692401f80020544b804009a67a05e2000c0010d46002200ec5f72fb9002600e80090efd007634c80008027522ca81882c8003000406f80210026007434d84b6803b185c0a14001819a0bb4066801d02b201ac1728001028603341c0845d01ba01a40338065003e0efc96a913923ae406c187818923b6468423681f923ce5f3c999917c80d7007406682e500d505660ac81610bf1056600e828100d601940a183bf00ce01d61038a3680d74b540b088a8803b037c06680010702058403585c90d36007445188c1114a0a240c9401d80d6037c280869b019a0b942e4801302c200740ac80010702019c032957f21f6281403a82bf2b461c6c439887b0faa211c1e382b912f10f1e066800107020e3c0b088a7051224dc2c3888f12490afe0338069000203340098161003a0564abf846d07ba5f3c30e89968327058446592fb114901ae0098161003a056406f80cd00020e041c7836100d6019c03285051fd615ec34d88c91146230445286f105125a1206fd3e902860334000816100ce01943a785ff01be28dc7f5846d2925037e0b085ff019a037c000838f0222050c03580651162132c30b90dc828705840a180cd00020fec0c982e5077d08f6172882683570d2cc09419382c200740098154831b1774bc74161819a0b9400082ed140a064c03380650bc2058412c83c682c328142f0871b10f6211c00095570262517c0c6816083272afc06682ed0002064c12c962d1395064e0c981ab0b9212fa0c9c1930357033417282ed133a019c06682ed00d200040328a7908da0f744cb82e507024fa4be7869b2b45064e0008abf0986272a0c6c00100ea281415c8466819b06ac06685010bfe06ac06685010b920afc2bd8193031a08f411c8a0523de4fa211ec19300ce019444b81ba831b000412c818c8327101c000418d88f20002066c00100ce01940668a83057e050a066c2bf035615ec035806700ca007400980cd121a25d433a8153119604e400493e9047a064c35094f9154a2ae43ec874d0dd619ac7f89115031a42f233ac001080e1dd2066c6750356037c066869b22ed19d615f81ab0af601ac0348065003a004c3d6828102b620d4aa082f30e9e1a8438e8873109a20a45c588d512c222944b7982d0bd208f432d97430cea445241ac00100ce101cad447ad857e004c00e815b035615ec000806b00d2019c03287ad0e9e101c17480090d4255047f290d521a6435c86d90b501ea0cfc0c680052e8623223d6c0672b52050a15fc1ab0f5a281400083fb0af620d415f932d0c8920d6421887525bd1cf6158833a835720d439e806b00ca06ac2828497140a1784a9b41ab8b9206ac41a873d000201a403285f907fa1a6c1798281110e4aa452048878b92221c2e4871b10e620a400083fd12925c4a443c71b10e62134140865d137106ae41a873d000206ac44388af080e17e2457c06b00ca141424b869b2931221e034806505e61a6c14092ab12c11876955898e835720d439e81ab0d36187430b96dc8d2f4994902866b24f106ae39e8835110e172438e88730c3a1f5442681ab0c2e1a5a453d4f51181223ead7861312551a5e511865d2b5e0a0434b892483570004a34888f05020ba40d590cb02c1223e000806900ca0bcc203950b1181187638e88730faa584434d871d10e61f5447d95af11a2187495548358f5a221c54c88350502568c4e5875d1561221e34d873c906b1eb4a3789748eeb1dd400047ad80020fec3bacabf2196272a39ed3e90e9e1cf40988a05001222bc8f989fa8e9f0004004840707f659144a6874f13f51cf603380650e7a1d0e2fa81c08e7b)))) (q (q (ReplayFast.packedGroup 6 0x3eda30ec043075e1f6c4178b8b1be24afc2e485b284e7067c0218cc904e6010c6f88067253a541c0a08615178909ce021819f1992379420694eb1629067e035806700860e640cf82731be2184c6f184030d320ee495f8deb02621724a6542738086067c03584471a8e1874a3583990846019c38e88710fbe0f24139872d0e5e5b44bb984010a3e0ee4312c1470bc509ce211804300d6111c0cf8d470e3a21c43ef83c90c3a189496a84012da1067e31b819f05564ad20cfc6370e5a01ac03386150c3a1cbcbb992d10c2609cc38c839900864b541de8401033e58c42fe82630b3e3dec7ea8fc91f1e3f442e086391c8d18de139861d00d6189496a840100d60e641de813104e658c4a2b462580021c64035946b0732019c14c82a918da6082139c61d00d6019c312870b08064afc13985f68c4b18740358e750c4a0d841b38c6f060e536a312c42308c21fcc3a68e7500ce398c37885870c26390a30fc6cd0ef509ce000839907720edc02a92bf0c2651ac0c08147035e167ca0c8f4b1f6e3ec48da87530ff218ec7da851f04e6183cc1f461d9cde010c6f6842300ce187c73886251666100430e46258c4a118c11f861517bd18963f88875254e392230fc4030c3b01ac1cc83b728fe0b9463583671f49178e00096b288cf16cc98995fc857f000414c969f0caa60820b0c26523f9019e72a82bf1cae058472880431bce119c3f888430bc60d8437d857b00ce108c22f89b70f55019e23387f102c239440218de708c6090c5ec8067261217d48838fbe80cf00040358e55057e395c0b084670fe2178c1b086fb0af639440218de70892112c30e8e590bc2515c97881310c361cccbb986fd26aa1ab408280668c3b0afc34f8e5688cf0afc72b88750e3a119a2f1ce55057e395c0b080431bce01ac230842306ff5e5c3d587010dfa0dfc20d42bf8086379c0b082bf2b7a178c72a806b06c20d9c6348307137a50fc35786550a8a226a2f1c2bf1ca2010c6f381612612108c23087f5108e1b9c3f9874d0de238ec15f870b1ca2010c6f381612b7a186c30b8bd92bfa17243128728857f1b9c0b08e510086379c72a8a0113fa01ac72c82bf0e3a21cc43c887d0f821d343fb8c6d137a31a41b392a110fe1184b0e85810b1a084c121834d0ed21ab43b082f50646259419241618002010c6f38e55140601ac35a86d50d821b4c72b85e31cb21874211844b01ce3954035816118d20c1c1c183330d32536c1408e5328de33722f1c5e31ca9187630e8e550d82395c36a86b51ca2010c6f3806b2d1e033c114822f0c6e0c1c30f8c69072a5ad41b38f8704862f6231bc41d00d5056612181588c4b5fdc2068b2c8c3f3954035830718d25814431839919ba567c34c8e528c3b39543608e570d6a444c15f8e588bc71ad436082bf1cad12fe22486d50e6905660ac887e88cf1a7c72c43f98caa226a15fc71d10f21d340218de71caa01aca58960506c231a4183875d29b60a0496c8cdc828702aca1f40438086395415f806b02861c0437e872b25ca0dfe2ae86aa8287010c0a18e591caa0afc03584370e6a5e5c35a85791cae52c41b092c708e9050e000806b086e58dc2048f9280870afc035862702860dfc204804286ff000421b96373076432cb168701298e0c2cc07404380d610dcb1b82bf0c4e18a40a1837f0c36101c2fe83f918da119c00082bf0c5201ac21b86150c06180420e96151e9a3e0c3558359061a05f40ab808f0d9a530480f82cf1ef60ba41788f6d1f9203a47d0811b1f323d4c0218ace88cf0fe47238e4b1656393497887770b0e2f5c30b8e3887f34704bc443c785ea5e121bfc00106fe1b04bcb84750df61bf4ae0933682870afc314861b00d6397c1e38e712bf64ddc11c81432c590f1e0008e4900d610dcb1b8f9308162ccc2eb83f5166639246a7817d02ca1c9c7bd41439c9210241f884071a9e17f40be91c102850afe03594f3086e5eec7f9929f2a4a526c39c94c122260ae6ae385f51faa3efc7d08fc91ef617041e18d4c82872ccc0b28f7a80d701ac6c2413f8d9a54ea035cd8b1b2204fc3608d83134e01ac6b681431b1e36042ea82b90dfa57046bf86952ade361a15cc0010d825facbcb87330882186c1bf861f0df5050e34f813f9b06184c6c68d7f306204fc15f8d8f028660bc15c41439b221ce430d8142857f01ac6b68d910e16444c984861b0d6a36041e383931ff504fec18806b1ada364409f861b0e5e36040a182bf078f17242eb947516050afe2cf983100d635b46c8843d1a7604fc30d81431b0235fc6c68ffb108620dc97c8b0308163eda0a1cd810f3e363a09fd8310b3e04fc7e986371fa2050c2fa42b98d6a062638d94af2f35050e34c8142827f36440358d6d1b0604fc6c781890572444c6c286130b3e60c415f846b1f6d0e4e435979a857f167cc188f8c857300040c48d831b2201ac6b68d8b027e363c38597eb134e361415c81110726401c15f439388da0afe7c6861330610ae615c80011b0636446c08d850c52186c0358d6d1b1604fc6c7870b2fd6269c35a86cd0daa1cc46c480e7057e097458185d70c7e210c41b885725f2171469d815f07ea4efa15fc13f1b1e01ac5308d6c857300046c18d91031236340358d6d1b1604fc6c7870b2fd6269c9848f512e5e0ae47c38f910dd23e342cf85172872360c6c88d8b027e) (q (ReplayFast.packedGroup 6 0x23be00096fc91d700049ce48e980024ec246dc00114d523660008f7491ab0004b21437780020dda468c0012e5d233e00094849173000445c48cb80025aaa44ec001113923260008a8e918f0004b1c42578002095a461c00123bd230600093fc916b0004b7f48b180025a4a2c9c0010b2522be000969e91530004b1748a7800254aa452c0012949228e00094b4912f0004551488f8002510a443c001287521d600092ca90d700049da40e78002039a017c001005d21163608307108921a636089bd060e1c1437e9409083e1574399485785ca1bea422c3f90e65210e140806a906f0e64385844728f520d62e48cb29043090c43f47f189462ca23f1c399080251fa3c9c36513790d1673a8e43068a1e4c73147b38d82145cbd195c104fa1bf43d6c3572f2d1e7e96886828b5f1c4c2d747938b0e4a223bfc13128b51dd62f495688e9f1c04382839b0e8b5e5c97b842a8e3f0c5c55583570e6919d632797288b8713145ef95091ce116be000843d3001158e38997d88ab70a04bcf450d81660ce2264c35704fa119c4cd43f9a8120fe4215447f80025f5c220983706ee5a0a1f4c0010e260fa223ec0290b5d119e37f94d10c12502a1e6c20923b906e636995bc80d3193c36686b2801f01a434a800f1cb6184c0dc42b9860e57bcbbf41b9801e39ac7228e652a26214c417968d1c9d067e05e951f00a25de20acc6131cb50466ae9978280d7100496a4069801e396c30980690d3201aa066c2432cf101ae0078e6b1cca39dc722859f095e0332034c069001e457a034c00f00d633a40348e7880d7003c0358e5b0c2a2f941cc8e651cf239dca238067108639ac3098e452dee090c3f18df280d3396ca2b81410c2a2f92033d2a928ae0a04021c13128c1003e035804300ce003c0348ded0232444c30d8e5f0c2a47645ef82b9108a180c7a6411980d2397c8ec804300d237b42118e5f00ce003c30a8bdf250a211403580691cbe108c0078067008637b430a8bdf0486118c3f788290b66100c098971281b7074c20e406980d2003c2e4870b0e5210348814069801e1a7c0078067008601ac08c861b033e01a40dc93090d6a18540f581590c26036c1e68dee81b7010c06d84671bc62f14b2581412635119e15c8b8117aa0d9c2c38ffb04f321ac37740dba39653b2034c00f00d24c2435a811900d609e40f5819f00ce18a4313870b097e010c06d43cd9cc20ae45f042738512050432e93930b650866b42960482b3332466f8b9319ca30ccafe886b2c09036e0ac919b01b505666648cdf172633940ac8c3280d309e408c819f00ce186c21182730c2601a4257859f04320ae45ee8bd509463f0c2c38be08573050423342199cba2f6c71e91cb255903362c380cc833f003c385806700d60e640cf96a90836106498481eb209d0466033800f222618543098273033e108c034919b0b3e2f845eb8bdb17aa53ac2c38ac9081a3eda034ccdf17263394b1f824300d1036e000806b11d22f5c5c98bdb17ba036c073946f2e822e04140981717a9036e5c98bdd079a51ba007c00f1ce24e340078e7100ce01ac38f8873105216cc09880db1cce18545ef8141098a0aaca3040db826201ac955828128c21854b0784c4801f571c06d8695001e1a2406d400f81b61924033806b0bea046431493ed1f92018c0dc8fbf001e1cac15c86150c26180c30092ed2c9e58547c18f4d1f9a606c332817f2096023c2408f6d1f323dec7d080410e89003e00085f500d6019c06d811903723efc9f68fc900c618a431395610c9251542a48fd72b821834186830b069a158c2cf8f8301ce3f44047821901d25dc4064800f0fd23e8421783c1059d0ae600095610c92199c14d82ad304258bc28f924883731cc408dc60128a90466035811929e61cdc39c8ff3253e497ca60949b057104660cf8279037239345eb950919b5036e033806b0232036c31485f52b8e184c3018601095e58547c18fcd1f8a1e8423f8f7b0236085c0e687930f6618ec2858fd10a565d1c7b24345ac1639a206dd5c7000204640988067008601ac30a813f29e61a9436094e50e721cccbb985f50892112c380851d0972181c7ea8fd701ce1e8420f8fc90aca03a47bd929f0b823e846f28e4d17ae036c723411980ce01ac30984af0232180c30085f52b8e58547e68f6d1f8a11fc1a286c11efa50247eb93ed253e157c7e48fa10a1a4e842644119ab8e01aca79813f00ce184c257855b0d821cccbb985f50dfa12e43038f6d1f8a3f547eb842b1f923e0c2b2929f08fa046410d8fa109924ea40e643458bea019c03586a50e22193c36689bd2b8212bc2cf8fc51fa21cd40cf8ce104f2472c8d888691fd20d122adc13f0d490f365c9828917b90d9600093c684f3185403341b984e6067c21181b908c61fbc3f887d510ea1c741e641b9ab8e067c0dc8ce723624dfc1e641b984e6067c035844708461c6c43a82792a0a1fc4a6f81b908c109e65d59195195906e60dc83650b8217d47ea41b981f21c6c4388833008601ac223819f0c6e103c0c082791faa3f3c2e181b90902156c7aa850d00f61d5c40843cd99ce46c41d74365a5a217d47e44279884601ac2238279079a09cc03380430c2617d4923859f1f9a3f441b288210a4e051231bc5f50c3b571c7dc42738086067c66482730c3a010c6f48141178a185c6f1859f2c96) (ReplayFast.packedGroup 6 0x15f6019857c9fab15dc9ec48fb812a23ea45cd46b117133ce0708cf29fa70d8480e400586960012492c9c312492356b1b88d49f9f260c62b4acd97962b341238c0e97eb17845fa4fcd829a39427e1c05727f53efe9e2973b02f53eb6b068e189f4b173c2f48b069f43596c7574f9baad22faa7ccc2ed097939a605690e6926f24dc1518e6928c204c438c868f1f27571ca2b4f91973e57a27c6c04f0092482c1794f8585462474a3f839b1f0a4fec0588f8b86763e0c19c4f858a1a12f47c1c375062d39a63448e689eeb12247b4c057096d24de34489369eab1224b9f4f4d9e9a003a72bce5708d13b76be1951127e5395e76e8b1296f3035cc114937926e1a3c0078b791bb6100496a82810bca395a5bcc93716f2376a7a6c5d90be22d4a76ec23f17852de64c18b78926f24dc1cb871107d60b341ef84471cd12d562d3854e926f1c445aa83fb12fe24dc76e97d312ea1b5c39986271b693b765aa83fb0e321a3c2fe800f1cce3ee26bfc2a900ae0efa5aac68f1cd20e64a3587110e322d5420086252e264b542fa802d00361944974896f293608aca404b559ce2260c38c85fd04c63e3c3bc8d7f16a939c638c95c69cd31a3c007940d1cd139ae43e87f710f21d348574e69aff63722733c5eb0be22d52732c7052c9a1972451c44b0892228a509ca1325a92de65bc8c2b26963b72730d0bb0e6d393e20088b51c9d39765df8a03161d395e9548f289ca3185c7284e55940a260a729d6f51c01394612c971f2fa602e2727c89d0052178a725c71b270621cc1b087952b860cea6f1c1c31bc65c12312c4010c4a5c4a723cf390096375a722c56b0ada54ea71ec2a9029e517a71dc4372f7538e60a096f49be31784adf4debadea2fda6f4c2410c89379e2b5856d304937962f08d1c98db31b42624de3838a04740e14d8fadea3ae26c6cf4d20f6073c3d180e69b13178468c4d87a53e0cca643c5e1190d2a8e0eb8aa29b07006414b97549b030abc0a794609aff304411f8e189adb44d49cd4d4d9e16461c60d4d3b8bc23c62209c5e11e2108b6209822d02bb05741dc4d339a4a0aa414c8ce49a4b0edc1df81511169339600f88b5077133861cc92d519c25f7c9744ce187324b54a24841889870e6c2614cdb87120d3a58acb15066533260808336995b0aacbcf4c6f82ae3d5a636d5070282309a619c0e1086a5b4a0d8c1ad036211ca5eec0e12c452f6e2a493eb0da614825ecd6eb02a92f5e22686cb10292f561558f7e978b0ab414d802e976b10e41ee43d781a203942d243cf879e0f5c0e04baba9a64c1c2d24b93946e2d725c0c5e12cad05d61f9843b02ea0f725a7c5e10b9e37fa596c1bf0382020c8764b2bace64c9258ad57b066d2c0e81d90fd031e46fa567c59b0b2a039a564c0d301c6099255fc5cf22792ae61c2875c95633d34b8981c727cd2a962fc8fb8954716ac3084aa188625a9254cc6ab0d5a148454ac02d061d2a46129847284fb09f435743d187a20f8a547c0cf2cb91676227844d0b2f165c2ce80e6951b144c01741b7836e069c1f14a8397e233e2540c44d01cd29e6221844501cd0f461cb83d102f204741dc4a6b8b9e4c0a530c5cf2fcd078608f81e0949b54c42bc8f5081bb0fcc06e45dd949a3b042ee8b64949b17bc2ea8b4e94970fc41c6847694871c5416683f7148228643294a4187465c9a518c44715011b6636c86d701cd28be1b3938293bb10f44ee4a2b88620fc4ad049b98e26111c4dc9386944705049404a1985525e4a50bc39925c20fec509c2a925d25c4c508c11f02a9283eb8d92709417147cbbf4a0985022182502c39907f651fa501c5e92d7927fe2bd916693fb147c35546d187f62472367c6cf0da2039a3cfc79f287127ee9c083e6906f111c41b89f992263d324fac24313e3027c7ac43f98d820fe4bcb49ef8c5a4f324f3c4370e2654c44f38f5086ff1b041bf49e7a09e5242264d239122e5dca1fcc4c907f11e0e12085d70f05278e2048964921b10f47a883f3121a11da4efc407154d277638983f31271276e447833493972f4c39a49c58e2225924dcc2bf2bed26b611f887e934f26a44d39308935308d4b118450934f1c2c3988bd301c25a3a4d1c3750706039a4d0c0d125751cee38886cd0e75256e0e7837681b7096c12992c70002036a295c46d12b5149e29589a10a52149c84e49a1a4ae14b4850452ba14649ac2959258933b1cdcb1a8734929f1c2cade9749129e4f324cbc9e32365263eb33865a9317145cbf44251838a0704128817e93131c0c3839670929f038c36f44c3af8a0ef21a7c615086e58dc23a961904a6232419590c50e721bf42b5888b26850cae21b96212cd61cd2025c4c3009506f62038964809710dcb1b839907d206f47a683fd2f7a526c865962d2e260cac025826f069e095412e8147045600bc188851f129d23a61c688e88177040c05d40018002407a4bcc00122d125d6000983692df0004c1045ab800216aa4b2c00130751246000849092c30004a64495b8002401a4aac0012b291df6000877c929f0004bf6494d80023e4a49fc0011a650fb600083ec92730004beb493780025f52498c00128890e46000839092570004bca492580025ec2491c0012989194e0008652923f00049fa491780024d52403c001100d2436000936a920700049ae48fb8002562a479c0012621))) (q (ReplayFast.packedGroup 6 0x1fdc62b8bbf1b7e090c43f86951bad08866bc80fd81fa019c0358042839b03f4112806681fb029c38e80fd00ce072e6bc88790e9a315c6df86951bae4a842c4869b1b1503f605384c50e3a21cc3ea89832c22029c0338719098a1c7457180fd10f21d3460885e10d36170c34a962918d905162c392a081fb32648c38b8c80cf03f4033871d10fa1fdc4398795014e010c0a281cb18363c2c1218463084637242008ab08397072c38e887d0fee21cca448c57177e36fc121846908020c6c7c48fa313420c4a0e5c71d10e6058e4219488828b029c4c18dc9008603f438e88730ab6522207ec71d10e61f5405384c5028a03f438e88730faa41d4b088b8c828b1854af38ef081fb584460d40679c4203f46bc8e050b9e019a07ec0a718c641d426240a791c20c640b180a7177e36fc38e887d0fee21ec423887310521e54121896708d2298c2138425137e1784322942301fa08842ab875f01924d246d485e1048619140a296f5284a04d40e641639af2029e20884c51716050447084c5014e30442f0871d10e620a496c82810e3216c424b86670c8e192c6118bf90d36170c2fa84d5026f13047e440a791c2058c02184c5171605045df871d098a306c6088b8b026e4b64143890710e21f7c1e580410bc2241438e88731052149418c81810b6254a4603849b17be1d0400880870eaa1d8c3c687bb102201e405381cb05f6142c7a48f3f1e8a3d3c18180b103b22a320b1c04302c62c042db850d1b7d16de158871d10e620a46c094610262051c49284970b6d2c0638e887302c620a45808e971b365224140946102625bd473e4b018e3a21cc0b18043109a1f8ca898dc882c7058c47084c50e3a21cc3ea8b012c222faa580c71d10e61f5426296110e3a21cc4148bf92cb61a6c5ef416391c21c7443987d5098a58445fa816295c738648c38bcc955754cc26248e18c2e2382524c49d001d238647086151d0d2386470871d10e620a45248ebf2cb61a6c72f4a498e3a21cc41485e10b62252624e88ff8d36003a286c5e10e3a21cc414850d05ee36a2470c615024d22ce15883bd11661c14b2344a58262053c0a384a50b7122ce15889c3077a24ac382917e82bb50ac0ae4785880251723bcd513283501ae155806a85ef0ac417b45c58e0a0e741cd8667095212b401742f785ee16c2208c7e3008507ce3808aab08221cd20e6c1cd03e505a62138169079115861c886fa85ef5bd424b813105ee199a286c2b11b02518409881472412129624b892485ef1c14a314245aa920cea11dc4a9116908966568043adb2010a0ccc23f1825065eab48cee82e3543458741639f36306a093cee72d3a3bc2031c38511c1010e72580431a962c046ac92a7269621cc43c8bb310521d34031812718921a6c7fe8d4e824f0aac34d8d4f2cb6354c25e82ed25aa3e12031c0431ab22c049a58bb3254e21cc6b394690c2e354a021c71b10fa1fdc0218063024e320c5a68e050d2a3b6443f82471d7d04ce24e85b0824f018c7258043126e1c6c438883310f21d34093813315c6058c599869516ea4a842c48b6282c71a6c021413385561c6c438883310e620a438c982d02ca22cc34d85fb044a1a54176813309823fc4611413398d6362c737946106ce4f148a54127926e5b3c71488b309821a6c6f640639c96010c1558063169a38146d4946102623acc30a894917f1018e725871b00860aac43988290e321a6c2fd850d02ca089417694db024e3dea021ce4b126e018c021813316662dac25080a482671c642fd871b10e6018c43888331052059411288b305d223fc00784c11ba1018e76492a9050236a4ac994608087392c38d88731052010c5b592a9161e0a0447f40439c9624dc38d8873109a21c402184db02c621f43fb883310f21d3441483ab305a059445985c500c6158435081331836308c4828b8d048a309ca3492f50ef208ec25d92b7254104ce09989831b9104ce38d88711066059445985c50ac2018c439887d0fee21ec3c288790e9a21347e789831ba2375c4e0865b255612ec43f83672542581497a84a5050a065c11d84612ee204cc17b41638e3621cc4148b211c0a60b45e689831af1010e72582a30e3621cc414816302e2392476484a10b72010c6d441639c9624dc151871b202a21ec423878510f21d34439884d09b61a840b88ed1169a29247648ed90976196c2528ebf1b52091cbfb94610c8a04c42ab858d032a06640b1875a82e3392c151871b10e620a40b8850d961e5184b4c8b6282e3392c151871b10e620a4c16816502e214348878f468a1b0a8c80e850d097a049c1769156a03b20a4b7a813128c23724a348d9aa02b21cc4148b211c0a60b4b408bcc9c971c642078e4b200f17ec7dc4e4b8d361c8443987d5098a0ebc9bd861710521f54a7a8b4d16d65e0c59f4b03a53e0bca093c17b02fa526c9eb812700520384bba4949847e392a47fc94928c1089658188ff2a79016e0be949b278a033c112805a960754f40be93c5044a2c0a122d6971e8d065e0b2818d032e08ec122875a9e8f2b447a38bbe9ffb3ff47ffc6951ad13ff695085891ac53fc64c18dd091c30ccc19d929f11c13f9656691be98272f3c1238c129fc71c643524acd959a50c489d8e169e8f010c0c6462587321892050c0eb01411046208904487ab0f547a34fd7aa9e1ab2633c3f518cd) (q (ReplayFast.packedGroup 6 0x65416b81b712fe393c32a802b05460fec238868d0a160a640d6931515c64bdc5fc82a10d612fe61fd8bdf8b86003a5e6d29b1d4e5b9478d445b904e0edc96a84710e0a089c9ad86fb2b021b0422d4bb3a4ca55ac81d4b75aef61ab250bd2d10cee51524fcd36113f1283e1ac830e87fb1ab4357809b06c906561ff8478801b06541fe800d2d7e0fec483c7b9077d003600683fd0986209c0ca83fb11c30e3c345892490731cb438b4807a04247dc27291f48d27015c25a43fd801a06541fe82e727c2513a1fec3fb100e00340ca82a30d3e1a4c1fe8471044e4d6c34582a905ae0654238800d142e1a541138a052b8e4ebc1af94c111c220e47f5800f08b6132c3238731095e153481d915724ca241c85248e182aa00ac25a88b98996003a403c00d032a1a7c2fd47a7895e170a349c38f03290ff6b5f819480e70cfc03943d587fa0f5423945198a321842006c3fd032a003417583bf0352513a006c3fd032a5afc1c7868b0d3e17d412a8b61001a209c17cc3b707362492006c00f032a5afc0cd83b5028e38f4be982a3016a231497382d705321a7c2fa95c704aa1a2c34a838f07fa0604373845d001a025c116822b115e012c21888b90a321c5c76e8807141e132c47086f30ad640bc805904d20a241648149057043e0be2006c1952d7e066c1da8e3d2fa60a8c05a88c525ce0b5c34f85f52b8e09543458695071e0ff40c086e708ba2dd434994c106be191c26593f3095e1cb430987a726d20f04882903b22ae499400690a48d270e3c373845d0d252dd61fe818108ba2dd25c6c547095d2d869908b6096eb1b9c379869291c348f419f807300662382571c78d07d2135a507cae3204d241e00692768c8f409c90a84e5242d01ce07a8371271601ca252d4c109290656252819507f60bac323441187fa241a0cac19507f610441ae92d50bee5f74a368a0e88230654413897f07f60efc970839b0e024b5420897dd141e1a246ed8939124a11b46f14a0f941e3762208c5f50d321044007419588ba0eac155819496c35cf40e04b4d9bc611ca0caca0f03292cce250967c96430ed40a389ac961f00ac00d815496034fec1df4ae3a41e138490a4ab181a203841304021a3ca455c93b90a524ca49c4010925a951b0ff4c0f85f51bc525bea35839912dd283e38c89370d4928167df83970b75134626884ca87a30e5c38a83d0937f042423c40b7877e053c96a81cd0e7a0ccc05b80d12ed526b633d8807a83a4b4cbe342a1900e121415084b487ab0ee41ea81ba806b00d40198f56836f4c741cb870f036d25ae26b84ca8c8f0efc02493fa8a171a345398e3d0a16167c323872901b2159c37f86fd1c9e151c24a4925afc211c2483c2eb2fba06bc1df48e1807242a2285d7d33022191c95e856d2b7a142c172941125aa0efca4781b08a176044391847908e206b498a97a70a15170e4b585c32b9a40e2459c8b32072138c81a48b389ce556a421c59f09951eee38284948f1b4fb4a6095bc8aaf155c92d478796a23b0c1208bfc8ebf05946b2470d9c8a191a368c5831d4d1a4e93c903b246e4814852834b01ea4d8ca03464782224cbc23c405980b24e922e1d57909ba40ca1f4c0e526510c6e11a978101ca116a0cac4c5032a0fa418d45c1821e16922ddc3b70772015496045b786a61b7a1f4c3fb0d462ad42db83e91e7516de2db86a31db62ddc6b58fbf2d5d16de3518dd900963cea18dc1950636129625285b71c92172c72f45b7a3b2173475f450d8b0a1274b3044a587fa3ee42fa84a50a19156e92d921d05d629cc2abd03b09c24992286c3fd28ea1c041dc814f2fba0604be997b305ca0b5c1758299016a48dc9bc9205207642949af95f3244d129600786990e460ff4be98411262a5e9c1df828105ca11e423882550a163edc2528e468a174af42d39769306510461fe8131035a11e41b08e4708223afc1468f0a894b162475f8f0b094259f48f144118b121bc44318829291654a4764431badaa065418d83fb200d0c6e18d83cb07fe3b645ba8fbf2d5e35a218dc3ff06365f7495f87290e1a1b6c1728479141e101696d932e87971c3c1cb882707fe4dcc21d82d707a10c6e391831a86bb3f0c1df431b87fe1a641e58a1706ba003c6e484a107de0c6c5b143efa4fe16eca29431b863630421e5c3810da228141518f8d27f50d7650b8dda8627456c8aa86e922890c0e2c28302832b38c435181951bda173470241958626065420285f3257e38ca0cac263221e0c4c5e68195080646fa0cacb21027638647028fad106220a43c38841032a4cacb6785c107de13e48dc431b8276565a189c3130d323882189cded1c5e3864a29927f0c361ad4ade8e328607127417dc4c12e410bde2f885d91695058e6508f2d135a2dc2033cb6116d1010e0338d4b05622ecc0218d6304860bdc0b182fb0bc21c84439887d10521fdc1818c4910fe3ffa181c4a51165058e0338d630086359c17d85e10e4221cc0b18d4285ef019c6a582b11766358c1218d5305ee1784390887b108e5bdcb7d8d690d26353a17dc06705622ecc6b1918709890bde0338d671aa655bc6b142b180ce18546af42878bca542211dc5cf05ed08961ae87348443084c9a041cd9166270c1589567076e053c11d40fd9a7e3504ab78d3c814f31dc641965b18d5019e05381cd00ce088407e871d10fa) (ReplayFast.packedGroup 6 0x21c22dc6550a2a1ac45ba848b090a0f5c282423d920e0fec0109321035a11e411e8021920e38f4006808707f60fa40108d1b1f990fa6350800c80430084483897f07f60efc48e8e3d1c9e116c0d8c51f1b7500864838e3d12fe393c32a802d001a021c1fd81b105465f4c172847108f24bdc1f481ad0a2a2eac010848b090a14120d8c00d120e021c1fd81b106370e0434782f99b0e0bca0d8d2e10e021c1c4838e3d12fe393c32a800d010e0fecbe982f906f606c45a6825501ce146cc1a41b187f6241c71e897f1c9e4b8438381b1063608b4a468dba965f0c3c5ba46f79d4e30b437b8f2a843f087c8c842f99efe00341fd868f05f105660ac8f0696530bac2824b218caa0ff496986e28a2b1454358419b83360b5c1ee419b83360b9423b4ae38ae21aba4b6c6550d65116e32a845a8b2725b4751445b8d561ac41ac845a82df164c0b7854e951f600c5bf42c1858218ae3098f06858330c45bf8f2f05823aaa11bc62b046d2a3641485b8940b129c2878494937f42e47dc4961a17217e405c896092db532c7934961a116515c6544907801a0fec35188e1a1722a92459c70516e90abea5b808900920efa14ecd25053a0abc6724823840e5c4a362c0950136032c06c8b548d8712bc5ef43cb879642c233ed54d2cbd142e4b6905d22110ffe01584b4806f4f84483400d87fe0fec01b800d077e0b8c23c825927c10ffe1fd8037001a05340a887b92f9a02220cac45508e900de00683d50bee003401b83ff0e521c041dc97dd05ca081c0ca40758b3e1b1201bc00d0c2e003436183fb2b8e19f46bf850b0b3e156c33292ed0962209c1df817b090604c403a803728ae2cda01bc1e508ba201c00e905322de00dc7b5820723a101d633e800d0d86209c976817b00ea0efa386d02f248a1394921418ba0de062c84246c5966e39346a885a32ffd1b0e0a6913e8cfb003430b867c868b167c1a2467d8a16167cae3800f07f648722d1ce751c86161c731455b8c2e12ba285c50b001a185c34a84ae8a1700341ea85f70a150f5612c814d07a905b630d816c8a17142c006889f22060fec345855b001d142e00683fb077e081cb5f44c3966a2ca42c38b2e88b752f4358441192260f721e5c4ef09ca42b21aec8b31765007600e8b650b0a2cea115d2d104550a8696894c128a905be198934e8247132c72d401d8b0616245a0400d803a0fec09183bf076e1c14024800d0e022f640d78411104e1ee44df8e3f12fe0e6c87081310542145428d851f12ea168c00795c702dd0a8615083fb02460edc382800d0e024b54383983485430fec09183bf003a1ee4a43416fa4e23c142c48f1d02b31c6c43988291b1d048e175801c80b3026c28a8e4e8043230497b86b0803b0fec0068059140a00740b796bf226e116c11382ab05520a64151935b0bee06dc37d869f0d161b0c36286c12982571c44784cb02b22ce47f58155023e048c011891f151e18643088ba1004105660b796bf003a003402c83fb08b60a8c89b82a90bee0aac14c81b7044e4d6c34586fb2982132c360815882df007402c83fb001a05bc150882709860d7428597790d490a861fd82ab001a01641548299054606dc150800e836f12bc25a84850dba00ac32a86b106b206da150c00d02de19f415083cb099519f696894c112d21aaa1e5c01d00b20fec2fd83cb08e21c8c33e8ae309aa0e64a0e467d87f6170a150c2ab054110169cb8556854305bc00e8059080a0654352416f803a01641fd800d02de0edc96a83bf05e61c049fd867d0cf2013c8ee867482df0164006868907f60aa414c82a3054205bc00742a18c9e12d424286b1005632ac0dbc30f02aa5c4a0b7c16f00b21a342fd800d09964b4433b943882df016434685fb07f62814202859f0e1a28dc3098b5c803b0fec02c800d071e0e0417284c306ba0edc96a83bf2ef21c14b8b93fb003606dc0b7801d0d4905be1bd838d071e1a342fd800f02de132a0dbd2d10f221aca0b7d81102de245ca1c405987f6016441397bd0736238471e8059104e25fcbde88b507360fec00681b705e6142c546825d04aa0a8482586a48a171a3449241b7801a38f402c97bd0e0a0e741cd83fb25aa0e04b8b877d0596209c4bf88b50a16003c3528823036e132c96886770d65208e2fa850b80b2142cbee477daef2230c9f5450b80b2517c0d683811c7a0fec96a97bd07365c5c413839d0e0a0034285868d10462b8c5ef82cb91861ac202cc00d00b25afc12a97d3071e44dc15182991c7a0fec34f82d70bea2d840a383b503360b2c4bf8e4f123e0d949d786dd11164cda165c43107c64bdc37e83fd2b76222c4b042a18d9e0b2ca1c851b01cd08aea6086b2836f167c0b786dc80b30a641558e3d07f6003416b82e500b21a942fa81b708f2097412a8b61076a066c59095c912fe393c36786dd095e22e20dbc3fb05ca016415586a51c7a00342cf981108f24fdc12e8e4f0d9e1b7202cc3fb05ca0b5c15182ab1c7a0604006850b032a06dcbe9847104aa25fc05a8e4f00565c14150930d257e2d843be8059095e184c967822b01de22cc72d40ef9cb6191c5fc8c13202241347ef902f2016415c077833f19c5304e272926497f34914829916f251a467c94a833f212e338a3bed2bf0caa09545fc92d10ef92fe637f86550996125428d88c11b210a860068e3d05ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12bc2cf85f5001e0bac4d684ca82130bac0e182271bc502de05a845b07d251fc383870502121a5434489c32ace393c24280b702ba36ea05bc45b054607340ce947f07361c043838f83016d05760ae9454899b37846c8880f0b69042608484a58c2636ea084c1090d46376c05a845b07d20424a708e4f0d1a08de257947f0e0a1c1c30c851f094a1aaa0f0d3950cb50676aae833282130fa448e80b50042042430981e1099a281485982a3070a116ca708e4f1cd251fc1cd891d0042114c02c86dd06023df448f82cf05e606a40ce8236899b02d422d83e902125384727947f0042275c1ea84a70e0a1c1c02c8495099a133cb2f4a0580863c1a4ebc3e9123a04c40078dcf1bc2203c25085b48213008408483e90546275c1c290b306761a2c4ecc7b71605275e05a845b07d25384727947f0e0a1c1c30c851f0d56275c347815dacbe038c2bc815d0c21275ea3f87050c32147c3558707054612bc7ea849492ff1a3c007480f8bca3782160c7070e020b0222dc2a929990fa61f4845a8ac71bf437b410b877e0edc0a787070e021c1408543e98d460fa222dc3e90d3236446e7959910a620bcaf08dc487d300841ea845b016a158c1f482a9053201642d187050caa193c1dc889d028e026406b86a11641116e4078de0849f195428f824f08b61aac1ac8b2e901f0fa41558dcf1b4255bc6e2424f8c9e147c12745639bc20fa415582810ac51b1615482ab053201642d187050dfa19541dc97c30d8a22722d1c6b1141e1aaa2b1cdcf2de64aa2268c49d09423a6a1f4c3b7016a0efc0a78de100421c143808707008636ec160d8350136147c72741e7a536168a0ead779118660d2085c059306902f6ac99712816b02f4351810b05520aac151828100420bac05a83992e2613441fd815503aa106c21181e707d20b0459388e514c62a3a160c26305824aa47f243e98b92158c16041e784c6276205acb1304c60fa41dc90c9073a5c440bb80cf016a098c0f38bc287d3098c09883b50b7628dc2e483e882172c0405e80810042203c08592d51625042e1df82630215203ebe480bc8d7f0d9435f96ee8ac72c9c4728a7c89a30e64b898a1128f10fa6a2b8de087ab010c79d424f8d6232ac18741098086378205ec0bd28d6275a05ec109017a51fc1cc8dda821302f40848399142504262fb8109077e0ee4175839d00422c4c131817b146d0426c028021021106de51b8b1082174f1451b40bd804202f4a3f82a3123a0e6407783d482134f14131822a81df0abcaaa8109067502f605e869f09a102f61f482a9017a06dc1dc8155023e184c01585bb0532008413185f709a21a340859479049e033c0718ff93022146443394b709a6440c51b80ee82171a3415481550056008413181e9101e042c5c944d180420fa415480bd036e16ec309826305d6158a0dbc399116a5e940cd40bd817a1a7c05e83e905560aa414c81b70042167c2fb868d09a222d401784d50772047c4079479019e52dc45c480f85560aa414c81b71b2219ee17584ca89a300ac0aa97db077107a626995530972039413e40bd87d20aa405e82ab053206dc01082630bfe571c33d880f12fe22d401783b9023e134485291bf231e07a485544d1ab8e17fc1318a0528f2033c0719673296e1342502c45314092cd6085855692ff098c015865502aa5c4cc0486f712fe147c5ae4a0585d628dc17282d70b6d19ee007802104c60fa415582a9017a0a640db859f101e28142ff86a50c9e2f64175867b09952816ae385ff2e266024589897f87721c04383971321920abc17182d501a25bc43b989d323ca3112407c80f02f5241e3b996f11a8d1bdeb8186aa8b6f5bc43b98afe8ac717f45c9451981c2033c1ca450f83ba51e21fdd711276e106a1f4c3bf27f6012401092d507ab098c9e285f7045728dc589416f89ae5c2c115404b8b3e170a010c0210ac60034483808707aa241c010804b07d238f44bf8e4f001a5f4c37b83fb140a0a8c05a8519094e143c3808711077216dc072816e8b6f2344238837b0b6d143e49c8975087e11046f3850f0a9d1466010804b2fa638f47278a05005a0fec30c85ab166a038c0ae8518966b5f4c468936c940b008400683fb25c21c1c3808705127225d411684cd0a32281430c45198c4e14620b7c0e30a1e05ba2dbc8d101ce16dc23982290e7129465a88b6716de5d045a146f792fe00841fd89071c7a012cbe98e4f14a21c04a3f92e126da00b437b4a518caa25d44b6c6d30a361aaa49bc8d108e11bde39692f711a2146c4b644d98c2636e2185c4d90a0908f665386f716f5066e3828515116900861fd823d25aa5c4c0cd830b004200343518f3a8617008469d8907004208f472a87e300d60fec96a8e3d28d61894619802b07324ba40ee89370e3200b438b896f0e3621cc4268e651e5108f66ed802187f6008496a9713047a066e218819a847b0084a3589070c4a19540168e3d001a1a8c185823d001a1a8c78385e11dd908f600686a3004251ac48386250caa00b471e823d06175d6c4b7423d801a1a8c1fd80212e2604c40ac416f894e05ba0e1c3990832106c185949b243e070a010c00d0d42241c1fd80212642051c7bf8299001a38f411e802f0132035c3478b212b7528fe51f8a870b96294211ec0211efe0a641fd93212f1a08f497b819a847b241c006823d0d1e) (ReplayFast.packedGroup 6 0x21346dd8dcf2a26048a0b1c3cb02c6185401b8403072a3c1a229c4a3272a544a1cac39528c20a049558ef6872b0f2c0b18037080204c477b871d10e6213430b839487d32d14ab78b6887970e6401082a3060e1d741ba8f90858b5f8c18682c51f21058e01b84010806008417682e928c20e640b14395a8ae544c2f48b4482c70fec13188e502c632a479e8e3706430d9c7c3416391ca098c38e887310fa1fdc0b183950c264154a448f591f0e3dbc1908c4a872b30345018b5c82c730840b18e26862b148435842cb89724f4c35542af88063cea14ec0b1005d0a56007872110e62134746952f1ded062e0c595910642265a147cbcd09a24a22128c3cb1fbd07a625c81e9005a020a115c7f11661081e587869280fb195c03e4201ae320e520e6c4c10bb649920d8c00f1b9e378440797fa8247184c6d0407d86ca01f404c83fc816b412c0ea807f05e5016e34f8de0806f02d401b946b073234cca3f89830caa016c09186ab09261a2c34f8716824700dc05a839928fe260ca358d3300b61b74b89948325aa0aac01082e505d60b5c0d886a30d1a12bc2cf85f7220607340fc84d70c2a048a0fcc0e5285906c601b92d505ae0bac17280b5073251fc4c1946b1a66016c36e971302920aa41558299290600840d886a50bf242e438b8489283a14141eb81cd2d9259a422c41cd87f6106c0fc8a370b6d044e1cc946b083636340ff81f9022506c634789ad095e167c2ff88b880b7016c01b80b52e260e6401086a10d1e0734100841a80b702d402d869f00421a340e68617036107369ef835f285906c605a803700b61a7c2cf92d5055612bc34680b705ae0bac172946b07325c4ca4183fb0042106c6c681f90aee170c2fb9103120d016e05a80370732520cae385ff2e260fec96a82ab28d634cc175805b0de6185c41184af146e487459c405b8d4a19dc3398617090e073201bc0b500b634cc04c8015004600dc1fe8dda80c71a2c031415d8e0e1eea001c28f00060a52077c4cb1ce5016e6ed80370caa06c43554037816a00dc02d802102ba34cc01280150046081c15880ef0d1a2ad2103c09901ae15dc9fc8f7d2ec9057605a803700b600b4247815d04561a7c010820684573df437b80638546346c031415d806e057435185770d1a135a0aec0b500420574103c2b102ef1854783416185565de20aec037091e02d402d85770cee597a02dc09b091634ca01bc0370c2e02d201bc0370d3e016a077cd3325a6035c372405b806e1a6402d80b501de116ca4187070e0a0e6c1ce86a3095e125446792d30132035c35886e081df00dc35180370d3202d42ad80370d1a02dc157859f0bee22e205bc0d101a61b8a03ec6db06ca1a9c06b8b20806f008405a803729061c1468d805b073601f437b82b11bc101f605a803700fa520cb7c839d029a0bac128407d816a00dca4187050e0e016c03e868f09fa1b6c24a95bb1a6501f605a80372df232b42ad831480c71a840314037806e51fc3828707054617e402d80b500fa03bc27f82ef092a596414e407d923a4f14103822a806f008405a85f908a600dc03e40838caa1bda01bc6a10de61a54ae384af001e132c05b82af077e0edc06880cf02921c1c38089d302ee00da03ec05b016a01f434786db0106020427f82eb076e1c1c382839b092a56ec672408380fa1a6c2fc8083092e42e46e795631bc1020e282856d02b901f605a85f900b6167c6c8808305d60abc1df83b70196034403e972b02921c1c382839b1a660c3c16584948107008426584af25da35fc33184b12c9e121c6f082ab00860edc38081d480b7016c05a869f013634cc34683e880b702d402d96f9029a026c69984850ae6123405b81610b424cdc04181c4891b02d404d8d330bea1a3c35083e983621b6a18ac59f001e070e17585c280b7016c05a809b1a6600b4bbb90b3038624720e6c843001d070e15185bd0213082c19c40b79652021633d800e80b702d404d8d33005a04242b980b700b61a8c04281618de605761eb868f0dc5021605a809b1a66006c2428b290a0a0efc04282ef0262258202dc0b5013634cc00d80b700b600b408484850042114c8818d91006f00dc379859e82131aa418a40378042132caaa803705de0b7c17596f10ee6422c62240b7af9217da05ac0b728d602d4312815d0fc6008408486dd19c203840e1410982ba184c01080b5016e1f8ca3586250212116c1cc802b283a1a042bb848d0a1e038467086e30d3e1afa0acd1a70bca453a084c16102ba02dca3580b50c4a00b496a87e30732116c01081c301c23fe45518159021233820e1c02b0732184c2874159816e02d40b0815d28d618943f1802101c2338432a81590dfe125425387230be9056605b946b016a18943f1815d02c2116c01683991ff22a8cb8988670b9204c4244854f03861a8c0ac41c38bea1a7cc08416182ba02dca3580b50c4a00ac3f1839908b6008402c851319c20384287415d82ba1a7c0ae86a1016e51ac05a862507320574345806b00424b5417581610e2e50720b0c00f095e17d42658b2b2ce647f20aec0b5016e05740e180210d464b54035946b0c4a0e6417581cd283a1c8c26b80d301c605820e6c59f0d85070e0ae8021016a02dc22d92d528d6189401583990c321c5c15f83d482bb1a3434780b728d602d4312806b08b600ac01692d50732)) (q (ReplayFast.packedGroup 6 0x12e40fa8719098e0a649908147049e026404d80d701b24fe41fe424f8b920fb4ae38087049d133e2678b490971133e0fa80650972286438c84cf1efe0a649908147072e26d438984e089f305cc52082d5038113861b2802f09261aac35886d5061d133e50c90790e2617241cb8021147e3dfc14c82bf0b56051c0b98b2d255d133695c82f2898f3dfc03244b980ca564cbd54499a5aa51ac1cb89b8892b373c30995691b410e56a26884d1b921974140877f28ad05a6347898880cb07d401080430e3205dc0b48065091e0e52032c1230e221b34327955100ca34cc341848b2fd10e5601080430e3205dc0fa80fd8042010c38c8fb90d4a140428184fd1f6e3d2c7d887ff0ea61fe431d85f91f6a03f422d805882d305a401080430e3205dc34781f52e1a1a3c2fa8fb880cb40dc03241698042010c38c817702d21c7443e87f70c260e52247c5cf0bc2368a1cacdb718a235cc5dc88211b6105a601080430e3205dc0fa816886df36cc6ca956f1b6105a61ca80fd83021c6438e80fd10e61a9442680871e960dbc0b4848e86df1de49e741698e321a9426d871d10e21f7c43c874d1f7227ac27c97cb09fa3ecc7db8fb10aaa00e4a1a84c702d20dbc6cc8dbd0b0e372a1b7c36f097655a44d5875a872b1c641ca448f9ae235bc6bb97411ae90f566de8bbd2bfa35da1e5ce6712fd0f2638886cd079650e20fac02107d6010c09184010e3205dc1ea82e9091e42e42fc83c90e3621cc41484950c2a0fe438081f5077912561318acd1f1d0f2602183c90c2a0fe4380959307790f261e482630e3217e47c79299161655bc58243f98d820fe4399448f80420fac021812307aa1c640bb84010c2e1a84ae380430f6635cc02187b304c61c642fc8f8f25322c22246d569176e280c58243d580421c6424683eb0802010c0bb861707a91236010871907d6010c0bb84011f4a008438c83eb008605dc20095050fee12345868d771b9636f4b298c54891b00841f580430e3205dc38d887310521234a878d9c891b1c6ca8287f7004254fc1e48401094631346cb965316090f5638c8295072b42e41ca43cba94619d21cad5050fee0e546bb8acd1b9621fc62a439586de0e541e4cd752ade35ba1cad569189a2edc6cb8b05048221fa1b7cd9d2ade370214ac6131772280c584417782ee0a541b4c12306fe112ca3584490d824b5442b8597001e5c4c567868b073200841b796630bee571c539836886df003c3608857165617d453995c706d20bac8fe4369895e2cd21b1c4a1047506663608acf2b4905de1cc81772cc6066447042478caa1c44366941d05ae4e420ccc04502ee0e64b31824682ef0a540bb802107325c4c09892d50502108c20c82f50836071c0cc92a32b2506660cc92ab279e51343ca87c110520c8c6f5911f192d0a562008045048f04c485c945683eb04c42d9417782ee07d496a828125564f3c1238f0d23023072123d3cf14fa54143fb846106ce325c1218b8883eb05dcb89813125aa0a040108199969e1c6c43988292552394a0c6d2a9159905de010840102ee06340fa8199048d06360c6910b048f177453e41f5a17e298cb24823f170d0636b248ae1223a2b0a0bbc021080205dc0c681f525560a04a3081311632515a0face23159a385c6fc85ef2562161c35d418d96462c7456c8ac7163e2bfc58b871d0b0e027c955887310f221c4a9f8a5305020a2c142879510321d343ef849906d20d8ca3096092f360f24098855f06de07d20bbc0210802184c58d81770502382c70685ef255105de30994610262382c6a48bc9048206346fe412382461a540bb41b1848e08fc60a417782ee048c01b84030d4206c211dc6a1001d05de11d8021079605da11dc1230d2a00dc20084032172048c3508295006e100c11d8617080217fc2578f2f2c163f1214ac1230d4208ec30a8617052908ee091869502461a8401b8403080217fc11d812305d20bc43799461161e081c3c888b8847700dc20180210802048c11d86a10d2a0bb417482dd05e20e541ea4459abea09fcbd7439587321c5c74485fd2b8e518422c905504c6081c1ca4459a8c217f4ae382630dba135410386fb0a960e5647282c5a02e46cc8ea91ab239247147ed84e100090abe20f8b9f2f5d09fe0708311173d08ee345812282ef010c1578036824700dc201802102460f520b1c64904fe1df2091c12302ee377a091c177006e100c6f0817702461a6c3448161006e0aac201871d10e620a40b182c5047636ba162c4970c92133409883bd0e0e1c041cd839d03aa2cbc25680e50c2a19f20b1c2c5006e048c344871d10fa1fdc0bb82ed0d36058420081630e7a51c4a2a80b728810b160108d7d02ef00dc20181771e7a05dc09182ab28c200841cc869b02c200dc200871d10e620a41628e7716fa17c41ca86151e090e565be8057185e1164bc842c59bde2c8c2f88131092e16e20bbc12302c20aaca308057004219241cc82c50796558434d8037080610041ca848d005e05dc587448d8c564bb222cc4231422106a1cac0572ac21c74439887910fa20a43a687f708b20e54461802f28aa12a435a960518e2546463d43958732052408f841b08460e5222cc4971be62c9c2f885b08247008401b840302460f521cac46108c60d9c574823f1721058e62e83671cad048e01b840302c637840b1871d10e6) (q (ReplayFast.packedGroup 6 0x44c30a848b07d609449e4905502620bc417682e90802100c02b802104c642e42fc8a51031612e2245c25108020dba128c1130c2a0ba4a3083eb02460ef43a7839d0e020bc4200840300ae0084128819b82f60a52089c2e90806015c245839928c204c425997990226066c24644b9897231e2089c05708060ba4245946102620e6425983eb02460bb4178946b05ba5e640a483652fc6007c089848c8973532c64f4113a8d65e64a30814906ca058434d8695090a25b4a2a859f022512ce174848b28c210042018057161e0ecc253c131091b3a2c2298ef48767058434d973e84a3058434d8649059609441d98f5484a3067c174869b02c20bc416e82ed07d6100c128448b880602f20face252db6532c6fd416382c21a6c0b1973f2c9e12140fa436f82c21a6cba543158036006436a86d3061e0c5214ac2632172171c52842458d5a1abc32a85208337058434d9418817b36e402bc05700425e340218123017a193c38886cd0d1e066c16d879e8337015c15180212f1a010c05e868929c2048c345868f001e066c1db891d0d9a5fa4327871106764c14259804f116a122c34182df0b85066e02b80212f1a010c09180bd01fb193c38886cd0d1e0b743cf40bd80ae0084bc6804329c20a8c38c80bd01fa0dbc14a83b7123a12340a78e4f00b2066c122832d0d4a129c0ae84f70a9d0916246829501fa0dbc05e8719300e0912246c2950e3217e438c89be86df015c010978d0086048c15186c1070a1bec2a5833a852b100402b80212f1a010c07e82a305da1d7425e8294848b015cbc682a31606536a07ec05701fa1c6412282a32df2238207ec057091a0e1402b80212f1a010c1518245123a12341db87050e021c1c96a80bd29c2048c07e814f1c9e25b44d1836f045b147c11640fd80ae0914bc6871905464b5405e90b901f9123612280572f1a0a8c19d89d929b5091601080572f1a010c1518245091a0e64a308aad03fe5e72246c2450c2a02f41b744118da61aaa122c05700425e3402181230546104424686c1070a091437d4495aabe013cbce448d817a10442008b0f1ed2015c1518719061717e435282ed05e20cecbd4954901a60c2a208c05705460ef41ce978d080205eca3080bd0e32008417890b904c617e4b84848d16190ff6a018732845b18a439b822d0c210b1615190610e7902f601080572f1a010c0b080658d36125c38c95c72a6d007600e84c280af0194344806517aa019415587190042010cab081610c92015c25484ad116a02f496a946105ba5f8c017811f2dd6106c41c85410d5502f605e861700ad02f6010804300ca058402b84ad2ac202f42548e4e817b019402b8021008619240b080bd2f8a15042d140bd80ca0aac01080432ac2058402b84a9095a24aa02bc0650556008402186950c921a6c0b08123017a0e6496a806b28c20bb416e82f100ae5f8c976974b2832230ca2a859f0da6044e3968112817b0194155802100861a6c0b08123017a593c97683fd02a20b121fec16105561a6cb278649077a1c041fe86ad25ee1cd21fec3bd0e021c1cc1a84852eee1b4c30a8314817b01940108043017a100434d81612e9601940108043033e0aac05e82f105ba0bb4324869b02c20b2c34a871904a3100401092ed02f6571c2fd859f04c65c24007801d100e0944323870d2236474482981ed0af90e56395889b0d5502f603282ab0042010c34d81610246593c97680bd0776015c162c77d118607d618786d528a902f6010804300ca0aac34d81612c9e4bb432487070e0235fc0ea406580ca1a2c05e41778c26116205ec1f500ca02f4b8981310d421c647c940bd80ca1a8405e938d03ea05dc05e8394831b104420d40bd858a07d40c687192b8e02f2162c6a100c906360c68dbb0e32019435095c7092907a61fe809906ca27f4017418d80ca05dc1cb81f50e32008488c871317ae1b04a7297970e66113c25c828105320aa442b84e10d8e165c4358887159e42dc4c281e9001e51cc16b8a41200217f40c682c489733dfc0bbc7190042010c0bb81f500ca008402184b90aaa048c360885705521c6426786dd0d42166c25a800f03d252dcae385f70aad133e2af82990246020e1fc84cf0dfa020c28d85130855157e14c81230d821ecc2af842b28121bf42b1c6010e65157e3608857297a4bdc068855f0f55155603281230042010c0fa92d50e9e0eda27fd5c7200d133e36084ff07f21bec37e9717085512e603281230042010ca7281f5099e07d403280210086155496a812329ca1b0425c83bb029e051c1fe802f25ee5c5c18797a50f561bec068855f8d4248e22aac0650042010c0fa871902ee143e09186c110ae0a6401084b929065254287855507f21bf421594bd25ee03843d582eb211a47f22aac6c10b2a144c21586fd2f2e4f6c3994513a97a4bdc070862d0f55143e14c850f0a3e020a287c2a90532539444e44ff87f25edc2b144f9aeda039a267c029005a0e6c2f144b98e021c143a243ed8bb23ae20bcc0d516f256ec0bc9724849f0b5ca104065849e019469d84b880cb093c03281f52d460fb47d284b887db019438984b90b9207d483c8a19099e12641f644cf872e051c27c83ba898f1c4c22682c907bd0fb624784b8849f093c0fa92d5097201946438713088e5762127c4b9099e298412784cf1b75093e0328a19099e) (ReplayFast.packedGroup 6 0x376402dc04b0226015c0108063006e5e341cb8bd520f25eac7bf815102920a640bc836500b601d43518de080eb12bc2cf91030bee05bc33d80850689018e025811300ea539430a8d33005a018c3a78083076d018ebc6806280eb012c089805700ea02d468d818a816b01d4025811300ae02d483c81470d46066a05ac07500ae02d402581130326520c38287010e0e116c0a696f900ea015c010820105d61854c1a81f50386026cb1d80b90daa095cb8f419380ea044c02b818b816a051e0c98200816b1a8c16040758096044c02b869905562f5434d8cad217217f46ee83bf0b3e4f1403a929b24e10216387824e809702d402b81472b0a012c08992d5073251fc0a392e905525c4c508946b045a076445780b5006e0aac02b8f3b0e1e1a8c7ba941d046e167c0424147822602d401b804b25aa0aa4a35822d2e260e640c5870f057e051c0ce418b816a044c02592d50556015c7718f2f1d565d0478e40b58226012c96a82ab016a044c025839928fe4b5415482ab05320a04b89805703165a8c974827f142206c4a4a86a1095e058cae3925a8363071c0988201010e12cc8fe8239185207c43cb884f0cba3c9a0c5c11300964b54155839928fe062c88c83688317012c116811325aa0aa4a35839928fe5c4c0d88625028e195428f8499057e0d6c17a802100ae044c0259713073251fc96a8281055656cc0d8818b02620a547dc92a3047a0ece56d8c9a83170a5409885c9035a062c11e84b886b7107c1ad8418847b0c8c3e1884f1056197411e418b985a3a9c0c58ca68363008402b811300964b541558295073251fcad985f904c642e426781b0845b012c08992d5055608b475c8e8d1dee5d04776422d8096044c96a822d055602d634f86a3257e1e3417584af016a003a116c04b02264b54b8982ab00ae129a025c113009600dc1d983fd045a3dfc01b43fd8226012c99080368767012c02b8de0859316ac5bc8e1c846f0684b45422d833a0b5c387839707c60684a9c419d8e1e0e5c2dd968a82c7134400740a7858e0b2459740818c5e170a025c081014e044c0b192bf035e1a8c3c68699001e12bc34f804a82c7055404080a7028e053c089802102c65e34151947f0e020e6ca70819d005e0c04162822d0d321a8c11b42c58d820ff4bcb422d80ae0ecc04080a700ae058c089947f0e0a0e6c0a3814f29c200bc4b6978d0546067494f87010e0e080416289a3045a02f2242cd771b7a090c5de416382c61a64351800f02264afc34f80812f961e3405384af035e170a0b1c16317aa015c16041638102044c0b1874f0a1e0eda0b1c05702c60ece34d82c19b5a367c6e697411b8508f6766948b1e1d058e04080a7028e053c02b8201055619240b083b32c9e121c82581d50e02058a05ad7cb0b85029e05a80210226247416084850d3e1a8c00784af047a0a041728dc909421984429882f1af2029c6eb83671f4d121605a815485830aac1df41c3ab7a26a498440b582264c8408982c1257e02d4351800f095e1a7cbe5878d038608f2160c113123a020405e83bf07720aa438282c0852b38946fd8e072e82386a147ced50b963c4a100c4af001e571c2fa859f051d02d6089891d0102008434c82ab0d36192434a81610f0a593c97687070e0217d405a82010a320bbc086942884a31ac435586d5297906c613184c28103044c289808102ab015c6ec4081810206c41ce815500922c3c1d9839702f6044c02b802104c6144c2fc8a3714a102060d8839d072e05ec1cd87050e021c1c0898057004224743a78485306a026c28f802f04a2144c35280810529094602b80210d3205840268250890b044c28980bc87772f6c24293ea847b044c1df41f5819e034c4f741b18226144c2708113077613dca3f81b10a36157c16b85bb2fdd06c6098811328fe015c01081f5047a146c2dd8263217217e452881b1097228dc1b382e32365146e08983b68a271a8c0c943bb85561a6c0b0974b077513de2708b0f02620ecc6d984531b29138608983b8847b08f45bd4415af8a11621adc41510721aca112c2cf06b60892261c4c3164908fe37e842a847b30b411f823c89872b9c5a18ad513ea2d9a0c5d0d913e1044e0c5811304161382259c1310985044e2018057022610045bb8057080610040c58131096600840fa90b90bf2098c26744c38b92164a259c4030986062c17882ed08021a6c39e85fb2a9212cc00744e189860bb49ba44c389861a54350800f0316044c17882dd05da0ba4200840300ae12bc26885fb2b8e483c82491f1247e13840f281510afa42a405c947301a625aa270c4d120aa4bac65244cf83623e3a261c0570226100c0c5813105e210041f593c92172130c34d8592898717e485c859f00ea12cc4c18ddd25363f42259cb0f2e961354265430b8eda4cd439a418b85d2518417883eb02461004201805700420c2c1de8701073a062c588448b8bfe571cb84418b83161854b74836fa58e3982185c2e928c20bc41f584010806015c01083bd073a09461318b11031705ec85c85c68227100c17682e902261d7402b818b033718546dc418b85da0ba4089833b07d6048c0c5954929b2062c200811306de100c5878f6905d20c2a0c5c2e902260ef41f5839d05da1d7417884010806015c010819b0042100413183eb0806015c34d85ff2b8e05ecb848b108227)))) (q (q (ReplayFast.packedGroup 6 0x95412e816e847b10dc9b7962c846f003c7a995b11f9108b61838fd68433153419d42078f7a501a0facdaf1b2213046ea41f1aabe014cbce41e999fa176466f41c3838a5fe40e041b183621c640dbc69b2b8d06c602181afaef2068624b9536833b13f42fa419b89823eca0c5d7790c92593c976818b0daa0c54187877c83332164bcd85070d6a51520c9c9fb0835062e2a49455061e0394aa64179819e59a20bbc47d04ed05beab0814882d3113c54041618d82158ca04415d8ada15ac39c41558aba28ea0a8c51101cd053e183823f108905368778dc282931b5436980e6828f167c9384123a9aa1c7a08ec43f2e89044e12185890bd61912085c0d106f20d5c58a83370a961bea07ec7110d9a158cbf440bd8e221b34bf4813f0e6a15c4220862c810b1a1c50b40778ae25fa2034c6c12f2e1eac37e975280b7321404f8e8080b33b6c2e58f1680af08e423596a70c7d012e05d8a7b0df50126afe82430c3609a423140378d82502435586fd00b5008660a85cb17f9007e1c996f68013334ca5e40038042015c001800928d60e6400f83eb059a57249908f7f2186047414c82a90ca60b243468f06803f000c3468123006e007a022c4a31d2500de001871100120e64a3584010fc61894b31845b25aa5c4c0168651048e25bc22c401f8006007c02b86890c2e1a3c3458200803f000c345801f00061a2402b868f0c26080200fc01f0006048c38880090732015c58792c90e12193c77f401f808a0026001868d0006008400f800902460e5c38a82cd2b920f7c1188b7908ae03941af803702d2290a01bc3972b921c541ef823107a1002601b83970012015c00f80032f1a131c7bf8299297a12440348dd88013007c01b839700060b34ae4871107be08c402b8008806f02f430a8003017a007c02b8021006e0a8ca3f891d07360e74024845b1bb21b340f440498bf2098c9fd93c5009206da01bc1550792000a004c0090c9e376200fc0571bb2000c1f580fd0245000e001840300960e6496a971300ee007c98b81490109007e001804b08064b5414c83992f665c4c01b81770006012c03b801f0e1e1a7c20192d505520e64bd9971328d600dc085862500b2195436e88832cbe02dc2b6954b0a9d042e00180770096100c0ce92d4803f20dc83c801e80ef000c201804b2e264b541cc97b3006e048c5ac80772892185c30982ae80ef000c201804b2e26048c95f85c925aa1a8c34c800f0d3e04c414083992f6651ac01b80210c2617dc31286dd0d6a01dc7068b330b6501de2d9882d107a1d3403b84a10cc101de64596051de5012e01b86170096044c03b810b00061c3c1cb840307c60684a4b40778096000c35180768227000cbd3804a82170b5c7bf404b8096000c01b802102461a7c30989a7129d01de2fb94968097012c2528036809700dc03b978d00061a7c20186a300964afa03bc0370006100c34c802102461a7c35192bf0e161e34007807705465ecca708613123a0e6c1ce85f70262053c0d7822500b200bc179815d06c2125c08581c30d6a36dc44686ec8217042c7118e171c02387c2c482fa82174afc2e4810b08462a343f7848508c9042e95f85c92226186c546884107a904262c482790c7901de001812308064afc351869f006e012e2fb86c50215000e01b86170096000c00f80570c5600da00fcf7f05520facbc683990e26111cb0a8499024a0f82001c04b000600dc30b8399003e0a8c3f186a10d2a0e14a3f94610bf22c3c007820706760bc426a806b8a96132a00fc0370096184c30b839928d6007c0228459082a00b43124045808a5c4a00fc04b0246000c01b946b003e0dfc1b4844b08920662009c307055d000e02b81090006185477f40038042015c084804b00061f8c1cc947f13f201da001c1090006012c1cc805700d610041dc83b702620a047938edb00263c5a03bc26316ee3b6c6b5910f00ed0426084804b073200dc08982a30fc65e74556946101622842089c0370c2600dc025946b00d6189436e86b5073210041db828100ae000c0108f031c26324c10c8ef480d7015c01b804b073217e485c806b07f6184c7bd8d611d6e05945ad406b8042098c02b971328c20b9c17089f92e122b9c56a8b2516f62d9c12183208007012c15592d5006e007c0018f991305000e00f804b055601ac1cc803728d6044c34d865900ae00841d581470c26384c18c82632b8e17fc09885250b6620c43fb910f2346000c0a687a9016201243b1908510b6405a0a6ca1113d2106a0a3c06b28d6044c1cc86130829007e02582ab25aa00dca35811300d60e640b08649095212b416e97e3003e28445ec841b10721504a2a4113855617141de41098c2e00da05ad70f1cf101d636094e5159e1582031c4c122a1016e18587ad0589012e01b805709b100de089804b00b60e6496a97132cc605240318075010a00da03ac0630096044c02d92d505560e64b3180570d3e1a8c0a340638096016c08992d52e26015c15581310c2a123202dc04b0226016c01b839720f25eac7bf8149010a018a02dc05b0096044c03a82a328fe24741cd81f3021101d6025811300ae018c34c869f0d4601d483c814681075d2436f407580c61a64351804b00b6156c30a85230e16044c95f80210bee1e340fa94832df2053422d80b907360e740ae82eb2e3e4b4c1b7406380ae) (q (ReplayFast.packedGroup 6 0x5cd45f342f98d4a021c17c440388420f8413f8d110702340cb83929f0f6e1a84179800f080e1c6c439884d0faa0ebca978b3b02722f9a200c62312fd09fe209840107c209fc201840725520a24ab78929189a31cc22b8c768807000c203871b098a100c4a98cb919da115e865962d2fa60dec12a80e702921136313851d2ee5100e43c874d06a6432c1b08749054509fe200840707c20e3c350827f2196003c311840288271084ab484128843000c0cb44158006101c1c790cb197d0f5621e83d52a61100e95482891899100620084032ade4aa4a86828915b9100e201840088273fa463a4403a5520a245c3973515c11006001832907fb0ff4ab796bd15d909fe001871b2a7e1a84007849f04fd0ff6ab78b94865333bc5cd832915e50fee2c383fa85f30e0420382f885bb0a247ad42058b92081420382758d4258c2102d7070f6e340c1c7959b2bae0b7417982050d1609d4c0681c087f73edcbe58fb887e741d463a43eba0ea2e0a1f1c5a92ded0f861f0817108260f8c1f081712a1230821f1c3e1000605c469543e187c60f84b36953505510f8e1f0956917e10f8600183df9a4255bc67c43dd967a1274598422b894208aa1eac3f1059a5fc49dd938487a32e2c0a08b90879f229c4ed43c9870247746c187b712490efeaa29456877b0e341bd8d3101cd0ede83a8d1687532bbc56f9075169509ee32b97e283e709ec0f9400b8786002a1cec65512d90e6e32a85148733101c72840db8af2036a1cbc6c911610e4e4f395a686ff0394c0e437983ca509a005c34900150dbe04b893086d3040c47d435b909a0da4acf835a86d333e4a97800e86b731c4a978c7a86a732e4ab78cef094654fa151c2a319e90d1618381eb1fe50c8621b82ff101a44d444786c902ba459a18bcbbd232a369218ac75d2f3a47e404a80af05922304c0c870506ca074455642fba30e307216ed59b2bae4b6c08088a685930c1c15c841d2ea215cc4ad42b1860e26f45cf86cf16e90abe21186b52ea10a8eab78d1c847f41d411f4277984234ac2099508847f3274ab78c7a835f0ea4249418f8bca572a0c5c5e5054505c634480ef8d361c64ae380ef02e20abc0d7818f047e062c333864b2c82111c21088c7015e09dc19d423f81de05c438c818f035e0abc34a82b12c9e3e2c05784b10906167c2fa823f1f710ac638984472c261e8c4e5418b8c2a36d20b8c2af01de000c38c818f2b8e260c66181710e32062a000d2dd00010abe0d797790c920b2c38c818f055e167c0ce95c7047e1c6430e42af8c921c4c36086ab13621cca0d7c0ef2d0e1c640d7427785da0ac20eac447102a272c1ac8418838b176463f40ef838a03bc0c7800303aa1a5413b81ed83da330ca848bbe84ef1c4c223961305fe272a0f6c5cf1b510756077977903aa125c2479536838b071407785cf1b5e34ec0eac1f12ef1071638e88731052000cb12827681df071407780030e3217e485c815726fa3db20e2c69b0389062e2fa818a838b1c642fa95c7031e062e1fb8fb881df1a6c38c818b0d2a0abc3249779031e0b2cb2792ed0b3e571c2ff80ef089a111c18782dd0ef903be00180ef03161c6434a85ff2b8e167cbbc86490596055c131819f046e3e3c7b28f6d05be0bbc17881ed2fa1062e0c780030e320714157869b2ef2111c22686492b1a593c976818b061e0fdc358877d009a18149f88742838b1a6c38c80ef055e063c38997972ef2192400182cb2b1a593c976859f07ee571c2fa82c905f61c1c0ea804d038a0f3c4d084cc85f7063c389941905bb013411b42c9831e3f8416f8236857f119c35542ab84b211e2077c69b00ca4e3434480ee83635bacc0d40ef81de01940c782ab00ca03bc0d883610e3621e43a68ea5001e406479c42b18cce0b6cbbe42ab887a1c4c7a88353071e2f4a0d8c38f01df1a24077418d88620fc423840ef80ca063c077818d06660cec1f881b110ba11dcaaa81fb05e6569c1aa41b1887210c40d8418d831e01940778983057e0ac423840ef80ca063c38c85f5031a0ccc19d87b707e20aac2cf8d1105e60d5421884770df2199c4b480ee855755f4aeb84312d850636032818f057e1a540c68ddb087a3d4452697f3055639720c6c39f086252443b2818d05570aac17942c1a7764e141ee42bf87e2063a158c43d1bb50aae1f984770346504a0d7d5c7035d066621e87131271063e0cc82ab031e36d20d8c3170d36593cb20418f8362063c0cc82b105563c041c091dd0412550a0ccc1b1031e52e415597790d2a125c6db81990e39063e001806503621a6c4c182b108ba330c38e8b8b10e621e443d87d51032202442383ad0082003c62b970d1b7e366c24e818e80cb0194bbc42af8e321c74bbc84970d365bcc8ce42ab8c2a06c2154c5e11d2906666d88d9510f21d34439881903310a563608548831f160cb7d95f109e6598410a818f085109fe65c84c519f209e621b837e848f10dc09141b18d2a1a6c123938d048e06c4001859f052a131413c827f05471c84439882902650a663ea9610852b06cc14c800f052a16247484299801e161414ad5071f6e101c9bd427faa122fb213cd50917c109deb038d3484d3342c2f58cdc849f13145f594f9167d091e123869b0e3218da123c6950d365de434487192b8e17d42cf8649059608fe178823683d307a42f5963c82df) (ReplayFast.packedGroup 6 0x184c6b94329826a09a468b828b00f20ca21dbc3612c021d72194c0432e724b62134c613028907161838f90826b04d413486a10e3a003c19485eb03890ca603c81450086184c43e87f710f6211c6448b8500923182134c0790086051409a86130d4241d438e887b2456211c1348ccd1a1601245cc4135828a184c09a4285aa52003a09ac71d10e61f541db8b912c22310a03cc00300f20a1409a832925e610dc5c589df26f50ca603c8285026a48bc5c54135865204d40a28613077f2ee41d4d1871b610ca61458a0925b10a2e2528144850b01e42628329063604d621b834480f3051403c90753052184ca848b8480f3051403c8613187101e60a280790c26221203cc1450e4221cc41492ab014a0a2c142861312ba2e644ac96bd093612842d98af1001e04d4203808700f10ca60a283218c26345a18dc1450c2632f217dd07518a10be61448c5085bb101c043831a84ef58040334145a086019e0018066817b1764991406782e202f40338cf12a662fa2033c003017a019c0b882dd05f635340b88067017a0b7419082fb24560ca438e88790e9a09dc8ca8713181e2ef422382f92f2e2e240a28c1c84ef05c405e8276865305c405e806705ba0d4c17dccff1a324b8c2ea937707c6186c6938d2b19821314360939885bb0b741d4919502e202f4033832907520b740218c0f1f0221e43a688731052596c5de8c0f04760bec3a4836706c21d745c442dd82e2019c05e832905ba010a1d4c171017a33fc0b880bd06a72fdc8c38eba84f70e9413d42bf8e060afa194c17100ce02f4190cbcb19a2416ca8442dd9a324b8c6c482dd07c6349a17cc39f04e90b7668c92e31b12508c53e861b08461eac69542af89824a1a05ec00329fe02f42628beb230e3a4205ed4ff017a019c541871305ba0e7c22389012f2e0abca998ccb19de30d467a85e1048628ba16ed4ff176e54cc677835325bd0abe1f58b9484ff1c4cc15427592024c9c3ae424f8b0e294a03cc7410eaa01e47a542058c9e23ba05ed4ff017a000c102806720ea010c1278b8b04ea461c5f68bb717061d741b094b1055e1d2a13ac14117cd093e0338bc7230e37da102c0670086332c6778cf5172a090c38e8cb910fa1fdc234887f06c21d7461a41898c36108c39d40bd80ce02f4001818920ea08145f8823b00ce1c7443e87f710f6211c021824f157209d45db424f98ea093c5c142758e3a21f43fb887b108e010c6cb824f8bd60122102c0670086317c55c8d6e83d321ec2f585908313010c6658cef172a1c7443d887d108e1fdc67c80490baa33aa05ec6a12d2a003a033c0bd00ce1a3c738406787c202f438881e9080e25940b88067023a06241c089df2fa611e422083cf0dae54ec3138db283130f8405e81e902e2019c34582dc817b05c403383e103d2101c05e871312ca062410285d51b49081638989651b7906267a886b5080e1c4c4b282051b7a372c0c48d98840b101c3898965040902f60b8806703d20f8405e824f0b92101c17c82750bd61754007808704fe369217cc17100ce093c0018d88849f05c41f081e9017a019c12782dd880e1c6c43c887b0e9a211c13a82dd086e58dc865962d2fa60d841bd823904aa039c31f861b0e721ad436986ed1e490b766e583fb1b3109d66078e8f192e36f404f90cb01763d7a127c17107c207a405e8067080e0e3c8658dc918aa36645de86c1013e012c7af4205af7e37220f4c17100ce2afc00183be81fb1c6c43987d5075e000caa240bdafa6101c1e4406787c202f4388806701fa101c34789652e1903f603380bd07960f8205ec71907c2019c05e820502e2344417c90b8817b019c1f0824f017a101c07e85d503d209d438989651b263d4435a84070e26259416e828918b2161cba142dda912218cbcd8daa84eb07a405e83e100ce03f42f5800f010e172413a827f880e259438092e529365d640e0427581fa07a403385d520ea313a0f4c003017a0f8403380fd0baa093c67580030baa101c0f48437219658dcb1697d306f602ec12a80e7186e34145cb815d2c0507a600185d5197503f603383e1017a07a420382750e26259407e427587e603f421b90cb12ca02ec38092e5301e526c94f982905125f3c16e8bae83d3101c00184c503d21c4c4b28cbe83d3000c4af84070b9232fc21b90cb12ca58b4be9870104aa4b940f483bd0292526c04387390382189cbd740bd82e202f403340fda0ea314a05ec00301fa02f4194424f849e09d403386a1001e17642f5907518fd09d603383e10d42003c2f58414849f09d403340fd8bde175400183a8817b1c6483a889480cf09fc1c083e100ce0c8408e80fd080e1a3cbe989df08f2003c22083cf0dae54ec30d86270ce202f474340fd81fa09fc03383810006093a07ec00307c209fc1908381098a03f43ae8cbc8643019c13f838107c2344400181710e320c841fe82f9049f1c8443987d50802093c3ae8bb70f5e2c12200d56f00cd0ff613f838107c234440018d032e0e4a7c3db86a105e6003c203872110e61f54b56824f0d82536418081052ce61322190c06704fe0f84688800302e21c6438d887306420be41fe4321800609fc1f08d032e0e0c84350800f2d5a32e2033c27f07020f842018669084210045f3973500ce101c8658d9688031004201c27f07c234440b887190842100c17c95691676))) (q (ReplayFast.packedGroup 6 0x40121a3d71d08350cfe00b83fe867b0344a0242c7a1fe43aa160d3ed29821cca10bc05d0d360fc402e869909fd051e34a862b028d078e389843d058254c20a3c1e7028d03d61c082a70979017602e86a321720fc455240a1a2ea2b9a02ec3f103320172038c029002e0ad202ec49907e217f4ae3839703ca0d1c21d843100ba1a943348715059a0b1c05080712aaa078cae483a312121152038c3f1237e03d4902903b08f203cc1c0971711d2489c2a8807081eb084410791571226463a050c3f1240a10c421c845d078211b491b833f05864d943e680a12aaa4f849ac40a1a40a48dc19f903b05e603d41b68319297a40ac8f2405d887610e40f283f108ba0e3ca2797fd246e039c02e903b2aaa4f8485291ed2e0e4d34050833d244d01762a892370dce10c422e80f500ba489c05083190c2e0dcc2578209241a1f2c92d90a524da1d84a1b40a188620f9499a405d81ea01740f283c10122220419e897d240a1f2c3e490950ec221248ab80a1042e42940fd918e868f0fc41a39062872f12641f885fd2b8e055c93e90fc868f0fc416692050e2a0b1c515866908ba0f0492897f1072e3d0c48983812e2e1ec48c78347244d12662fb931c8107020cade44938b1220fa209c41308e512466648b1487c717841f1433592aa0cd2246c137001d11f6324847d2ef1121e1758666890b125c14097788853029c5da8b2e807300e4214447dac9e2cba234cc21028234aa009c6551416004a22bc1411851110e0a08c2488274e6c23843eb89420faa1f2c41308f211c412d843908ad078e1f281e282870e7c4808305155a110c23482b10706050a234c65503a20d944aa80af2f39119619f90a688b7571c2ff845a88433d4421e84211496052222dc163298511661cf843118cd1056a988a4d087a3d4496384150c59115e073891f241a09f2212ca4d0c5a54c2210c6292a610a5e1d08296882b5e1cb76441388762a421fdc4a107f5100e5a9828d1671100624f880b2a5d0ff61468ec4866f223c19b43fb898216c47b8882d0c362144336873287e70e7c48041d5873e0c140ea43ebabca197a1f4c00f07c3539caf043dfa19a347a1e8c4a1001d0d0e389834283cf079c78d86d11ce90c161cf844712010a5e14b8304816b02d479b43cd9d02130474f43c584ba292a1d4c51104f90e5e166871508ee5fc49dd9760869f1b04a6c97970e6608d45674343888e3f8218dc0992b890b1e01483a1058e508218ac2ef2061013602684b4849b000cb6640ed85da3ee201ec03d01da0932164d43f05ca5e7202bc00300ad0aae2f093888553161c24b88908547185c03c421f924660e202bc0790c2e015a10dc21b043e448a10dc217043645620cbc2c9287d03e631893692765015e02b80f900f20e041348b4881f303e402b9075305103e66f8805780f203e40cb838104d2015cab482a3086e550cac786152c32094c11f8e8685475434582423f82925d420cbc72110e6015c03c95692b3e05b630a8c72826b1614007405781f21c8443d884710e601e409a8381032e51a44a9816d00ae13120b6c72110e651a465c4135826a03e4390887b108e21cc22e807903ca0a8c0cb946912a632e421b898300ae0d84a5886b50e7205b46754057886e5864aa190cb04a6052402b40f9847e03e4154807905561dd41f440f9847e01e43908873109a03e46d083151d4903e609a872110f6211c43887df10f21d344398819047e0c6422e831b069e0e5c7fd96f70e924cfcbcd8565042a0d0c07c836d26621f2402f806113321f9421683c4872f01e43908873109a0c5478c434f826a08fc18d872110f6211c43c874d10e6206418c845d1b8a3fecb7b8749267e5e6c2b28215068603e44e8933086371c84439884d00f2377c79c8315ad2e0c52155c38104d3101c15541358d4209a409a8079071e0d3c9d6889f0e32196400784af0bfe0c6c1cb84c50e32571c38d887310521284ab49575167d0e5e1c783a90517110421f88d112061bf444542698d421c6403c81350516003cae3871b10e62134262959f04d10c6e1c787512b9e586423a8253072e1ce491c93ed05e2132a145c38f069e185436094d90d4259cc145843f07f21bf44458a98851705748624269aa5e31da09ac6a100f2227c09a87192b8e0fa4145871b10e21f7c1348423261e0c6a1d4d7fd06b70ba48fc431b8c2a3ae2145c7751aad09a6ae7880d05d20f3209ac6a100f2227c09a423f847e0f7a09ac35b1e9a513205ec149276501e6001814500f2010c14580bd026a54cc83a92d905020f3c3098b84826b04d405e81450c260ea209ac1450c262ee205ec26900f204d4145814500860c6c1e486131a261c7443e87f710e220cc43c874d0a4a4aac14083cf199a25744ac8c392c925814950887f084a109c2ac80fb04861dc4412883b0fda163c31086bd017a33ea1e5c3a712a90f260a28613173109a603c83c920ea0a2c021814507964b641408269188e0f3e183979d016202b41cd8095115223545cf88a30292144435743cb87922ea45c543c9828a184c657428b80f2010c0a2828b064241d496c828107a20ca6183875d2f3a0e6c04a80b1115223540fc8368826b051403c8043026a0ca41e48307068a502422584490a2201d21e4c14500f2010c19486131b621c7443d887d108e1fdc1e48bb9091e01221e4c079028a) (q (ReplayFast.packedGroup 6 0x3cc02180f7102a272c1ac833281f3192437e87030c2e1a5434482bb0c26048c67984a7086a0caa035c6890d3601ec32584d50cc6193432486fd0e060a9c35a806b0e6a03cc07b8043048e0aea07bc4472d860cca079c2ef05da10ea035c6890d3601ec32584d50cc61924739806b05de0bb4202406b854e0cec153831b0d1201ec324869b0c2e39cc32584d50cc61bf43828703016223ac03582f12aaa0b7c5208043154e0e8c15d93710f724b0c097407b854e199c03d821881df12647fb40d5a2da34da03dc2a70cce1a6434d95c7033a03b2036c07b1c56374c0368c2501aa3c4c0018d2f08863cc4b0892690fb60d843cd943f013a4b1206ac0031a5e328c036844300f638ac0368c251df2402406a82431e2503560368c2503ee184c74f40c785da3d7a03dcdd3018e035403d95d71ba60ba455c8f3081d724041839751057207ac1cd8701083a527c2b988db25660dba06ec3072ea20ae40f58a3b0ae602dc9598b1481ab037406a8dd300f63cdc1a28f3081bb03546e9807b01ba0bfc20e81d31df1037606a8dd300f6037407181cf0836107438083070dbe1cd479b40dd81aa374c03d80dd1e62240418388b281bb03546e9807b155223cc069823f1e6103566e980c7886e3cda062c139048248ea03dc07b00da309478984431daa0a3ca4594eb144620a45b98841080e328c1d596c71e421a6c73680c51e663c4c2c4864504723cdcb168dd2818b0a2434a8f2081470d545eb81f3149a54c438f830b07ce08cc137880d111e5c1a03dc0031a5d01b630a8ef8806721fc61e400585de001426d80330aea59fc0364033880e0e3c00284db00660d742e18617052212ba019c56b022100161c6838f000a15ac07740058066001412c840705de404a019c005080e00cc17790350aea01b406a965501ba1854318403380660014203818103ca117403d80c7132a028c40088030f4a4cec062933904260c52063c2ef207e19ac16d9022814708d4203803300f61204002818103ca0e0422e89951002200c3d2933b0146031499c821105de03ac80140c5a07249d416c82e3240655648f540a383020f040519339207249d416c8af92405028e1e080c504220b0c177900307b2408a03dc98d29b901b612c84070aea051a019c00502e6101ca0b400582e60964203818103ca0e041c6837b08ba01b408a8033034a01ec3ac87a50146092c109820f018e462c9278097281e21d42ba926f24c2001407583d92401031e0c0840704b204540d2807b0eb21e9422e81e50146092c063820f04261d4c3fc934700660e04437806d080e03ac1e080dd01ea18cc2ba924d23120f641ed860b133647fc9b392208147101c12c8173237606042038259022a069403d87550ec2079405194ab01e603dc2bc88e9012a41fa07bc259080e470a079c1e50302101c12c8115034a01ec3aa8761014652ac07991b920fe15d404a88e881e70964203800505b64692075c17f0f42005c1cc40a3880e09648de4033822a01b40b98259080e07940dd803301e603ac07b80f9239a420c04a81ff11d245ec2ba8579238e474c24080a30f161ff2051d76f05b646a2019c259080e01b40dd811502e606040f2838d00f61d543b082cb0066028c04b81ff11d221d410d85752376052ca5591bc8297420400282db20f9028e019818100f61d543b0875302e609640f280a3029607244028296839345eca5590728297096420391ba814700cc0c0807b0ea61e2412c811502e6079404a88e90aa215d40519179039244c2051c381080e01b412c81bb02960e3405c818100f61d4c3fc91b90a4a56b2019c18100f61d643d2840703ca11741258d2d041e448c0c0807b0eb21e940f2845d1a5a0b2c3aa876104b2101c03681bb022a05cc1c6809703fe23a443a857522a600cc838906d000a0b6c83440338066028c29491548597101ca6e4297a26652ac833421ba39e421c01994a923a5045612c84070229069607980f7237905ce12c8407013615c40a3c8e9022b08d423940f981e603dc89940f5845a260a077c6170b49029e0019561042e029cc0a869b0d12451c02982a7052e344434c956107e203d401784a90bea03bcae3814681eb029c1c0888903026054324869b0d120b2c15d8301228e0a9c68886992ac20fc411683c1022a05cc0d2852501ea184c73480f90a86077cae385f501ce49b410d926522ae1544240850902d64b5c40941a5814e605434d92ec814f1a6cab08003042e1924ab083f1045a1a543448415014e06940ba829b07425c8c18484211b761474309837e884323a427c4415aac20fc47a8841502de10820d2c3f10d2a1a24324822d08522cbc21c971903490dfe1bf847c845b0fc42188473045a0e7ca8d800304b2085a116c3f1086211c417295a7086212c40338613045912c61cf83f12a3616bc93384591e0e184c05d8f5f186232a404f8eaa845b4e0416d941283e31924a5c83072ef208b4aff81f0894f272c252d4b90689126e1828396893355cc88a445585660a7c017402197ea0082228c057008506ae8fd9031249a426c0d592528877101400743ff84de000c15a4197886e065c1a243e5955a1c14bbf437fa7d60dfca5e43a3880e521a1cbc6130c925eb4183917f07362354454835f155a2e7c0e292a52dc5034606880cf08a10dce27a96c0832341047f68191030e) (ReplayFast.packedGroup 6 0x1a8c00741cd8d3e07340e192bf0d323cb20e6c497052a4a3a0e1c6a307860ee443692bf2d82070c00783fd1d8a07345b443fda57e21b437383c32d82070c00783b90b12129c5a985ed07fa49c2253c4c10ba649920e1c00f03864afc25385cd1d89129e2ef81c287fb151c2cf41c3a63a0ff45a683fd07860eac12c931d0d320cfcaed81c287fb0a5490387b921f90f0e351800f0d321a8c1fe86e7077221b495f85890786174c253927087874afc76785df0785129e26085d314e6167c94384a10c263bda1fec6a307f912962e685b287fb1a6400792bf07fa3c421dcc699052a21b495f8f231df6114c3098ea0862b000c6804295894a050409e8315257e2ffc14a8b52862b129409e81410e521c0409883b9257e1a8c34c84a7052a0c52253cbe5051a11a2252c7290e0204c41dc92bf1a121a8c34c800f051a34aa1e1c4a124b50a5698e829504b2481c6f142bd869208741e193b90579126e174806680031c4cb0a84472c2653cc11780010e6912660018430891704f4a8a44398b1254a4a93426f87b60f9c1378699161909be1f386a3087209bc5824439801e127c1f4440f8006103a1f3cb111f4a0f6c1f38b0d000610e4125447dac5223fa21cd187158a185c97f817087cf2c44001824b160e3e9438d8873105238e4bc18ac50c2e2c1213cc27913050aeeab083e6834b038c15d412182420692218c2971a6d0d7e0c0848a82671794099410b86be042a1cac6fd07290aee0728de680fb193c03e42958816537207cc2a700d605c2075c0eb1a3203e414a8d1f08fa015a07cc29512be1024690894d07b503ae21c90d107b603e468f829508fa015c68c84c508620c1c15d40dd81d6037223ec4c5052a10c493383da81f3126407c4429886e129207cc42919de03e441e952e888729e41f94295852a34821fdc87707f50a5614a84430d3e347214ac4311a3e1c74439884d052a33bca8980f71a310a5630b8ccf1a3e10c42218d1d12be1c7443e87f709363464262847d0529126e03c871317ae11842624481889e225a230d797264e0d3a221c3db0886337c21884611a32120467784998c26342a240c585093e54bc4498853109a1ad440f8863098a1bc418383610d5e50fc283809d0a6511862408cef08c210e2240c43112be131423ec6170935110e221869b1a311186218852501ed110e21883db0d46347c38e92ab10e60a0442684432a2633ba221c3cf0989075638581d48863110c2188d1f0d32337c68c828d19f9110e21886a31a3d10e634c8d1e8863131469084390886346403c871318761c642308d1d08621c747358cce88c3348421c84431a3201e413f83da888710e45cd8c3b1a16184c67781712b66027c1748f5e852b1b0414a94550a7a1504a6c94bf2ef110ee38e887310f21f043a683c786460f1cb0244398c2a342a21ad61908ea08a436c44319a3e0e641ed44298d32346220ac9232fd1100e82f951c831b0e040c643e7853e07c203dc00300f50f7e1f394f487b70f6c6e181e18d4607821edc3df07b6185c6cb8403050205c4a7f8dbc8807000c65f848f25f50f6e00183db197d0f7e0018b8b197d07860f083df1b865c3400192fb197d0f9e3ed882f2bc5078614081e107be370c0b886131b610f7e34c81e087b705045dd41e19b0a36f40018cbf07b612840f081410c2e2eea1edc3df1b86365c0018cbf1b7a0f6c5858211027a532a1efcd851b2e5a546de43db8d3236f43518d85081a000c65f83db0942371430b92bf1776172488043db9b0a103432c8d97093e1a7c6e0859f0b0a0f66257925880b7016c5fe43b5a2c201e4aa243a182921e4a1bfcd1529f2302a148c13918290a3e3098b5a84df184c584424b851e09bc57a824b15f909be137869915f509be5768aef14d61c6c43988292cb60dfa125c26f04962bea137caf10e3209bc3098aec84df2bec29292ab0502019c30a8af08497092c137829115dd0e661168056871b160c40d853886ff1a6c575436f928e237a0c9c39f03250d76325866686ab2d0c4c88ad4866f38dc78e824318610cce85c90fc86371b3c3bd431588062dc2185d16118dd0bfe30792a48597185c07b42c3854e07c2159c4ab02e10a5e68984c5052e184c0b8828119ea25cc6f28cc5053e30fc15993eb05ea185438d8ba310e6027cb5b42b38a0e184c68e8cf50a5e003c34d8296853f1924bbf829f0566560c28f802e852f344c68285cf1a4e1c6c43988292a1e184c67a41ff848629f439084232e9a21ea0a9c04f023e07fc0a942918e165b5c1fd428f8c262bc2137c68d15ed092e3518aea848f2ff42608be2846700b400d82b480b30aac02c421ba7aa40fa10cc28128dd028e1c4843d149a54c43898bd72f7e203411480a3066d08460c09102841f46747c041f78a0655520f9c4ef001d07ae6f883de839315e407341a5876a22f20cec4ed001d05ce274800e8297138c007414789ce003a097c4df001d048e275800e822b005c281808881f31a8c66f40f7854e05c2079c4612cea1bba03dce351a6e30b49348f1a80d701ec324806b0d32184c77f406b8d361a642fa86890d3601ec32584d50cc6192434c86170d2a01ac07986db01ee451c309854b2b8e4a5c945929309ba396a07bc6db0086000cb79927907ee5f9493e912081e71a2434d807b0c961354331864d0c921bf4153869501f2))))) (q (q (q (ReplayFast.packedGroup 6 0x5b41cb832102da001c05b822d26a6299205bc6151365001e0b68397074e06341f8816d072e0e9c045819902a203140478007016e02fc06180c102560cbc0a9811500cd054e0478093231650bc8a9412b811e02448c1942f2285045605b8545017d030e37380c50126024487490f9065a0cbc2de80670a7e0b1a060c15f030a060c0c380c30182403c0fb918e818743240fb91be8183088c0808260817f023c0468f5720ee50bc83581850306061c7ee907f214a041c08a8766816f031438c83e6800f05b41cb83a7011606641e080bf000e0304061808d03020c04a1780b720d605ac3c087d107020db484940b78702022c0cc830102a6024444481df016e04ac26c86e909be486a095c1051f8102de0ef80c50126024405b84d1244502de0ed81df0b5a04aca1786e70122137c9148673016e50043fd44df89a2031226cc0c501224894268c32f09990c06373808f01260234048918b230641dc2de832d2326461437487e12319054e062808f011a054c83b80510162019a0a9c01709be076a0a8c873072e054402a804f23b9054642684d10cb213641f88151011601720a8c08b0332054c062808f011a056c08f9077065a0cbc4448067156e39a4180815082a7023c04680912922423c8c187b502a6137e1c0888889b313440478093011a0fc48c590a1023e5d5a268d697104d0e9e06289350732246a1cbc3a7072d129630b89ab267e0f6a1d3c3a7014e27021d3c08b045a16bc55b4397937608b4549416d82da0e5c49080c5011e023404883a6872f27b44cf8397060a27da1cbc16d018a023c0468091072e24841d3cfe713ca51643cb87c3064e0a040b88a0d0c2e238a1cbc0c50086022c1d389e5094a267c1cb82bb13c11296a5c899e874f03141d3807883df031415587208277000c48c40c582761e5c97e8003018a07bc47a961112b904ee00180c503de023c04688f5141a2572062c13b09a204ec25281ef018a000c46b894b01d6259c121879b0fea27a426c413b8276023c04696110fb61e6c506413b818a07bc471891511ee12943858093011a037c450861311da23c426f85f311ce596c24e85830275137e65984a489b3259c3ce884b0006444c30d89570b9657f2268c00312f5129653684d11576024c04684a50f3220743098a3313262a12252c1ef121e023c04684a489a329b40f7890f018a27cc54289670c26134454d8ab3146627343cc881d0f8a07bc4878093011a024415d864912760c9c9a895aa89a307bc48780c513e62a144b3861314661e6440e8093011a14dc24f86a11429129650684a4899f185c0a741ef83de185453641ef818a0e9c30a8003099e07bc3858a5912ba037c20688ba899f185426792bf14e9133e30a84cf0e1629d2267c6150126133c45d85f30c2e2964500852f1439133e30a8a5914ea000c30a83a701be25721d3c61513c109065568307074e107422583a083df185453a416d8006252a03ec07d2efd03160628a6d000628e44ae816d29d622ea0b6c08b081629d44a689b2818b023c046816d099e070c00180c503de03ac45f85f3147a281c30a861311ee2884506930b2cb507be062800303de185448a41ef8c2625ec0e185c9011e02340a08a0d0f2e20ac2dc948b03de17cc45b41ef9492286a062c0030c2a0314268413baca214c2062c915011e0234120813b03de1e5c415948b018a255a268c08f011a03acaf688f6899f05b456044a5800625da0b6c16d094a000c52784cf0c2a243a267c977011e0234a1e44a580061c2c25284cf081625944a244cf8006092c4a280030c2a235c38584592c42250430d94ef12ad129630a84cf011e023406284d111560504506930b094913463858003011e024c4b296210816180c30081570282431a267c70b13c62372252c70b0386102c2f98965134a12944d7416d8006023c0468a8501d6070c30a88f72bda22fc2f98141141a28f450387971056129208cc16d099e0a8c03c8057023218546fa44cf80ae05b403c86151bf90f261908c8882db53fc151816d00f218546ca416d80060f241518b810e4221f43fb8079064205b415180790c2a33b4228c45100f25804183875d2f3a09d4b738361020602bc1d3874b0742108cb7043c9854601e430a8e8c8643000c1e48c871fd20f241908ba70c2a345a1e4d0750791131e3758c8f0c790f262648721098e000c38c84c5079232f4666956919da0a8c389827f1cd610c21e4c61500060c841e444cd8c26019a264c0031be1131e38e800300ae3d4435a84c720ea1c64264843110f21d3426283992f3632f43098cb88993015c83a80032f7e1312263c00320ea03aa190c1e500f241d4955828100ce0c8400180eb24561c6430984c5197a09fc116843110423332190c00303ca0c84033443388662ac423a44c38d42060434f84fe81af349c67f830319e1026604c809b01ae0364afc44b997de37ec1218e9289230e24248959a896b3c2c5b58777183512ce919924d08be46e2258ce351e364b1461644ab84a611d2199c3b50665072611481c8894f08a481243fd813e03121e1c5ed0785070e20481c2878716246f443b9896a014c19d41c38006070a0e6c6b50d59070e351869903864afc67481c3257e34ac1468d0883871a7c0e192bf1dc21a8c00785cd0d46003c34c81cd07721a7c0e192bf1e590ee62508fc4852b) (ReplayFast.packedGroup 6 0x172432c84db2202300430b84091d06167c1ec419982361c2c06e800307de03aa06ec11b01ba03ec11d82951e05061e89a95428257027c96640fb847604ac0c380571de603ec0018d130c2e30240c6d1871dd1061e53485ae825704ac00786a11b6d0616a998c0283070f24772412b91fe060c0958003001e1a846898ef305460c140c2412b8256060e007869b030503ee0b88281000603ea0c1c0030d42053e6898c9120ea3bca095c00f0256000c0c18043029e344c7798e11245611420c1c3050d423bf2095c00102e20a040018043029e03ee96c8d1281bb23fc08d80fb01ba04ac0c18ee51b66061c7428ef1076e093a0c3cdb31de258041e74183825604640c18187060a55bc8c38d950c2e2ee20c3cdb502320614155969a830b000c30b938717160fdc9be418387b605b61828ee682d71c04c078cd30e2210dc36f87391ff2431209dc437133a550a06ec0fb02360a5409d8eff14de1b9c6dc80c1886e030430f80dc8277046c14a8e5901f604ac09d8e1302d60a046dc869b1dea0c1c3ae836102da215442687f710c609d43768705039905b61e795131d1505ae1d6869b2a023bd209dc2951dfd03ee08d829501f6396434d813a82bf2724191413b852a324c09595b91de903ee08d813b02be04ac0b59075001e03ec35a869b1c1a0d9ca5840fb8076111c40a403ba0ea1a6c7068d5d000e0d9c83a8a5b25b21d2c5c5871d2962294c141834d084e21cc43e85590f821fdc43f80fb0ede1da43df876105fa28a401d824f1dc905ae634816b0d36322a0b5c11b02be05ac15194ff18e505ae38e887910a21c4c1cf8447102a1ad40b593a721e905ae15b82cd0cde32320afc2951b7204ac007869b18a241d46d9413b823604ac14a800f0d3604ea07ac0f5072504ee08d813b1dea322c96c871d050621cc757811b1dca17540af94f716ad057e2038db31f7210dcb1690cb034e0b6c7d78f73057a3e7209dc13b00ae054eadc8c9282770fc4389896505f636e2095c003098a000c14a8d150e3a21cc4148cdd0d3634341908c39025633b41518305197904ae001978319f5046e08d8ef702561a6c72d412b8256057c783412b8006345c0a9818302563c140a9872110e6213434a8ef72a5e04ea095cf0102561a2408d8ef68257000c68b81531df6060c373812b02a61c8443e87f710f21d340c28e1502d606045388a7703ca061c0b68c94830f001c0c3412b800e000c68b81530e4221f43fb88790e9a061470a871902d60604538812b1dee1a2434a8efb1e0a542460682cb192a061e1b39629254221fc25d86b901f615fc110418582a6061c0c2818d0502015c77b81978c2e05c20c6c00325f6345a0c3cdbb045a3c020c2c0031a2e060ea848c0c82db050c6dd416b82be3c1c0018b5d2a1a345a0afc11b0d323bda0a9c11b1dee0fb4b0f412b82323c1a08dc00302563c1c08d80a5094604ee30b8e8c82571a8c72d84a107d23bb208dcc0d1a2e05045c58f06822b4f747e9831f23c1031600182170bf20cca061d2fb198102de08d873881432ddc13780a10c2a2d6a050c0b7164a2dfc0508b6f000610a41478355033e0c2a050c0b7164a000c125865916fe030c1f38437068a02848b0952c818709bc5bf80b7164a1964001824b119a0304050946e818310dc0cb83071fe65d44055841d045e052205bc0b716b502fe2429514816f2d9c22e8003049642e42fc80b716fe0f9c22e8a31049902de56a826302ae445a049ccf7174a027c62040919562221a003c0c5000e53f2047c3cf0651023630a808baa8e019a003c08b000e1e54061808f011a02440498613000625744d98a0d060e23d4059952305da423a049c08f0f2a023450e8003016e2542003c0930182023400387c1012228a400180be816f283430a88ec8127024c3e0808d012203047f78003016e2542060c13b011e24b43ca808d141a18544694093944a184c52e408b90321f0406180c5000e024c04680910a4a04ac04580c102e224cc5148325152e14d41b0857b29b22a7a060c7d50f820a040608003075a2462045c525022a0a040454115818a05c4033861514b9022e29287d500060eb4061808b12c6257414f89448187030c08a8a2d03de21cc095c8190305045653f80c5000e185c482896705562912061ca9303de21cc0958695155d001e062871d02da21cc00380c3022a054c001879502be05ac062805713825efc4ea418381260234a33416b818a015c047808d26a60e644828a0d0989057e047808d12c6283430a88fc82a726cc0628a5d1542015a08ac0c5152e2abc1cc89c68187000c43980bf8f2a1a54047808d12e2283453386151215001e439881902da03140038057017e04540018153025610a425280c3128904ae40c8093011a2994309812a82a7022c54989bb02a310dc0cb8307068a080c20e4115818a015c54f800312f602fc43988190126023408a8617094a52e4095ca7f132628b208ac8730f2a023c0468115141a241208ac87301861f54aa381f081871e54047808d141a2372060c08d01220c9a05fc873017e000c0478a650f2a02342628a0d0c2a241205fc0bf125a21cc40c8613124e4cfc49740bf818a015c43987c1011a02441938281017e184c3e08091011a0c9c14080c50c2a019a05fc0c514ba192433382b3092e28042f29536816f184c4ae4007818a)) (q (ReplayFast.packedGroup 6 0x571c05e810f046d02f638c80270dfa015c34d95c70bea033c09d871105421a54ab080bd0b4e08da05ec0e3017904ee013869b2ac2008c0838487095a02240b78255017a4312067c0cf05e20bbc23b40cf88e6009c34d8719080e17f406780270d2a04ec0ae85a68277009c02b871105421c6420390b9046d033e01382ed080e028c0658713019e05f434d82c68197009c02b956101461a5438092e502aa515436980cb301e1c4438c823d080e44d434d902511b217f4b1882a1046d032eb1690cb050635b2051c0a3004e185c0b88057004600242a4872d05ca4842051c70125ca07f411e4057804e1a54001802305563bf40d995070046000c6da89830196301c2038378804f028c0138253088211cc17684aa804f008c09d80571b66009c0b5813b00ae028c0118db301ba09e40adc4db2569009e05180230006056c0138269087e10dc0ba86fd0e5a185c35594e32f6e245c2b383770056096c055819507464f8a0bac13b0146009c0ad8269086e069421f94e308fe0d6c073402782b604ec0518023004e0b3417b81a5087e538c073817523f10bde0ae956c859b009c0b5c0230655009e0ad80a30046009c21b8cdb02ba05aa0bac43f034a4d14b6f88d082b7008c0ad80a3027609a416682ab04b608e402b83810c2e1c6c238887b115a211c0ba8ee51de65bdc74242cd82b60e0423a42698146008c13494e308ea185c1bb86d3073a1cd41ca873884d3028c011825b154e22b40a4861703db1cd439c90c5030f0e741ca41759192459a0adc437004f008c013813b8e3a21e43a68f510d6a10f401183f10b5e573c23883610dda29a2051c023014603f626d80dc81974c0486589652c5a0dec38091352bba603a05bd5df0771028e05b871101960f5405b8711004603f4176813b014503f602b80b7004603f2065c0cb00ae02dc011840701fb27146d940cb816e008c7a8867902ea109205bc0230e321a941c780b70196222421240cb80460e3c20390cb004d02de0078023000602dc1f8805705ee343402b80fc816f1c64352838f2196130c13740a38046009e02b8db28047008c166861b030e02dc01380a300ae4f3c1ed93770e3608e443d880d108e1cc44ff863c804f185401181870006009c36081ec804f02dc30a861300ce008c16686290c4e186c0c38f5100ae1e3c9e783db26ee08e417488ca804718540c3800300460dbc0118615016e1c64001802701965f4c1da40cb8006017421e83c4804f000c30a8023016e1c64013805d0769009e16686290c4e2344474840708e1008e16686290c4e008c4748269080e5f4c49b40238c2a184c03382cd0c4e02dc0018025002a008c01380950136032c15a815b0b4a12dc688850b00ae289a134c615059a186c0c380b70006017402b8abf0e3621cc43d87d5108e0f6c13783af26562e72002c00504d10b3630a8003016e184c0338187050254c402b80c3a79e030a0c3c437030e0b344c182fb1fe61ce41ac944909990bee0c382cd0c064c02166c437059a1cd439c87010c064b92166c4372c6e1b4c16688e902925864865861309350b3631481d72a490a0e2038283226a58b20c3c437070211d411c96370b5e015c05b89df157e000c38d88730faa061c39c861b0599061e21b9637030e1b040604187886e0e0423a818713be0bec30a843325b6223c36f92132e0d0bee05b843713be58dc2d78057070238ec21a861b09690b369bb80eb29ea2d7a141c40711d2432a0c7c69b0be902de05b8615059a000c203861302e20b9486581ec816f0a0c16682810c261a6c05b800325b232ec65b8cb9093a063a05bc437016e08f2166c7190bf22d2414182e91f710b1e38c800302ae11dc178835f07cd0af611396ba856f2684564897904ca0d1c222841a853f18a4a74428f902a120437d40f79c0e090c76140b782de02da035c28f053e3b1c03582b701ee01b215bc29f056d01ae14f8ec700d60a3a14fc29f051e3b5c6d383051da10a7e75e811900da0a560ef8294851f0c5476b82bd1da60a7c7638c81051e380c83a93e500d90af634f829f1d8e3204036800320ea340214fcc810d320a7a15bc6991d8d0a3e14782b71dad0a3e036828f1d8e0af402b428f80da0a3c07c8c80857b369c1168ed0856f291c204894d1b4d0a8e20484c2853f01b4147c0031a0241d47638eb125b20a04141c61302e1097e1d7825f0fa6186c3ef96910e6d038607080e5087e1b2c86242758bea210a126c42f01931fac1264007800e0322127c0070ed50936003876e8023001c008424bb0620f6a0ddd0c903760282122c8a50c2e0912117c0a1027207943c3923a8447321476f8ec304462ff4121887f0fde1fcc3ea874d075a0a2423e8ecc8447185475b4221894233620fbc69f034d07be06e80031a1e30140f0d611028257520edc69916ad07360d386991de5069e0d38ee903be03720d3c0dd034e10e41468eac834f076c06e84a1034e122c0e641df89420f820d3c19906c2069c06e811b106a128426d83eb07d23b9c140875d03c1076e08d870b01ba000c67d868d07f6343a0d3c003034e30e41b3811b01ba12844c741a781ba12840d381db10a620bc06e92ef18f9076eacc80dc834f03742509737023506660cc8e1102361c2c20489651b6d06660cc81a701ba0a346fe41cd851a2d1a0d3c11b01ba1c2c1f784a10386) (q (ReplayFast.packedGroup 6 0xeba02fc08300be01dc38886fd0d821aac2b786a10e161c4403680190bea12bc0078163250e10041e640838e16017c03b871100da006437e8f270d821aac2b786a10bea12bc0078163055d01de02f805900ba1c2c00c80770112024430a80350146020c74d40a388ae532c75140919b3e5d046e640898e1618540418e9b18f209cc5f74083ae82007c60f40358dfa1c0401a407780321c2c34d85f50b3e079c7e84073800e58b202fc05d0e1600647408073093a017c00740738e163b6c3858e810dfa01cc76f86950d823b343558507213e08ea039c5b10e163a042c3882d105220f440e88410cb6216429c96f71d9a141ca2a86150e5a2ff402d878713be03da02fce8109461a6c766405d8e163bfc3858eb70e16017477a870b00321c44036869b0bea0a8402f407181ba324c7098c0b0b12033202fc13701b9017614680dc80b31c2c00180eb1a0e0164694974119ee184c68a40598e16016400184310e2200640d9869b1a0e01b42fa82a1026e339a02cc70b0006016434a8d2880b3000c38580eb03be574201ac9010e5a26f2013cedb08ae46ba00fc141235d00663858019004e0ecc00f93bd000607ac51f946f050201640a686fd0e021d741838b9f3032268a013c70b0032007c9de80032b7207aa00fc70b036d0066385800303d6571c38982ab02324f3cb0082b2802f05dc1124007800e06f40048017086e58dc003802704b22774011823900061c04c0792e5080e231414189df2936432c0aa80e502ba189cbe083110e72006435a911105de07042e485f509fa3c5c00f8ea7086245b4285401f803e3a8a013c437000e097412c91350046009c380980f25ca334c0ee802913be0c42013c4372c6e588439a8cf30391001e003952503fa10dc00387391fe60d6471d80170046002400192db02ae458436f86950d42116a003c4372c6e000c10b8017001210dc01180071306336c06d87350e02185497281fb228e03f41004007a782002405085d10bf210dcb1b9135000611749cd84a704c202440ab916101d204040c890c121e63fdc88d805f043a0d0401a842d0fce1fa43ab87cf000e09b42bf8370802f1c2c4f181c30d1a005c204869f0d321a8cbe593ed001e009c018c6a3005717dc0e14027836a1e9a00bd5bd0386444c23597692a6252ec34680230d3e020c2bb802b002e070c0da826e802f56f40e1911308d65da4a9894bb0d1a1c2c01181810d3e1a8c04180d901a615dc015894305d6022400c801700361c7c19a802718ad00ae38586990d46003c00185c320ca2604bae89248047008c346802300620974004802b014100c609f811d082900ae01187110d9a1cd423584372aa214ac09f811d110e40b400480030056096c663803100e63a02018d4d91bba06049e08dad062601743af402b8e221b34aa8813f00ee25d2011c0310c2a008c018846b00565a84129814903d9015e0a98ef4806300ac011840707e24f042048009014211ac001826125b644d411487ab0b82331c1ed80571b5900ae011840707e24f042048009014211bc001810f29b200ac683843101d632d467b85d70b0e05942fc916e8057008c237810f29b2040412d840707e24f042048009014208e400180710062451c8ee82810056015c5fe8ff51d99015e02e8072805700aca968f0e8063028402b80730062017602e8d4480e3008c237810f29b2096c203840900125a84060807100ad01ce6aa8e930f062fba038c00929d6028202ec1650f0630b42c38f7880af2ff402d822e806300ac60a9715193500ae14880ea8047008c018802b086e44d430a84128057015c011802b00ba01c469896590f1d01c602b8023005600c4001861502ae031202ec009000608b4688805d03c624f481b809505ae0b6c01340318012008c01580570142130c07e86a480571a8c0e185f70047015c011869f03861a8cbe581b5001e1e343d3402380ae008c350800904ba0954051802b0d6a1b4c36a8149111e026c55e8a35153a2a1c15485268057015c01180a300121a8404384db04b201b412e802b05ca0b5cabd90cb0062596455388d1089a36e2018cf9d01e2432c7a8825d04aa0604001845d046601c40bf80cf0e6a1ce437e93ef0d5a086c0d583ff052600c48a2831300e5033e7a8878f087e234413e94bd3016087a015cf51010e002416e802b2e5a3eda015c2592f823d4412a80cf089a0ef4865802a819f0964be08f5104aa033c0f694bb005700ac17940cf886e58dc4b28283030e1ce2065cdcd0512331a05ec66b1f39028e350825d04aa0f5c2e0856b122e15b4bb9402384ba1a9436093af0046057499b405780121a5405386990d3601b402b816f0b3e079c2a4945524ea4a7c2b78f9d0cd6498a02bc69900121a6c34a85fd0b3e079cae39270805740dc013d3dd022a42248494023a9ca5efc21b94bb0515002601380f9001210dc0158023133a08f2004c003004632f4004861700460efa004c0a300ae008c01381710146002401580030c9209445ed80a7035d028e013817100560ba44b24057804636d2015c02700ae032c015843f0e5a51542a494bd02e21504bbc402b8146000c065802700ae1c4c38886fd00461c6406780bd02e2002414d869b17b615241dd904b005605bcb0d848705d25e2cb1885fd02f6205a05ec6fd00ae033c09d80270e221a6c15087190bea) (ReplayFast.packedGroup 6 0xee8c381b28067000c03b803b0e3a0c14439803306420124a349529010230d2024d53300660c8401d8077060a00545c3956f03be02045c1403380761c7443e87f710f21d3403b830504fe0f0438c8009002a01740248003006654cc60c8c0f179623e460e8b8901565814b13887f0b1a160435b8213049900ce01984308077005402e80030146178400a80790136000c004805d00ee1c6c43987d500760f3c152830705020e6c46a8423075a4b8c5318cd080770174004801500f2000c38d887d0fee1c6404d80a5208e025c05791871712184c01d40af80f200ce971803319a102ae5e592a11711025e02e8096814b017403b871900325394b5886a1069e05642fa80ec8137000c004805d002a01e438c801900ce026c36086a10e66215c0ac8642813701e438c8277086233c497183e280ef005402e800300ee026a051c07901d654cc607409b813601e418b409b80f23302041c6c12f2e0b14350873306a20d5ca6c9409067a145c5ee4077802a0174001808300ce0a0403b40838032020c5eb979729ca0d3c227838501460e4204bc0491fc5020e02e871900921a9426d80818c26037202ec0490e321a6c2fa95c70542003c0d0864900ba5de2024c689002a0064347800f0bca01240408083050e306a041c009000603ac5ce81ff19a1020638e88730d1e0a12024c68f001e1c7443995290e3a21f43fb887b108e1a3c00785e5002a002438c8003010203ac9718b9d19a201243228589208d020604080150d9a5544347800f0bca515c0a0808317120c145de4083802a00245e58c0f0e3a21f43fb88790e9a21cc41487190bca006400196290266411c5f48bd708c10206040801500f21a3c00785e525f60a04033898b030902060018009002a01e4347800f0bca03ac9718cd114fa0624a114077a556030a00ac617002900961d2983c802b029404b866500ee017c04b86490106005434d839d0e32121c344800f09ae09d200ac01900ee017c01280030136029400a808104e2025c32482ad0c2a12fc0048719118e2f14454844b2dd61c240948467057e5fa436981492eca1cc405580ff28e60ba434d866517bd02ae106810704ae103c2fc90b924f502960b880978c2a0292040c0810c2e025c1568170812f185c01281d30149020630b80ab00ee017c04b802503a20d940e980830032029434d8bc50b3e003c057848705d2030420b808127d5030604187190032507413a40af8912105c1dd40ab804a074c0cb8617014b01dc08c80dd03163a1204dc05f012b0c1c04a8339287e0e0c15280a507ca026c12040a5860e025419c82a5287e0e0c04b80a4812b025405580af048202960e881cf0741009630a802505960292012c077023236cc01285e501b90096041807700be192401281a10ccd0096004800300be1c6414092d90049029603b81191b65020e03b805f0012006436097970e6608d404182c501a20394122800900ee017c00c86c12f2e020c16283570e6608d4a5394d92812145c046c6a10679020e30a807700be020c004811900be1a5400c86c10e66186cbcb84230e3a21ec42381830bc218f42bd94d906c21ae470640838c2a133a03bc083011a09fc2478083011a09fc03b80190d821ccc30d871d10f6211c052857b0c7a0f6a052c38529b101de00c808d01061b04399861b04fe1a54bcb844f29ca2f5c38e887b108e21cc414800304fa15c407380770c1a0f6c24793770b6618f411c81310af6083408194d8811b020c0468447060a28c4052871d10f6211c43c874d0032000c0c1814f01ba02462f08090814b185c0b882d705d20d0a046c6170119028e36983a8811b000c046828107b6178405192fb1971028e04683db0bc20064140871d10f6211c43c874d000616fc97d8296811b05c41ed86151b2a55bc6d94083811a0b2c041408d811a28c430b812681231624263408d8c2e372405284a31b35022e1c289028107260c0418c5706423722041c0090e3a260c0e54077810632f417c8db2804b01dc2184015804a0054ab082b481074b6465e4077999a10ec61c405f8012010a02cc0070479006638980590232002400c87110006017c04686e70e3621ec423808300ee03ac6918cf12dee035c971861501b901de02c80830032023438d88730faa1b9c02f808b0c2a01da041c00300320164004808d0e3621cc02f808301d602444a49464812305c414080030e3621e43a688730f821c4c02186fd19d6332c10783c7092e459461a408d8e26016408c8019011a1c4c004804300060a5c07586951a1a334438d887b10fa211c3fb861500922e72046c01900b21c4c08c805f0e3621cc3ea8829010602347428fa101f5020e00c80590e3621cc37e808880bf1c4c02c81190032017c38586fd0006020c34a8431289a02263ea88290b624d441d640838c26000c7728d0d230e185c601405f8c261b9c02f807782b6037202fc01900b21c6c439882928fa184c37e86670e26016400480430e221c2c37e80dd09b617d4150805d890e0ba4202405980ba184c385801900be3a4c02c94511e1d0166385805f00b23c6c7498ec30e2201b434d83031cc50166385805f00b21a5478740598e16017c749805900320114a87882d107a0f6c78b958710d2326a02fc0770d2a020c02f870b0112128c751408980b2017400c870b0b6220c43ee861508ae)))) (q (q (ReplayFast.packedGroup 6 0x5462d40db802a377206cc015139d035e00a8bd081a700545e040d1802a30c2067c0151909033600a8c40819300545d240c5893e0e32013c0151e2e005400184c50052009a053c0151e75026e00a8d3880cb12a41ae40498006330200bc51f0001005600a806500921a6c38e88731052005c00782870bca0b2c2d88497302a30aa032c71d10e61f5400b95470092019400b8015171605046ed898318550126014809b0092515a04dc0150006026c2344049802e026c2e78352802f00540018d35002a026c02480030e32005c34a8430802f1324001801500522e9c04d8049018a029c38d88731032005c62180010d36184c007850d19f1031600a809b0092000c66b871d019221cc62188290d36605400784970189005e34d80168193192438e887310f200043e0874d078e581414086b52b8205c2062d2ef1a11030e1c38377118203060eb841c81671c24c0c977f29a202bebbf83070a7502ae0b4829f01cd0296a5082048147145c000409b8052015c0a240918b9a003a003cf2f0122000c6948141000e389478780571d36545c80492c50a5a1bd47664097a01204aa003cdcd00ae001c2038072800f02846e68e9b000634a421b800708ea0d841c08c9f012253e404f87d92bda1f140e3832505ea10dc20e40918052307a042c0031a5102062658505001d01c605983072f3a50fc0a1839b054a0dd445481c480cf37fc0388e0100ce01e60ef800e80cf1a8c03340718d32019e70380151c11018ea6783da80bf4ffc1f98307088621d45714017854e005a02ec0850541005e00b817100af184c00040178232005a021c0010c263662019c6c10e6500a630a8000802f003c001801700ba2ec41438cb0802f005430a8ef68013184c15d40018002000c00480171a190006000800983ee0022000c00101ba136c004811b0e161a64206868d1d5e0b040cd8eee800300240fb800100c6005c004811b03ee00a438580dd027a179c12f8eae805300240fb81da8003005c77b80011b65005e34c80098052005c0048eff1e0e02546dc40178006345402b8017001236e4a5c8efe802f36e400b811b00b2324c34a8f031c260d9c00b8e8b01ba161426d8eeb0b3e40341768faa802f185c004c0170d3e002200bc0090d2a00a477f80291dea36e40048017192621a408d40178052000cadc8d148013005c6db8017001235cc01980171772090c02180dd012e36e434c8db28087069c12180dd0b1202446dc403387b6005e019801700e2069c00b4033802e010c00180328087019c00b800900be090c14c804280bf066402f4033834e00ca021c7ef1082118c211811b01ba07348898589136d005e03c8009002e010c77f40798006019c00b80791e06063414b40798012000c03c8ccd1c26461c705407981ba01e46ad80811ac1025e2c480918bd647ba03cc0dd012201e402e8ef51dd6090c2c493ab06c20d9c64982190eb902460018d1501d6020638e82430b1207a203cc0dd0236005477580790b120b0c3f99677192501e67758243058621fc6494067802e00245e48bad180230240338c0b00860174a2c886505862e14b1480dc80cf069c03c40178236005c03381cd1e05019e00b80671dd607dc038c6991dc9019e00b806701ba111c00480030102090c0488d151dfe0fcc03885d30445024606e85890e26111c1cf81f72612444c30d864110961fdc43f80912c2a10640c981d50cfe100a048c6991915020660581f700f31a6460140778d6a1bba033c0091c2607dc02fc6991c19005e004811b002e0c1477e806700be383a033c11b02da005a02fc2ab01ba1c7443d88470b1219141218c06802f046c06e8713088e002400b8e111dd230242f581fe802f037438e887b108e002400b8c611912044c5c2401781ba1c4c38e887b108e21e43a680170122382a00bc0dd0e3a21f43fb88790e9a0f04950960510fe589cb1485590b160d34109842f14aa0322004c0170012017a00bc01708b2019c34f8db680cf005c22c83db0d46003c00b81c30b920fd408d8a4d2a623d4421e92c70c361ad423b83610211017e02f80171a22046a02fc017023603d46dc40178006005c004805f01420dfc3ed882f1a2a302c09c94f11d6d017e2038009002e046c6dc801f80322592004c0090235005e22e8003002e007c0cc80338d32343200fc69103ee343200bc05f002e00cc3488eb5003e3022019c05f03ee3abc00f8c02802f07dc00b86991d5d005e019840b02361c2c4b281f7002e1a146d94017823607bc019870b002e1a8c007805f03ee102c0e185c90926186c889974908821a646018a5f1de206e451182810841017e351800f000603ac60081e11d5900ce019811b130e07dc0ed81f700be018e34c8d5c80bf046c0fb870b0d46003c0b2868d08121a6477782c100c500ce351800f000633ec7568bf3168e00cc1518eb48053005408d40258cae00a418683a5004a57fca4e405d802a0f0403c805d00ce0a0400192d91a550176309811a8093000c695403b821a0992019d4f92ae20f0a00ac00300662aac00a803b00661c74439884d180e544c3098bea807700cc00a800300763534262403b8d2a00cc00a803b184e1a5401d8033002a304401986950006005401d81b32a1a2b442f0803300be0fdc38c818f1f7100ee0198003009254cc01d80ea8093000c14b82ab2a11) (q (ReplayFast.packedGroup 6 0x2a41768b148003005c00096c90052029c183809901061d7458a8051004a0e6c454802f01162ab2041c0170052030c053800700060cc4004808f01a254d407c4017800200a405383072f3a50fc04196bb173e08c417182e10242061a000c029014e0b24183841d0132005c00083072ea20ae42b980852566028c58a4017860e106415c80a9002e22a2061c2c3014d025e0a08128808b0114014810f0262047407f814303ca0eac06a8096808b00a408e80ff0262043c06d83fd0142101c03980fa806b00a400a80452a2900860998021000e000c014816508a500860bd80030052008421880eb007602240cf80cd012600d41b38f5c8113000c06140218052060c01080030c9200a400c81b10d3605ba010c649024e04a408e811b0b0e0d9c00c80f303120084044884081e71ccc39b86b5084603ca0c4c1270c36008431e41838c9255840c1958303e25dfc00b8454830700a406980e901b60f6c2c386f502b105ee0018649005200640d880d702ca04cc0a782c3033e609c08341758282034a0b7c59f02de571c2fa8141223500ee075803b086105b6001811882d31a6c2cf416182c203720b1d00322ae051c8a84161813e03a202dc05b07b9055604d814101a105269e18266820b1e0c20380a081cf0d841c2838100f50386075845d0186033404d800d08620d9c02b81390126161c062c0351f5629ec7ae40c380120452007c4f1001d030626e800e817b139400740bb8b12003a057c4c1001d02ae2ef800e8003075c000408d8c0e0002045c1d9000102169fb831a810711b415e405b8cb208aa004c0270136003421880010c26002201dc587027100d60068519000603240498119048602ec01d966f2105002618380350eba5e74b7381030012016c11f814908921134073405b88960302004c0352f3a5b9c30a875d06c2000c18380093032030c068809b01da49a407e400980b60d840048007060e1c1448083690a3a1abc35a86ed00eb51a4431403580ea00d404195bb2efe02bc28f83ca81070c1c38286552a36020a03ac0850dce01d2042c6e701320c1c38286550107107c0ec895480eb0264bbf851f0c0e0f2c556405b8252000c02d813880d304e4099818301f20ebc00687d52d1204c202dc141025646bc09b404b8006026a019c00f1b5e07d442f8dce801b00a400086130066012c02d800d0475016e34f86950109012e001869f02710036001803301d60004309800d018a1a7c04940338d2a1a7c00680330002184c350800f000e01a434586e7004e1b040b1844d0096135c03a82e905da020c7e58fa91f2a3e7c7b0834b0512016c39f84010211020e260817502aa016c06240759f6602f47de40698d161a7c03640338066020a01bc15704c62b34aa290ce806700345eb87130d8209fcbcb803304fa08d42b8860100ea0fe2006c083001a0234bcb94e50d821a2c0459415006e01a4147859d020a29cc19d82d70d3e01b4ae385f505d21a5a045c083001a2f5c04680332f2e08d4a7292dd0115003604188690019023638980350019020e34f802680d31c4ca0a8bd7015500de1c58713282a05a414f8896801b1a7c013800d006e01a437e86572f2e4bdc0b040698c2610ac0349717061e0234a6c406980d210ac18486c10d56184c041872f0c12274a041c019006500de00680270d8200dc1fc86fd08561aac04180e1005a5edc44d85210df61eac07194a681c30c3c97b8bdd0f55020e9d780e1152a5eda01bc02729ca00dc1c780e100320d3a01bc0270d8200dc37d837d00320b1201bc00d004e14f401b400d804e003400c808282c71a2c94f842b0dfa195c11240ef8a3a000205bc0b72aee03bc43480268217160c00740ef8006108c006828102da026c07e87d70c2a05ea05bc307004d01bea1f8026801b1a841c4869508ba042c05085ff2b8e00340f2861702c612bc03782090416080caaa919680df0e2491f84c3001e117418c970721520b9c1699049241e01bc232400d8d42003408580a10986571c2ff800f07121a540b5815703124434257854d016e120c2a3970705ce03ba0c4c05702c5042ea7d838913be0e8cbe9822702161bec48f802682170624203868b00da277c1d182272fa6227c35094fb0d2a24fc08580e7159e15a42488163095e4a7cae385f5250e483c335928a83131a54350840729f616bcae385f502da184c0b184af24b5005600a91ac810b00540424007802a001a031c01500c5032e00a80ca812700540494187802a06ea050c0150141061600a84b08307005425c405b802a016a03dc01500f505f600a824682f7005419b40d5802a0352036c01500d902d600a80b482ef0054b5c4175802a0f320b8c01522d9053600a814c808b0054022416f802a079a0b1c01502c505b600a8f0682d700548b04165802a22620aec0151221056e00a8ede82b300546d64155802a3b0a0a9c0151a0d053e00a8d7a828b005470d4143802a38d209fc0151aa904ee00a8c788273005467b4137802a3a02099c0151bf504c600a8ea6825700547494129802a2fba093c0151829047600a8c2c823700545c74119802a335208ac015198d044e00a8cb4821f00546534109802a326a083c01518c9040600a8ca881ff005478d40fd802a38da07dc0151e7903e600a8eaa81ef00546f040f1802a3b8a076c0151e3903a600a8d9e81bb) (ReplayFast.packedGroup 6 0x1a8c000802b0002070c00d85c9004e001400f8031004a003a018c01b005f3b1403c8ece801f16c4007882c803f002400d80159e2a01e4791400f901220f432d801501763c42002c001004e070c00781ad036a08e400381810036001401785c9003e30bc79683d128a24494a908289040e3d02007c00f004b0f44524801b004e015c74e400f804a003c000802f0386172489280010d32006c00280791841003e0008025290e001c004801b000a070c2e4800300621a643a385b1105a20f44048039015e003c05d8c2e8073196c5fb40318002070c2e49101005d009600086990002006c0e185c91e2200861e893ca803f006c002802f028230ba00dc035000200bc0108141003e006c0e185c922020ebc1e887db105e522c34c800d1d95007e000801b0d4602ec34c868d003e070c2e480311b4a371c0128a49008500c600086a300f2006a010c0010036007c0028027052a2ef200dc01f07b50016000800504b200c2002c47905ca11e41c0847905de000434c8001004200140c0803b006a185c2cf868d08f2006c0f2845d095e2f7c2b78527007a00e484e91b724ba00fca3b4039824600e201ed03d2036404c1b58fdd042a00f201cd03924e600e48de4021806a011200dc001020602e4a6b801b0d1a167c0104039842a00e201dc89f000200ec0154047844248d2022c02b000100ee34e8000805f00d4000802f00761a6400081c30bee102c00f8048807700bc00180271a5500be01780358d460002017c00300f203aa013c6990001008e1448ae8804313545ef4019a06249440a3819d249a5b0492540178c2e167a009c4b3025e5bc2004c68d0001001e34f80018012001c0008003002600a408a83930226054c00380030052032400980190002007cb1084070c3653bc0504013800e012a004c089000f008c07b80070012008c0804009804e00a41d58001005e03b40aa801705020ec43ed882f0025001e0048021006a0a2400380a701e203b434d85cb0bea1a2402e80b51f9100860008021080e007a01ac00900520eac000803b02ba00d4068802702d600647bb86d3050500ee0048141006b00041d887db105e16cc85c8407003e004c07640098052034c004814d1445002607b83ab01960a041ed8035005205d400480190d360194ae380bb0d124c6c036861b0e66554c022401380520eac0094035807603fc0148003086203548d7815a800300ec0008499006a00a401d800102e2402406d807b030a0d8404e806e806b00ec0008499004e00d400383ab007600040bb802902e2011a01ac029000200ec0b88035008f4a8c94040358052000401d8171017d0006000802301f900060118001009e008c023802901a204041b3803500ae03e2027c023008e013c028800705120402028c029004e011c011828107565de424b81552a29013e0118000808f05b4001802901c101160ac814d0bea123201dc00d0006026c014803b001a545c0684001800203da01dc69506c6001a012c5b102ce0052011c057001100862fc90b9000600a40b581571ed90056057800e80130024006801501b603a406e83db0b0e00840a796170052090c06940218052003400a80db01d20f6c2c3800901ba009c001802114f6067cad980cb1f2d008600a800901a605840138023001a036c07483db0b0e03647b18f5902f2167c03180a1080e2434043850123f9005602c8029001200340018015019a10c408c809301d600ec1b380c4802b00940148027001201140108145024e04241b3809f006a0a24003819f018e005201ac149075900860048045004a00a400685870042046c06b80352b72001a01ac367004e00d414083ad02be1f6417a874d00ee152201ac0272ef21a6c34483730b3e01b40be8fc68043009400480450b0e008408386f5019d00860048045004a00d40038289008e0082022c00d0089011e04f83670f8d0086013800d004100d6012809f00520024013800d033e00d40a1858702d23d8a01ac027005200240cf8025013e003412180451ebe3d642c3836705da2b242e08faa804b00a40048003027604e40958129004a025c0344025801204dc001813901ea01cc082813e802b3d740cf80268013009c00680090c921a6c344981505860094125859f27a201b47e380af02b10026003800901d20f6cba08158801300a40018009000e51bc140875d092a0d84073801505da3d9a00ac015012e01d43a4402fa9c60542012c0ef0821005e0008861004d004e0788155291500060138001016e0c1c15c808d0839000601480a700020e7c55680132f3a005c08f80550049005e0538013287e5e7417080a7002650fc18380012bd65e74171839f0132005c0c3810d05620b4450f4017814e004cbce8001073e2ab40148125054a0092009c0a700020e7c18383f30132030c0038029002e004c9908009005e011c0588053015229e402f80ef0d5e15b401a82b706d63eec7d88f891f6e0c747da402f8052029c0008013002e0e7c55683072bd60264012812d024a02945ba8a1f005e02b402782b7030d013e16c82d50eb900be3db8599030d00961cf8aad060e57aca56809906ca01f45ba82ff0149004e1cf8aad060e57ac04c811f0026013c0178365004a2dd438a80b2802f029c000839f155a026404583070052005c012839b0539005e014839f060e0fcc1e980b306ca))) (q (ReplayFast.packedGroup 5 0xd400b800d0002006c7db4001806a005c000800d00123b0409a80571cf500260008017006a042c05d800d00161724001939f1d9639fc1e891010c2e2fea000c035002e002400080130029005e01a802f003200d400791af0282001c01080bb00f23edc00b8c208043002c2e48f2d185e514430b8ea8803300d400585c9000600846954015806a002400a8029003201aa014c00301d601e46914019801a00647848f1f235e050405d8c19002e3eda00ac009002900961e8967a8037015c2cf4019801617240104013815e3eca008c3d114ad002e01a8045001600240278025001600fc048801b1f6e0024539802c8017006c7db8007009e002c02580550b4d002e00d8fb700220024539800b0026006401484fb249648c422f91b68053006403f801b1f6e00245398011004e001c027800300561c045c680330836005ca4d9111037d006600d8fb70022001c00c9811006d0066008800b22065bc2005c2ef06c2006c7db800705b604442a8801100363edc003981123fa2a2451b800914e63f64014804f0032058c7ce8b69043a002c1a4824f04924eaa016c0af24c900a60048007009e3cd4003804f0052001c00d8fb7001229cc027926501223b82014c0af1dc1006e01a800900360044004804f0052496c8df80c124ca4fb493b8639001d00a6004804f02e6052c92a802909ad006e1b98fb302963ee2008c0450022014c30b803500362924027802707a23a7200dc04f006a006c055800e8053052c92a857524ba18d4007401ba4b6013c008805524a203940048027006a5ccc1678f9d06920cfc024818101c605fc8ab8773043a002c3f3842e802300d4003932f1f72002401a8fb7005a0b7c7ce806105d600a40d481a300fe009c02781730296135c92a915121ee47a419f8117008209ac00d804d095e230c23d852524c200442a988110a1100b6016903b024602f492d93d124c900b60b981f3029640cc9e89034803700b4269801a805300a401c401b80b20204175802705be006c13d8032803702041788fb700363ee40a5925480b3009cb994037803e47f2002c005006d015600281f880031e340004053800a2b22028d0990001013e95f800080970014b644049800a5ba2022d5390001010e3928000807f0014033403d800a2f3a01dc0051c4500e6002826280631c9c000402b8e520002012c0051c59007e206800080370f44794400f80021a7c00180270002001400780eb15163c441e8848b283e3c645b48289193a10347d884af00e20f6a007c0eb182e05040078f1107a25452007c1412a2a006c24b8281001d006e0a0928101223b12007d7791e31001600084090002) (q (ReplayFast.packedGroup 3 0xd40068027001200545b683d12b6e44045728ad3097a007400c4005801e004c0058007006a003400a8011002a009c004800507be005c05d86170033009c00484af0b3e016c944401187a2196c429882f2aea0f4432d8853105e004442a87dd00360fa400c401b87a2009c0048ad7075a008c25e84af1f89003e01a8015042202ac00b83d1001e006632d88550fba0024adc961107b62b84565809516c5005e013800916bd00560758007006a00249ab8027001a005c00280150c2e02ec257859f008e014200bc03500f1005601380071a4d0006021800080270ba4000400d80620002005c2ed0001002600f8001804e) (ReplayFast.packedGroup 2 0x3001200140078007006a000401380150016003401d83d12202185c01e400d804a3cb406f8f0c801700540048005001e001c01a802700163a6409e8a4921e1002e0068035004e12bc0078007000a39047e24009800a003c009800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37237 : (runProg 6 (evenMask 217) (s37237,get4 s37237 0) p37237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 46] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6663 := (m.poolC false [36, 46] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h54 h61 h64 h84 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s37237 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z6753,(R u1 Z5 1)⟩,⟨(R u110 Z685 110),(R Z4483 u45 45),(R Z7591 u28 28),(R u110 Z685 110)⟩,⟨(R u84 Z1434 84),(R (R Z5029 u45 45) u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u110 Z2323 110),(R Z5619 u107 107),(R u110 Z2323 110),(R u110 Z2323 110)⟩⟩,⟨⟨(R u84 Z183 84),Z3868,Z6939,(R u84 Z183 84)⟩,⟨Z864,(R Z4662 u112 112),Z7778,Z864⟩,⟨(R u1 Z1672 1),(R Z5280 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,(R Z5723 u107 107),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z362 71),Z4103,Z7138,(R u71 Z362 71)⟩,⟨Z1053,(R Z4809 u53 53),Z1053,Z1053⟩,⟨(R u116 Z1861 116),(R Z5385 u107 107),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2957 121),(R (R (R Z5834 u45 45) u53 53) u63 63),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z546,Z4318,Z7325,Z546⟩,⟨(R u84 Z1219 84),Z4925,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2038,(R (R Z5523 u29 29) u107 107),Z2038,Z2038⟩,⟨Z3428,(R u61 Z6271 61),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,Z6802,(R u65 Z27 65)⟩,⟨(R u7 Z725 7),(R Z4527 u112 112),(R Z7645 u28 28),(R u7 Z725 7)⟩,⟨(R Z1499 u125 125),(R Z5046 u63 63),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z5639 u53 53),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩⟩,⟨⟨Z268,Z3975,(R Z6995 u28 28),Z268⟩,⟨Z899,Z4698,Z899,Z899⟩,⟨(R u42 Z1726 42),(R Z5302 u63 63),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5746 u63 63),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4203,Z7169,(R u65 Z421 65)⟩,⟨Z1088,(R Z4834 u53 53),Z1088,Z1088⟩,⟨Z1919,(R (R Z5402 u63 63) u112 112),Z1919,Z1919⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5855,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z576,(R Z4373 u29 29),(R Z7401 u28 28),Z576⟩,⟨(R u121 Z1276 121),(R Z4948 u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2078 u112 112),(R (R Z5541 u29 29) u63 63),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3470,(R u61 Z6435 61),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z6852,(R u1 Z43 1)⟩,⟨Z771,(R Z4598 u107 107),Z7713,Z771⟩,⟨Z1589,Z5206,Z1589,Z1589⟩,⟨(R (R Z2478 u46 46) u64 64),Z5660,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4026,Z7049,(R u7 Z308 7)⟩,⟨(R Z941 u20 20),(R Z4731 u63 63),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,(R Z5334 u29 29),Z1773,Z1773⟩,⟨Z2853,(R (R Z5799 u107 107) u112 112),Z2853,Z2853⟩⟩,⟨⟨(R u42 Z459 42),Z4255,Z7223,(R u42 Z459 42)⟩,⟨(R u7 Z1137 7),Z4856,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u110 Z1955 110),(R Z5425 u29 29),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z3319,(R u61 Z5959 61),Z3319,Z3319⟩⟩,⟨⟨Z596,(R (R Z4407 u29 29) u53 53),(R Z7450 u28 28),Z596⟩,⟨Z1341,(R Z4977 u29 29),Z1341,Z1341⟩,⟨Z2207,(R (R Z5569 u29 29) u112 112),Z2207,Z2207⟩,⟨Z3528,(R u61 Z6603 61),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,Z6895,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z806 u112 112),(R Z4630 u45 45),(R Z7748 u28 28),(R Z806 u112 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5239 u45 45),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5690 u112 112),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z4070,Z7100,(R u71 Z330 71)⟩,⟨(R u84 Z1007 84),(R Z4777 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,Z5357,Z1822,Z1822⟩,⟨Z2875,(R (R Z5815 u63 63) u107 107),Z2875,Z2875⟩⟩,⟨⟨Z497,Z4290,Z7262,Z497⟩,⟨Z1182,(R Z4884 u112 112),Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R Z5486 u45 45),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3373,(R u61 Z6075 61),Z3373,Z3373⟩⟩,⟨⟨Z650,(R Z4439 u45 45),(R Z7512 u28 28),Z650⟩,⟨Z1390,Z4999,Z1390,Z1390⟩,⟨(R u42 Z2254 42),(R (R Z5586 u29 29) u63 63),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3574,Z6731,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,Z6759,(R u1 Z14 1)⟩,⟨(R u110 Z693 110),Z4490,Z7598,(R u110 Z693 110)⟩,⟨(R u84 Z1438 84),(R Z5033 u45 45),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,(R (R Z5624 u63 63) u107 107),Z2332,Z2332⟩⟩,⟨⟨Z189,Z3899,(R Z6949 u28 28),Z189⟩,⟨Z882,(R (R Z4670 u63 63) u112 112),Z7808,Z882⟩,⟨(R u65 Z1695 65),(R (R Z5285 u45 45) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5729 u45 45),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4110,Z7146,(R u71 Z366 71)⟩,⟨Z1062,(R (R Z4818 u29 29) u45 45),Z1062,Z1062⟩,⟨(R Z1893 u45 45),(R (R Z5389 u63 63) u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5838 u112 112),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z551,(R Z4334 u107 107),(R Z7355 u28 28),Z551⟩,⟨Z1223,Z4931,Z1223,Z1223⟩,⟨Z2047,(R Z5527 u29 29),Z2047,Z2047⟩,⟨Z3441,(R u61 (R Z6311 u28 28) 61),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z6825,(R u65 Z31 65)⟩,⟨(R u71 Z740 71),Z4535,(R Z7651 u28 28),(R u71 Z740 71)⟩,⟨(R Z1574 u29 29),(R Z5052 u53 53),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2443,(R Z5643 u53 53),Z2443,Z2443⟩⟩,⟨⟨Z285,(R Z3994 u29 29),Z7012,Z285⟩,⟨(R u84 Z904 84),Z4704,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1744,(R Z5312 u63 63),Z1744,Z1744⟩,⟨Z2761,(R Z5751 u63 63),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z428 65),Z4212,Z7189,(R u65 Z428 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4838,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1928,Z5406,Z1928,Z1928⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z5859 u53 53) u63 63),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z583,(R Z4378 u29 29),Z7418,Z583⟩,⟨Z1282,(R Z4952 u29 29),Z1282,Z1282⟩,⟨(R Z2082 u112 112),(R (R (R Z5555 u29 29) u53 53) u107 107),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3491,(R u61 Z6507 61),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z6859,(R u65 Z63 65)⟩,⟨Z778,(R (R Z4607 u53 53) u107 107),Z7727,Z778⟩,⟨Z1594,(R Z5218 u53 53),Z1594,Z1594⟩,⟨(R u121 Z2538 121),(R (R Z5676 u53 53) u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4038,(R Z7072 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z948 84),Z4739,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1788,Z5340,Z1788,Z1788⟩,⟨Z2859,(R (R Z5803 u53 53) u107 107),Z2859,Z2859⟩⟩,⟨⟨Z472,Z4262,Z7243,Z472⟩,⟨(R u7 Z1146 7),(R (R Z4869 u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,(R Z5435 u45 45),Z1963,Z1963⟩,⟨Z3328,(R u61 Z5983 61),Z3328,Z3328⟩⟩,⟨⟨(R Z621 u45 45),(R Z4412 u29 29),Z7470,(R Z621 u45 45)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z4983 u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2242,(R (R Z5573 u29 29) u53 53),Z2242,Z2242⟩,⟨Z3545,(R u61 Z6639 61),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,Z6904,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z810 u112 112),(R Z4640 u45 45),(R Z7753 u28 28),(R Z810 u112 112)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5250 u45 45),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z5696,Z2613,Z2613⟩⟩,⟨⟨Z334,Z4076,(R Z7108 u28 28),Z334⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4783 u63 63),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1829,(R Z5362 u63 63),Z1829,Z1829⟩,⟨Z2888,(R (R Z5820 u45 45) u112 112),Z2888,Z2888⟩⟩,⟨⟨Z512,(R Z4297 u53 53),Z7273,Z512⟩,⟨Z1198,(R (R Z4888 u63 63) u112 112),Z1198,Z1198⟩,⟨(R u71 Z2010 71),(R Z5503 u53 53),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3384,(R u61 Z6143 61),Z3384,Z3384⟩⟩,⟨⟨Z654,Z4451,(R Z7524 u28 28),Z654⟩,⟨Z1421,Z5006,Z1421,Z1421⟩,⟨(R u42 Z2258 42),(R Z5591 u112 112),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3610,Z6737,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,Z6775,(R u1 Z18 1)⟩,⟨(R u7 Z710 7),Z4502,Z7612,(R u7 Z710 7)⟩,⟨Z1484,(R (R Z5038 u53 53) u112 112),Z1484,Z1484⟩,⟨(R Z2347 u125 125),(R Z5629 u45 45),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3931,Z6978,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z887 u20 20),(R Z4678 u53 53),Z7827,(R Z887 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5289 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2703 116),(R (R Z5734 u53 53) u112 112),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4116,Z7152,(R u71 Z370 71)⟩,⟨Z1072,(R Z4824 u29 29),Z1072,Z1072⟩,⟨Z1900,(R (R Z5393 u45 45) u53 53),Z1900,Z1900⟩,⟨(R u121 Z3055 121),(R (R Z5842 u63 63) u112 112),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z561,Z4350,(R Z7359 u28 28),Z561⟩,⟨(R u84 Z1227 84),(R Z4936 u63 63),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2054,(R (R Z5531 u29 29) u63 63),Z2054,Z2054⟩,⟨Z3447,(R u61 Z6347 61),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3715,(R Z6839 u28 28),Z35⟩,⟨(R u71 Z748 71),Z4546,(R Z7689 u28 28),(R u71 Z748 71)⟩,⟨Z1580,(R Z5056 u63 63),Z1580,Z1580⟩,⟨(R Z2451 u112 112),(R Z5648 u53 53),(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z292,Z4002,Z7027,Z292⟩,⟨Z908,(R Z4714 u53 53),Z908,Z908⟩,⟨(R Z1760 u106 106),Z5321,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z5791 u45 45) u107 107),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4230,Z7196,Z440⟩,⟨Z1114,Z4843,Z1114,Z1114⟩,⟨(R Z1946 u46 46),(R Z5412 u53 53),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3257,(R Z5864 u53 53),Z3257,Z3257⟩⟩,⟨⟨Z588,(R (R Z4390 u29 29) u45 45),Z7437,Z588⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z4960,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R (R Z5559 u29 29) u45 45) u112 112),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58)⟩,⟨Z3503,(R u61 (R Z6539 u28 28) 61),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,Z6870,(R u65 Z67 65)⟩,⟨Z785,(R Z4616 u107 107),(R Z7737 u28 28),Z785⟩,⟨Z1600,(R (R Z5227 u29 29) u45 45),Z1600,Z1600⟩,⟨(R u121 Z2547 121),(R (R Z5680 u45 45) u112 112),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4054,Z7079,(R u71 Z321 71)⟩,⟨(R u84 Z997 84),(R Z4747 u53 53),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1813 u107 107),Z5346,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2864,(R (R Z5807 u53 53) u107 107),Z2864,Z2864⟩⟩,⟨⟨Z483,Z4271,(R Z7250 u28 28),Z483⟩,⟨(R u71 Z1163 71),(R Z4874 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z5452,Z1977,Z1977⟩,⟨Z3339,(R u61 Z6011 61),Z3339,Z3339⟩⟩,⟨⟨Z631,(R (R Z4417 u29 29) u63 63),Z7479,Z631⟩,⟨Z1373,Z4989,Z1373,Z1373⟩,⟨(R u42 Z2246 42),(R (R Z5577 u29 29) u53 53),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3550,(R u61 Z6675 61),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z159,Z3858,Z6916,Z159⟩,⟨(R u65 Z845 65),(R (R Z4645 u45 45) u63 63),(R Z7759 u28 28),(R u65 Z845 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5257 u63 63),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),(R Z5703 u53 53),(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4087 u107 107),Z7123,(R u7 Z338 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4791 u45 45),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1839 u52 52),Z5367,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5824 u45 45) u53 53),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z519,Z4303,Z7284,Z519⟩,⟨(R Z1207 u20 20),(R Z4893 u63 63),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z5512 u29 29) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3390,(R u61 Z6183 61),Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4462,Z7542,(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),(R Z5011 u63 63),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2262,Z5596,Z2262,Z2262⟩,⟨Z3616,Z6741,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,Z6790,(R u65 Z22 65)⟩,⟨(R u7 Z719 7),(R Z4518 u107 107),Z7627,(R u7 Z719 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5042,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R u110 (R Z2396 u106 106) 110) u112 112),(R (R Z5634 u53 53) u112 112),(R (R u110 (R Z2396 u106 106) 110) u112 112),(R (R u110 (R Z2396 u106 106) 110) u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3963,Z6988,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z892 84),Z4686,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1718,(R (R Z5294 u53 53) u112 112),Z1718,Z1718⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5740,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4191,Z7158,(R u1 Z392 1)⟩,⟨Z1076,(R Z4829 u107 107),Z1076,Z1076⟩,⟨Z1908,(R Z5397 u112 112),Z1908,Z1908⟩,⟨Z3071,(R (R (R Z5849 u53 53) u63 63) u112 112),Z3071,Z3071⟩⟩,⟨⟨(R Z572 u28 28),(R Z4365 u63 63),Z7377,(R Z572 u28 28)⟩,⟨(R u121 Z1268 121),(R Z4944 u45 45),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2069,(R Z5536 u29 29),Z2069,Z2069⟩,⟨Z3455,(R u61 Z6387 61),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3755,(R Z6843 u28 28),(R u1 Z39 1)⟩,⟨Z758,(R (R Z4591 u45 45) u107 107),(R Z7694 u28 28),Z758⟩,⟨Z1584,(R Z5200 u45 45),Z1584,Z1584⟩,⟨Z2463,(R Z5654 u107 107),Z2463,Z2463⟩⟩,⟨⟨Z296,(R Z4018 u45 45),(R Z7043 u28 28),Z296⟩,⟨Z932,Z4722,Z932,Z932⟩,⟨(R Z1764 u106 106),(R Z5329 u29 29),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2848 u53 53),(R (R (R Z5795 u45 45) u63 63) u107 107),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z452,Z4246,(R Z7205 u28 28),Z452⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4848 u63 63),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5417 u63 63),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z5870 u53 53) u63 63),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z592,(R Z4398 u29 29),(R Z7446 u28 28),Z592⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z4971 u29 29) u45 45),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z5564 u29 29) u45 45),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z3519,(R u61 (R Z6555 u28 28) 61),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,Z6880,(R u65 Z71 65)⟩,⟨Z796,(R (R Z4623 u45 45) u112 112),(R Z7743 u28 28),Z796⟩,⟨Z1604,(R Z5232 u29 29),Z1604,Z1604⟩,⟨Z2560,(R Z5685 u45 45),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z326 71),Z4062,Z7090,(R u71 Z326 71)⟩,⟨(R u84 Z1002 84),Z4771,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1817 u107 107),Z5352,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2869,(R (R Z5811 u53 53) u107 107),Z2869,Z2869⟩⟩,⟨⟨(R Z490 u106 106),(R Z4281 u45 45),(R Z7254 u28 28),(R Z490 u106 106)⟩,⟨(R u71 Z1171 71),(R (R Z4879 u45 45) u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),(R (R Z5477 u53 53) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3355,(R u61 Z6043 61),Z3355,Z3355⟩⟩,⟨⟨Z644,Z4422,Z7494,Z644⟩,⟨Z1384,(R Z4994 u45 45),Z1384,Z1384⟩,⟨Z2250,(R (R Z5582 u29 29) u53 53),Z2250,Z2250⟩,⟨Z3568,Z6713,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3862,Z6923,(R Z165 u20 20)⟩,⟨(R u65 Z853 65),(R Z4650 u112 112),(R Z7765 u28 28),(R u65 Z853 65)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5266,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2646 116),(R Z5707 u63 63),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4097,(R Z7131 u28 28),(R u7 Z342 7)⟩,⟨(R Z1046 u53 53),(R Z4795 u53 53),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u116 Z1852 116),(R Z5372 u63 63),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2923 116),(R Z5830 u45 45),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4310 u63 63),Z7301,(R Z541 u107 107)⟩,⟨Z1212,(R (R Z4900 u53 53) u63 63),Z1212,Z1212⟩,⟨(R u71 Z2023 71),(R (R Z5517 u29 29) u53 53),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3422,(R u61 Z6215 61),Z3422,Z3422⟩⟩,⟨⟨Z679,Z4470,Z7581,Z679⟩,⟨(R u84 Z1429 84),(R (R Z5025 u53 53) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u112 112),Z5602,(R (R (R Z2291 u106 106) u107 107) u112 112),(R (R (R Z2291 u106 106) u107 107) u112 112)⟩,⟨Z3620,Z6745,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z6754 u28 28),(R u1 Z6 1)⟩,⟨(R u110 Z687 110),(R Z4484 u45 45),(R Z7592 u28 28),(R u110 Z687 110)⟩,⟨(R u84 Z1435 84),(R Z5030 u45 45),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u110 Z2325 110),(R Z5620 u107 107),(R u110 Z2325 110),(R u110 Z2325 110)⟩⟩,⟨⟨(R u84 Z184 84),Z3875,Z6941,(R u84 Z184 84)⟩,⟨Z869,(R Z4666 u112 112),Z7787,Z869⟩,⟨(R u65 Z1689 65),(R (R Z5281 u53 53) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R (R Z5725 u45 45) u112 112),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z363 71),(R Z4106 u53 53),Z7140,(R u71 Z363 71)⟩,⟨Z1054,(R Z4814 u29 29),Z1054,Z1054⟩,⟨(R u116 Z1864 116),(R (R Z5386 u53 53) u107 107),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2961 121),(R Z5835 u45 45),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,Z4321,(R Z7333 u28 28),Z547⟩,⟨(R u84 Z1220 84),Z4926,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2041,(R (R Z5524 u29 29) u45 45),Z2041,Z2041⟩,⟨Z3433,(R u61 Z6279 61),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z6808 u28 28),(R u65 Z28 65)⟩,⟨(R u71 Z733 71),Z4530,(R Z7646 u28 28),(R u71 Z733 71)⟩,⟨Z1553,(R Z5047 u53 53),Z1553,Z1553⟩,⟨(R Z2426 u63 63),Z5640,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z269,Z3982,(R Z6996 u28 28),Z269⟩,⟨(R u84 Z901 84),Z4699,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u42 Z1729 42),Z5305,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5748 u53 53),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4206,(R Z7178 u28 28),(R u65 Z422 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4835,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1921,Z5403,Z1921,Z1921⟩,⟨(R u116 Z3105 116),(R Z5856 u63 63),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z577,(R Z4374 u29 29),Z7407,Z577⟩,⟨(R u121 Z1277 121),Z4949,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2079,(R (R (R Z5552 u29 29) u107 107) u112 112),Z2079,Z2079⟩,⟨Z3471,(R u61 (R Z6455 u28 28) 61),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z6853,(R u1 Z44 1)⟩,⟨Z774,(R Z4602 u107 107),Z7714,Z774⟩,⟨Z1590,(R Z5207 u63 63),Z1590,Z1590⟩,⟨(R Z2479 u64 64),Z5661,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4030,Z7050,(R u7 Z309 7)⟩,⟨(R Z942 u20 20),Z4734,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1779,(R (R Z5336 u29 29) u53 53),Z1779,Z1779⟩,⟨Z2854,(R (R Z5800 u107 107) u112 112),Z2854,Z2854⟩⟩,⟨⟨(R u42 Z460 42),(R Z4258 u29 29),(R Z7228 u28 28),(R u42 Z460 42)⟩,⟨(R u7 Z1139 7),Z4857,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R (R Z5427 u29 29) u53 53),Z1957,Z1957⟩,⟨Z3321,(R u61 Z5963 61),Z3321,Z3321⟩⟩,⟨⟨Z597,(R (R Z4408 u29 29) u53 53),(R Z7452 u28 28),Z597⟩,⟨Z1358,(R (R Z4978 u29 29) u63 63),Z1358,Z1358⟩,⟨(R (R Z2210 u41 41) u59 59),(R (R Z5570 u29 29) u112 112),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3530,(R u61 Z6611 61),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,Z6896,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z807 u112 112),(R Z4631 u45 45),(R Z7749 u28 28),(R Z807 u112 112)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5243 u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R Z5691 u112 112),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4071,Z7102,(R u71 Z331 71)⟩,⟨(R u84 Z1008 84),(R Z4780 u53 53),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1823,(R Z5359 u53 53),Z1823,Z1823⟩,⟨Z2876,(R (R Z5816 u63 63) u107 107),Z2876,Z2876⟩⟩,⟨⟨Z499,Z4291,Z7265,Z499⟩,⟨Z1186,(R (R Z4885 u53 53) u112 112),Z1186,Z1186⟩,⟨(R u7 Z1996 7),(R (R Z5490 u53 53) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3375,(R u61 Z6083 61),Z3375,Z3375⟩⟩,⟨⟨Z651,Z4446,Z7515,Z651⟩,⟨Z1391,Z5000,Z1391,Z1391⟩,⟨(R u42 Z2255 42),Z5587,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3579,Z6733,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,Z6760,(R u1 Z15 1)⟩,⟨(R u110 Z696 110),Z4494,Z7602,(R u110 Z696 110)⟩,⟨Z1439,(R Z5034 u45 45),Z1439,Z1439⟩,⟨Z2334,(R (R Z5625 u45 45) u112 112),Z2334,Z2334⟩⟩,⟨⟨Z194,Z3911,Z6955,Z194⟩,⟨Z883,(R (R Z4672 u63 63) u112 112),Z7814,Z883⟩,⟨(R u65 Z1698 65),(R Z5286 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5730 u45 45),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4111,Z7147,(R u71 Z367 71)⟩,⟨Z1064,(R (R Z4819 u29 29) u112 112),Z1064,Z1064⟩,⟨(R (R Z1896 u45 45) u53 53),(R (R Z5390 u45 45) u112 112),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨(R u121 Z3045 121),(R (R Z5839 u53 53) u112 112),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z553,(R Z4338 u45 45),(R Z7356 u28 28),Z553⟩,⟨Z1224,Z4932,Z1224,Z1224⟩,⟨Z2049,(R (R Z5528 u29 29) u53 53),Z2049,Z2049⟩,⟨Z3443,(R u61 Z6323 61),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R Z6829 u28 28),(R u65 Z32 65)⟩,⟨(R u71 Z742 71),(R Z4538 u53 53),Z7668,(R u71 Z742 71)⟩,⟨(R (R Z1576 u29 29) u63 63),(R (R Z5053 u53 53) u63 63),(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨(R (R Z2448 u107 107) u112 112),Z5645,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩⟩,⟨⟨Z287,(R Z3995 u29 29),Z7017,Z287⟩,⟨(R u84 Z905 84),(R Z4706 u63 63),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1750,(R Z5313 u29 29),Z1750,Z1750⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5752 u63 63),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4222 u45 45),Z7191,(R u65 Z430 65)⟩,⟨Z1103,(R Z4840 u107 107),Z1103,Z1103⟩,⟨Z1931,(R Z5407 u63 63),Z1931,Z1931⟩,⟨Z3254,Z5860,Z3254,Z3254⟩⟩,⟨⟨Z584,(R Z4379 u29 29),Z7419,Z584⟩,⟨Z1288,Z4954,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R (R Z5556 u29 29) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3498,(R u61 Z6515 61),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,Z6864,(R u65 Z64 65)⟩,⟨Z779,(R Z4610 u107 107),(R Z7733 u28 28),Z779⟩,⟨Z1595,(R Z5221 u63 63),Z1595,Z1595⟩,⟨(R u121 Z2541 121),(R Z5677 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4042,Z7075,(R u71 Z318 71)⟩,⟨(R u84 Z950 84),(R Z4744 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1791,Z5341,Z1791,Z1791⟩,⟨Z2860,(R Z5804 u107 107),Z2860,Z2860⟩⟩,⟨⟨Z477,Z4263,Z7244,Z477⟩,⟨(R u7 Z1148 7),(R Z4870 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u110 Z1965 110),(R Z5439 u53 53),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3333,(R u61 (R Z5991 u28 28) 61),Z3333,Z3333⟩⟩,⟨⟨(R (R Z624 u29 29) u45 45),(R Z4414 u29 29),Z7471,(R (R Z624 u29 29) u45 45)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z4985,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R u42 Z2243 42),(R Z5574 u29 29),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3546,(R u61 Z6651 61),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3831,(R Z6907 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z814 1),(R Z4642 u45 45),(R Z7754 u28 28),(R u1 Z814 1)⟩,⟨Z1638,(R Z5254 u53 53),Z1638,Z1638⟩,⟨Z2632,(R Z5697 u63 63),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z4078,(R Z7118 u28 28),(R u7 Z335 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4787,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1831,(R Z5364 u107 107),Z1831,Z1831⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5821 u45 45) u112 112),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z514,(R Z4299 u53 53),Z7274,Z514⟩,⟨Z1202,(R Z4890 u53 53),Z1202,Z1202⟩,⟨(R u71 Z2012 71),(R Z5504 u53 53),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3385,(R u61 Z6151 61),Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4454 u53 53),(R Z7526 u28 28),Z657⟩,⟨(R u84 Z1422 84),(R Z5008 u53 53),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2259,Z5592,Z2259,Z2259⟩,⟨Z3611,(R Z6738 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R Z6783 u28 28),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),Z4506,Z7613,(R u7 Z713 7)⟩,⟨Z1485,(R Z5039 u112 112),Z1485,Z1485⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5630 u45 45),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3939 u107 107),(R Z6982 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z888 u20 20),(R Z4679 u53 53),Z7829,(R Z888 u20 20)⟩,⟨(R u65 Z1704 65),(R Z5290 u45 45),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2704 116),(R Z5736 u112 112),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z386,(R Z4118 u63 63),Z7153,Z386⟩,⟨Z1073,(R (R Z4825 u29 29) u63 63),Z1073,Z1073⟩,⟨Z1902,(R Z5394 u45 45),Z1902,Z1902⟩,⟨(R u121 Z3057 121),(R Z5845 u112 112),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z564,Z4351,(R Z7361 u28 28),Z564⟩,⟨Z1228,Z4940,Z1228,Z1228⟩,⟨Z2057,(R (R Z5533 u29 29) u107 107),Z2057,Z2057⟩,⟨Z3449,(R u61 Z6371 61),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R Z6840 u28 28),(R u1 Z36 1)⟩,⟨(R u71 Z749 71),Z4547,(R Z7690 u28 28),(R u71 Z749 71)⟩,⟨Z1581,Z5196,Z1581,Z1581⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R Z5649 u53 53) u63 63),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩⟩,⟨⟨Z293,Z4006,Z7038,Z293⟩,⟨Z909,(R Z4715 u53 53),Z909,Z909⟩,⟨Z1761,(R Z5323 u53 53),Z1761,Z1761⟩,⟨(R Z2771 u125 125),(R (R (R Z5792 u45 45) u53 53) u107 107),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u42 Z444 42),Z4231,Z7197,(R u42 Z444 42)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z4845 u53 53),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R Z1947 u54 54),(R Z5413 u53 53),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z3258 u125 125) u128 128),Z5866,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z589,(R (R Z4391 u29 29) u45 45),Z7440,Z589⟩,⟨Z1317,(R Z4962 u53 53),Z1317,Z1317⟩,⟨(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R Z5560 u29 29) u45 45),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58)⟩,⟨Z3505,(R u61 (R Z6543 u28 28) 61),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,Z6874,(R u65 Z68 65)⟩,⟨Z787,(R (R Z4618 u63 63) u107 107),(R Z7740 u28 28),Z787⟩,⟨Z1601,(R (R Z5228 u29 29) u112 112),Z1601,Z1601⟩,⟨(R u121 Z2548 121),(R Z5681 u45 45),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4055,Z7082,(R u71 Z322 71)⟩,⟨(R u84 Z998 84),Z4748,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1814,(R Z5348 u53 53),Z1814,Z1814⟩,⟨Z2865,(R Z5808 u107 107),Z2865,Z2865⟩⟩,⟨⟨Z487,Z4272,(R Z7251 u28 28),Z487⟩,⟨(R u71 Z1165 71),(R (R Z4875 u63 63) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),(R Z5460 u53 53),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3351,(R u61 Z6015 61),Z3351,Z3351⟩⟩,⟨⟨Z635,(R (R Z4418 u29 29) u63 63),Z7482,Z635⟩,⟨Z1374,(R Z4990 u63 63),Z1374,Z1374⟩,⟨Z2247,(R Z5579 u29 29),Z2247,Z2247⟩,⟨Z3563,(R u61 Z6679 61),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3859,Z6917,(R Z162 u20 20)⟩,⟨(R u65 Z847 65),(R (R Z4646 u45 45) u63 63),(R Z7760 u28 28),(R u65 Z847 65)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5260 u45 45),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2640 116),(R (R Z5704 u53 53) u63 63),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4090 u45 45),Z7124,(R u7 Z339 7)⟩,⟨(R u84 Z1017 84),(R Z4792 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1844 u52 52),(R Z5369 u53 53),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2910 116),(R Z5825 u45 45),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z522,Z4304,Z7289,Z522⟩,⟨(R Z1208 u20 20),Z4896,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2019 71),(R (R Z5513 u29 29) u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3412,(R u61 (R Z6195 u28 28) 61),Z3412,Z3412⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4463,Z7547,(R (R Z676 u30 30) u46 46)⟩,⟨Z1426,(R (R Z5021 u45 45) u107 107),Z1426,Z1426⟩,⟨Z2288,(R Z5597 u63 63),Z2288,Z2288⟩,⟨Z3617,Z6742,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,(R Z6796 u28 28),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),(R Z4519 u107 107),(R Z7633 u28 28),(R u7 Z720 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5043 u53 53),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2401,(R Z5636 u112 112),Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3967,(R Z6992 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z894 84),Z4687,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u42 Z1720 42),(R Z5296 u112 112),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z5741,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4199 u29 29),Z7163,(R u1 Z398 1)⟩,⟨Z1077,(R Z4830 u45 45),Z1077,Z1077⟩,⟨Z1909,(R (R Z5399 u53 53) u112 112),Z1909,Z1909⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z5850 u112 112),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z573,(R Z4366 u63 63),Z7378,Z573⟩,⟨(R u121 Z1270 121),(R Z4945 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,(R (R Z5538 u29 29) u53 53),Z2072,Z2072⟩,⟨Z3456,(R u61 Z6407 61),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z6844 u28 28),(R u1 Z40 1)⟩,⟨Z764,(R (R Z4594 u107 107) u112 112),Z7698,Z764⟩,⟨Z1585,(R Z5201 u112 112),Z1585,Z1585⟩,⟨Z2472,(R Z5655 u45 45),Z2472,Z2472⟩⟩,⟨⟨Z297,(R Z4019 u45 45),Z7044,Z297⟩,⟨Z935,Z4723,Z935,Z935⟩,⟨Z1765,(R (R Z5331 u29 29) u107 107),Z1765,Z1765⟩,⟨(R Z2850 u63 63),(R (R Z5796 u107 107) u112 112),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u42 Z453 42),Z4247,Z7208,(R u42 Z453 42)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4852 u112 112),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1951,(R Z5419 u29 29),Z1951,Z1951⟩,⟨(R Z3263 u125 125),(R (R Z5871 u53 53) u63 63),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z593,(R Z4399 u29 29),(R Z7447 u28 28),Z593⟩,⟨(R Z1338 u122 122),(R (R Z4972 u29 29) u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2194,(R (R (R Z5565 u29 29) u45 45) u63 63),Z2194,Z2194⟩,⟨Z3521,(R u61 (R Z6559 u28 28) 61),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R Z6891 u28 28),Z88⟩,⟨Z798,(R Z4625 u45 45),(R Z7744 u28 28),Z798⟩,⟨Z1605,(R Z5233 u29 29),Z1605,Z1605⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R Z5686 u45 45) u63 63),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4066 u29 29),Z7091,(R u71 Z327 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4772,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1818,(R Z5354 u107 107),Z1818,Z1818⟩,⟨Z2872,(R (R Z5812 u53 53) u107 107),Z2872,Z2872⟩⟩,⟨⟨(R Z491 u106 106),(R Z4282 u45 45),(R Z7256 u28 28),(R Z491 u106 106)⟩,⟨(R u71 Z1172 71),(R Z4881 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),(R (R Z5481 u45 45) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3357,(R u61 Z6047 61),Z3357,Z3357⟩⟩,⟨⟨Z646,Z4426,(R Z7502 u28 28),Z646⟩,⟨Z1386,(R Z4995 u112 112),Z1386,Z1386⟩,⟨Z2251,(R (R (R Z5583 u29 29) u53 53) u63 63),Z2251,Z2251⟩,⟨Z3569,Z6716,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3863,Z6925,(R Z166 u20 20)⟩,⟨(R u65 Z854 65),(R Z4654 u112 112),Z7769,(R u65 Z854 65)⟩,⟨Z1659,(R Z5267 u63 63),Z1659,Z1659⟩,⟨(R u116 Z2647 116),(R (R Z5718 u107 107) u112 112),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4098,(R Z7132 u28 28),(R u7 Z343 7)⟩,⟨(R (R Z1048 u29 29) u53 53),Z4797,(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1857,(R (R Z5382 u45 45) u107 107),Z1857,Z1857⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z5831 u45 45) u63 63),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4311 u63 63),Z7302,(R Z543 u107 107)⟩,⟨(R u84 Z1213 84),Z4901,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,(R Z5519 u29 29),Z2030,Z2030⟩,⟨Z3424,(R u61 Z6219 61),Z3424,Z3424⟩⟩,⟨⟨Z680,(R Z4478 u107 107),(R Z7588 u28 28),Z680⟩,⟨(R u84 Z1431 84),(R Z5026 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2292 u106 106) u107 107),Z5606,(R (R Z2292 u106 106) u107 107),(R (R Z2292 u106 106) u107 107)⟩,⟨Z3642,Z6747,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,Z6755,(R u1 Z7 1)⟩,⟨Z689,(R Z4486 u112 112),(R Z7593 u28 28),Z689⟩,⟨Z1436,(R Z5031 u45 45),Z1436,Z1436⟩,⟨(R u110 Z2326 110),(R (R Z5621 u53 53) u107 107),(R u110 Z2326 110),(R u110 Z2326 110)⟩⟩,⟨⟨(R u84 Z186 84),Z3881,Z6942,(R u84 Z186 84)⟩,⟨Z871,(R Z4667 u112 112),Z7798,Z871⟩,⟨(R u65 Z1692 65),(R Z5283 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2694 116),(R Z5726 u45 45),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4107 u53 53),Z7141,(R u71 Z364 71)⟩,⟨Z1056,(R Z4815 u29 29),Z1056,Z1056⟩,⟨Z1866,(R Z5387 u107 107),Z1866,Z1866⟩,⟨(R u121 Z2962 121),(R (R Z5836 u45 45) u63 63),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,Z4322,(R Z7343 u28 28),Z548⟩,⟨(R u84 Z1221 84),(R Z4929 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2042,(R (R Z5525 u29 29) u112 112),Z2042,Z2042⟩,⟨Z3437,(R u61 Z6299 61),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z6811,(R u65 Z29 65)⟩,⟨(R u71 Z736 71),Z4531,(R Z7647 u28 28),(R u71 Z736 71)⟩,⟨Z1558,Z5049,Z1558,Z1558⟩,⟨(R (R Z2427 u45 45) u63 63),Z5641,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩⟩,⟨⟨Z270,Z3986,(R Z6997 u28 28),Z270⟩,⟨(R u84 Z902 84),Z4702,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u42 Z1732 42),(R Z5308 u53 53),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u116 Z2713 116),(R (R Z5749 u53 53) u63 63),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4210,Z7181,(R u65 Z424 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4836,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1924,(R Z5404 u53 53),Z1924,Z1924⟩,⟨(R u116 Z3106 116),(R Z5857 u53 53),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z578,(R Z4375 u29 29),(R Z7413 u28 28),Z578⟩,⟨(R u121 Z1279 121),Z4950,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u112 112),(R (R Z5553 u29 29) u107 107),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3472,(R u61 (R Z6495 u28 28) 61),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,Z6856,(R u1 Z45 1)⟩,⟨Z775,(R Z4603 u107 107),Z7723,Z775⟩,⟨Z1591,Z5209,Z1591,Z1591⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5662 u63 63),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4031,(R Z7058 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z944 84),(R Z4737 u29 29),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1782,(R Z5337 u29 29),Z1782,Z1782⟩,⟨Z2855,(R (R (R Z5801 u63 63) u107 107) u112 112),Z2855,Z2855⟩⟩,⟨⟨Z461,(R Z4259 u29 29),(R Z7238 u28 28),Z461⟩,⟨(R u7 Z1141 7),(R Z4858 u63 63),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u110 Z1959 110),(R Z5429 u29 29),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3325,(R u61 Z5967 61),Z3325,Z3325⟩⟩,⟨⟨Z598,(R Z4410 u29 29),Z7464,Z598⟩,⟨(R (R Z1362 u25 25) u28 28),Z4979,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R (R Z5571 u29 29) u63 63) u112 112),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3531,(R u61 Z6615 61),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,Z6901,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z808 u112 112),(R (R Z4635 u45 45) u53 53),(R Z7750 u28 28),(R Z808 u112 112)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5245,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R (R Z5692 u63 63) u112 112),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4074,Z7103,(R u71 Z332 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4781,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1825,Z5360,Z1825,Z1825⟩,⟨Z2877,(R (R Z5817 u45 45) u112 112),Z2877,Z2877⟩⟩,⟨⟨Z503,Z4294,Z7268,Z503⟩,⟨Z1191,(R Z4886 u112 112),Z1191,Z1191⟩,⟨(R u7 Z1997 7),(R Z5492 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3378,(R u61 Z6087 61),Z3378,Z3378⟩⟩,⟨⟨Z652,Z4447,Z7518,Z652⟩,⟨Z1392,(R Z5001 u63 63),Z1392,Z1392⟩,⟨(R u42 Z2256 42),(R Z5589 u107 107),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3606,Z6734,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,Z6761,(R u1 Z16 1)⟩,⟨(R Z699 u94 94),Z4495,Z7605,(R Z699 u94 94)⟩,⟨(R u84 Z1440 84),(R (R Z5035 u45 45) u63 63),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,(R Z5626 u45 45),Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3915,Z6964,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z885 u20 20),Z4674,Z7823,(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5287 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5731 u45 45) u63 63),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4114,Z7148,(R u71 Z368 71)⟩,⟨Z1067,(R Z4820 u29 29),Z1067,Z1067⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z5391 u45 45),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R u121 Z3046 121),(R Z5840 u112 112),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z555,(R Z4342 u112 112),(R Z7357 u28 28),Z555⟩,⟨(R u84 Z1225 84),(R Z4933 u53 53),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2050,(R Z5529 u29 29),Z2050,Z2050⟩,⟨Z3445,(R u61 Z6331 61),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,Z6832,(R u65 Z33 65)⟩,⟨(R u71 Z745 71),(R Z4539 u53 53),Z7669,(R u71 Z745 71)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5054,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z5646 u63 63),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨Z289,(R Z3996 u29 29),Z7018,Z289⟩,⟨(R u84 Z906 84),(R Z4707 u63 63),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1757,Z5315,Z1757,Z1757⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R (R Z5789 u45 45) u107 107) u112 112),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4223 u45 45),(R Z7192 u28 28),(R u65 Z431 65)⟩,⟨Z1105,(R Z4841 u45 45),Z1105,Z1105⟩,⟨Z1937,(R Z5408 u53 53),Z1937,Z1937⟩,⟨Z3255,(R Z5861 u63 63),Z3255,Z3255⟩⟩,⟨⟨Z585,(R (R Z4386 u29 29) u107 107),Z7420,Z585⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z4958 u45 45),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R (R Z5557 u29 29) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3500,(R u61 Z6519 61),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,Z6865,(R u65 Z65 65)⟩,⟨Z780,(R Z4614 u107 107),(R Z7734 u28 28),Z780⟩,⟨Z1597,(R Z5224 u29 29),Z1597,Z1597⟩,⟨(R u121 Z2542 121),(R Z5678 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4044,Z7077,(R u71 Z319 71)⟩,⟨(R u84 Z952 84),Z4745,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1792,(R Z5344 u45 45),Z1792,Z1792⟩,⟨Z2862,(R Z5805 u107 107),Z2862,Z2862⟩⟩,⟨⟨Z478,Z4266,(R Z7248 u28 28),Z478⟩,⟨(R u7 Z1149 7),(R (R Z4872 u53 53) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u110 Z1968 110),(R Z5445 u107 107),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3335,(R u61 Z6003 61),Z3335,Z3335⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4415 u29 29),Z7474,(R (R Z625 u29 29) u45 45)⟩,⟨(R (R Z1367 u25 25) u59 59),(R Z4987 u53 53),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨(R u42 Z2244 42),(R Z5575 u29 29),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3547,(R u61 Z6659 61),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3832,Z6910,Z141⟩,⟨(R u1 Z823 1),(R Z4643 u45 45),(R Z7755 u28 28),(R u1 Z823 1)⟩,⟨Z1640,Z5255,Z1640,Z1640⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z5700,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z336 7),Z4079,Z7120,(R u7 Z336 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4788,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1833,(R Z5365 u45 45),Z1833,Z1833⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z5822 u45 45) u63 63) u112 112),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z515,(R Z4300 u53 53),Z7275,Z515⟩,⟨(R Z1203 u20 20),Z4891,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2013 71),(R Z5509 u29 29),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3386,(R u61 Z6155 61),Z3386,Z3386⟩⟩,⟨⟨Z663,(R Z4455 u53 53),(R Z7527 u28 28),Z663⟩,⟨Z1423,Z5009,Z1423,Z1423⟩,⟨Z2260,(R Z5594 u53 53),Z2260,Z2260⟩,⟨Z3613,Z6739,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,Z6786,(R u65 Z20 65)⟩,⟨(R u7 Z714 7),Z4507,Z7614,(R u7 Z714 7)⟩,⟨Z1487,(R Z5040 u112 112),Z1487,Z1487⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z5631 u45 45) u63 63),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3943 u45 45),Z6985,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z890 u20 20),Z4682,Z7843,(R Z890 u20 20)⟩,⟨Z1706,(R (R Z5291 u45 45) u63 63),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z5737 u63 63) u112 112),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z387,(R Z4119 u63 63),Z7154,Z387⟩,⟨Z1074,Z4826,Z1074,Z1074⟩,⟨Z1903,(R Z5395 u45 45),Z1903,Z1903⟩,⟨(R u121 Z3059 121),(R (R Z5846 u63 63) u112 112),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4358,Z7370,(R Z569 u28 28)⟩,⟨Z1232,Z4941,Z1232,Z1232⟩,⟨Z2059,(R (R Z5534 u29 29) u45 45),Z2059,Z2059⟩,⟨Z3452,(R u61 Z6375 61),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,(R Z6841 u28 28),(R u1 Z37 1)⟩,⟨(R u71 Z751 71),Z4548,(R Z7692 u28 28),(R u71 Z751 71)⟩,⟨Z1582,Z5197,Z1582,Z1582⟩,⟨Z2459,Z5650,Z2459,Z2459⟩⟩,⟨⟨Z294,(R Z4014 u107 107),Z7039,Z294⟩,⟨Z915,(R Z4716 u53 53),Z915,Z915⟩,⟨(R Z1762 u106 106),Z5325,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2825,(R (R Z5793 u45 45) u107 107),Z2825,Z2825⟩⟩,⟨⟨(R u42 Z447 42),(R Z4239 u53 53),Z7198,(R u42 Z447 42)⟩,⟨(R Z1125 u118 118),Z4846,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5414 u53 53) u63 63),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z5867 u63 63),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z590,(R (R Z4392 u29 29) u45 45),Z7441,Z590⟩,⟨Z1322,(R Z4967 u29 29),Z1322,Z1322⟩,⟨(R (R u42 (R Z2160 u41 41) 42) u58 58),(R (R (R Z5562 u29 29) u45 45) u53 53),(R (R u42 (R Z2160 u41 41) 42) u58 58),(R (R u42 (R Z2160 u41 41) 42) u58 58)⟩,⟨Z3506,(R u61 (R Z6547 u28 28) 61),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,Z6875,(R u65 Z69 65)⟩,⟨Z790,(R (R Z4621 u45 45) u112 112),(R Z7741 u28 28),Z790⟩,⟨Z1602,(R Z5229 u29 29),Z1602,Z1602⟩,⟨(R u121 Z2550 121),(R (R Z5683 u45 45) u53 53),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4058,Z7084,(R u71 Z324 71)⟩,⟨(R u84 Z999 84),Z4749,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1815 u107 107),Z5350,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2866,(R Z5809 u107 107),Z2866,Z2866⟩⟩,⟨⟨(R Z488 u106 106),(R Z4278 u107 107),(R Z7252 u28 28),(R Z488 u106 106)⟩,⟨(R u71 Z1167 71),(R (R Z4876 u45 45) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z5462,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3352,(R u61 Z6019 61),Z3352,Z3352⟩⟩,⟨⟨Z637,(R (R Z4419 u29 29) u63 63),Z7485,Z637⟩,⟨Z1379,Z4991,Z1379,Z1379⟩,⟨Z2248,(R (R Z5580 u29 29) u63 63),Z2248,Z2248⟩,⟨Z3564,(R u61 Z6691 61),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z163,Z3860,Z6919,Z163⟩,⟨(R u65 Z849 65),(R (R Z4647 u45 45) u63 63),(R Z7762 u28 28),(R u65 Z849 65)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5261 u112 112),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2644 116),Z5705,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4091 u45 45),(R Z7129 u28 28),(R u7 Z340 7)⟩,⟨Z1023,Z4793,Z1023,Z1023⟩,⟨(R u116 Z1847 116),Z5370,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2911 116),(R Z5826 u45 45),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z525,Z4306,(R Z7297 u28 28),Z525⟩,⟨(R u84 Z1209 84),(R Z4898 u53 53),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),(R (R Z5514 u29 29) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3413,(R u61 Z6199 61),Z3413,Z3413⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4466 u63 63),Z7548,(R (R Z677 u30 30) u46 46)⟩,⟨Z1427,(R (R Z5022 u107 107) u112 112),Z1427,Z1427⟩,⟨(R (R (R Z2289 u106 106) u107 107) u112 112),(R Z5600 u45 45),(R (R (R Z2289 u106 106) u107 107) u112 112),(R (R (R Z2289 u106 106) u107 107) u112 112)⟩,⟨Z3618,Z6743,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,Z6798,(R u65 Z25 65)⟩,⟨(R u7 Z722 7),(R Z4523 u45 45),Z7636,(R u7 Z722 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5044,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2406,(R (R Z5637 u63 63) u112 112),Z2406,Z2406⟩⟩,⟨⟨Z247,(R Z3971 u63 63),(R Z6993 u28 28),Z247⟩,⟨Z895,Z4688,Z895,Z895⟩,⟨(R u42 Z1723 42),(R (R Z5297 u63 63) u112 112),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u116 Z2709 116),(R Z5742 u63 63),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4200 u29 29),Z7164,(R u65 Z415 65)⟩,⟨Z1079,(R Z4831 u112 112),Z1079,Z1079⟩,⟨Z1911,(R Z5400 u112 112),Z1911,Z1911⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z5852 u63 63) u112 112),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z574,(R Z4370 u29 29),Z7379,Z574⟩,⟨(R u121 Z1271 121),Z4946,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2075,(R Z5539 u29 29),Z2075,Z2075⟩,⟨Z3458,(R u61 (R Z6411 u28 28) 61),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,(R Z6845 u28 28),(R u1 Z41 1)⟩,⟨Z768,(R (R Z4595 u107 107) u112 112),Z7705,Z768⟩,⟨Z1586,Z5202,Z1586,Z1586⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5656 u112 112),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z298,(R Z4022 u112 112),Z7046,Z298⟩,⟨(R Z938 u20 20),Z4724,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,(R (R Z5332 u29 29) u45 45),Z1770,Z1770⟩,⟨(R (R Z2851 u53 53) u63 63),(R (R Z5797 u107 107) u112 112),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u42 Z456 42),Z4248,Z7211,(R u42 Z456 42)⟩,⟨(R u7 Z1132 7),Z4853,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u110 Z1952 110),(R Z5420 u29 29),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z3317,(R Z5872 u63 63),Z3317,Z3317⟩⟩,⟨⟨Z594,(R Z4403 u29 29),(R Z7448 u28 28),Z594⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z4973 u29 29),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2196,(R (R Z5566 u29 29) u112 112),Z2196,Z2196⟩,⟨Z3522,(R u61 (R Z6567 u28 28) 61),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,Z6893,(R u7 (R u1 Z89 1) 7)⟩,⟨Z801,(R Z4627 u45 45),(R Z7745 u28 28),Z801⟩,⟨Z1606,(R (R Z5234 u29 29) u63 63),Z1606,Z1606⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R Z5687 u112 112),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4067 u29 29),(R Z7097 u28 28),(R u71 Z328 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4773,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1819,(R Z5355 u45 45),Z1819,Z1819⟩,⟨Z2873,(R (R (R Z5813 u53 53) u63 63) u107 107),Z2873,Z2873⟩⟩,⟨⟨(R Z492 u106 106),(R Z4283 u45 45),Z7258,(R Z492 u106 106)⟩,⟨(R u71 Z1174 71),(R (R Z4882 u45 45) u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),(R Z5482 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3359,(R u61 Z6059 61),Z3359,Z3359⟩⟩,⟨⟨Z647,(R Z4434 u107 107),Z7505,Z647⟩,⟨Z1388,Z4996,Z1388,Z1388⟩,⟨Z2252,(R Z5584 u29 29),Z2252,Z2252⟩,⟨Z3570,(R Z6721 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3864,Z6933,(R u84 Z179 84)⟩,⟨(R u65 Z856 65),(R Z4655 u112 112),Z7772,(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),(R (R Z5277 u45 45) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2649 116),(R (R Z5721 u53 53) u107 107),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4099,(R Z7133 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z4798 u63 63),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u116 Z1858 116),(R (R Z5383 u107 107) u112 112),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2955 121),(R (R Z5832 u45 45) u53 53),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4314 u29 29),(R Z7310 u28 28),(R Z544 u107 107)⟩,⟨(R u84 Z1215 84),(R Z4902 u63 63),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2031,(R (R Z5520 u29 29) u63 63),Z2031,Z2031⟩,⟨Z3425,(R u61 Z6231 61),Z3425,Z3425⟩⟩,⟨⟨(R u110 Z682 110),(R Z4481 u45 45),(R Z7589 u28 28),(R u110 Z682 110)⟩,⟨Z1432,(R Z5027 u107 107),Z1432,Z1432⟩,⟨(R (R Z2293 u107 107) u112 112),(R (R Z5617 u45 45) u107 107),(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3644,Z6749,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3653,Z6757,(R u1 Z12 1)⟩,⟨(R u110 Z691 110),(R Z4487 u112 112),(R Z7594 u28 28),(R u110 Z691 110)⟩,⟨(R u84 Z1437 84),(R (R Z5032 u45 45) u53 53),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u110 Z2330 110),(R Z5623 u107 107),(R u110 Z2330 110),(R u110 Z2330 110)⟩⟩,⟨⟨(R u84 Z187 84),Z3895,Z6945,(R u84 Z187 84)⟩,⟨Z873,(R Z4668 u112 112),Z7799,Z873⟩,⟨(R u65 Z1694 65),(R (R Z5284 u63 63) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2695 116),(R (R Z5728 u45 45) u53 53),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4108 u53 53),Z7145,(R u71 Z365 71)⟩,⟨Z1058,(R (R Z4817 u29 29) u107 107),Z1058,Z1058⟩,⟨Z1871,(R Z5388 u107 107),Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R (R Z5837 u45 45) u63 63),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z550,Z4326,Z7346,Z550⟩,⟨Z1222,(R Z4930 u112 112),Z1222,Z1222⟩,⟨Z2044,(R Z5526 u29 29),Z2044,Z2044⟩,⟨Z3439,(R u61 Z6307 61),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,Z6814,(R u65 Z30 65)⟩,⟨(R u71 Z739 71),Z4532,(R Z7648 u28 28),(R u71 Z739 71)⟩,⟨Z1559,(R Z5051 u53 53),Z1559,Z1559⟩,⟨Z2441,(R Z5642 u63 63),Z2441,Z2441⟩⟩,⟨⟨Z272,Z3990,Z7009,Z272⟩,⟨(R u84 Z903 84),Z4703,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1739,Z5310,Z1739,Z1739⟩,⟨Z2758,Z5750,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z427 65),Z4211,Z7188,(R u65 Z427 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4837 u63 63),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1925,Z5405,Z1925,Z1925⟩,⟨(R u116 Z3117 116),(R Z5858 u53 53),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z579,(R Z4376 u29 29),Z7416,Z579⟩,⟨(R u121 Z1280 121),(R Z4951 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u112 112),(R (R Z5554 u29 29) u107 107),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3489,(R u61 Z6503 61),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,Z6858,(R u65 Z62 65)⟩,⟨Z777,(R Z4604 u107 107),Z7724,Z777⟩,⟨Z1592,(R Z5214 u45 45),Z1592,Z1592⟩,⟨(R u121 Z2535 121),(R (R Z5673 u107 107) u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4034 u53 53),Z7062,(R u7 Z315 7)⟩,⟨(R u84 Z945 84),Z4738,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1787,(R Z5338 u29 29),Z1787,Z1787⟩,⟨Z2856,(R Z5802 u107 107),Z2856,Z2856⟩⟩,⟨⟨Z469,(R Z4260 u29 29),Z7241,Z469⟩,⟨(R u7 Z1143 7),(R (R Z4868 u45 45) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u110 Z1961 110),Z5431,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z3326,(R u61 Z5971 61),Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z4411 u29 29),Z7469,Z599⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z4980,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z5572 u29 29),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3534,(R u61 Z6635 61),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,Z6902,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z809 u112 112),(R Z4639 u45 45),(R Z7751 u28 28),(R Z809 u112 112)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5247,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5694 u53 53),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4075,Z7106,(R u71 Z333 71)⟩,⟨(R u84 Z1010 84),Z4782,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1827,Z5361,Z1827,Z1827⟩,⟨Z2878,(R (R (R Z5819 u45 45) u53 53) u112 112),Z2878,Z2878⟩⟩,⟨⟨Z509,Z4295,Z7272,Z509⟩,⟨Z1197,(R Z4887 u112 112),Z1197,Z1197⟩,⟨(R u71 Z2007 71),(R Z5495 u53 53),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3382,(R u61 (R Z6131 u28 28) 61),Z3382,Z3382⟩⟩,⟨⟨Z653,Z4450,(R Z7522 u28 28),Z653⟩,⟨Z1393,(R Z5005 u112 112),Z1393,Z1393⟩,⟨(R u42 Z2257 42),(R Z5590 u45 45),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3609,Z6735,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R Z6769 u28 28),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),(R Z4498 u53 53),Z7608,(R u7 Z707 7)⟩,⟨Z1443,(R Z5036 u112 112),Z1443,Z1443⟩,⟨Z2339,(R (R Z5628 u45 45) u53 53),Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3923,(R Z6972 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z886 u20 20),Z4675,Z7824,(R Z886 u20 20)⟩,⟨(R u65 Z1701 65),(R (R Z5288 u45 45) u53 53),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z5732 u112 112),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4115,Z7151,(R u71 Z369 71)⟩,⟨Z1070,(R (R Z4822 u29 29) u53 53),Z1070,Z1070⟩,⟨Z1898,(R Z5392 u45 45),Z1898,Z1898⟩,⟨(R u121 Z3048 121),(R Z5841 u112 112),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z557,Z4346,(R Z7358 u28 28),Z557⟩,⟨(R u84 Z1226 84),Z4935,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2052,(R Z5530 u29 29),Z2052,Z2052⟩,⟨Z3446,(R u61 Z6335 61),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z6835,(R u65 Z34 65)⟩,⟨(R u71 Z746 71),Z4542,Z7682,(R u71 Z746 71)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z5055 u63 63),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z5647 u53 53),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩⟩,⟨⟨Z290,Z3998,Z7024,Z290⟩,⟨Z907,(R Z4711 u53 53),Z907,Z907⟩,⟨(R Z1759 u106 106),(R Z5319 u45 45),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z5790 u45 45) u107 107),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z436,(R Z4227 u112 112),Z7195,Z436⟩,⟨Z1108,(R Z4842 u112 112),Z1108,Z1108⟩,⟨(R (R Z1945 u46 46) u54 54),Z5410,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3256,(R Z5862 u63 63),Z3256,Z3256⟩⟩,⟨⟨Z587,(R (R Z4387 u29 29) u107 107),(R Z7434 u28 28),Z587⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z4959 u112 112),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R (R Z5558 u29 29) u63 63) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3501,(R u61 (R Z6535 u28 28) 61),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z6866,(R u65 Z66 65)⟩,⟨Z784,(R Z4615 u107 107),(R Z7735 u28 28),Z784⟩,⟨Z1598,(R (R Z5226 u29 29) u107 107),Z1598,Z1598⟩,⟨(R u121 Z2544 121),(R (R Z5679 u63 63) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4046 u63 63),Z7078,(R u71 Z320 71)⟩,⟨Z969,Z4746,Z969,Z969⟩,⟨Z1794,(R Z5345 u112 112),Z1794,Z1794⟩,⟨Z2863,(R (R Z5806 u63 63) u107 107),Z2863,Z2863⟩⟩,⟨⟨Z480,Z4270,(R Z7249 u28 28),Z480⟩,⟨(R u71 Z1158 71),(R Z4873 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1973 u118 118),(R Z5450 u53 53),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3337,(R u61 Z6007 61),Z3337,Z3337⟩⟩,⟨⟨Z628,(R Z4416 u29 29),Z7478,Z628⟩,⟨Z1369,Z4988,Z1369,Z1369⟩,⟨(R u42 Z2245 42),(R (R Z5576 u29 29) u63 63),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3548,(R u61 Z6663 61),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z156,Z3854,Z6913,Z156⟩,⟨(R u65 Z843 65),(R Z4644 u45 45),(R Z7758 u28 28),(R u65 Z843 65)⟩,⟨Z1649,Z5256,Z1649,Z1649⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z5702 u53 53),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4086 u107 107),Z7121,(R u7 Z337 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4790 u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1836,(R Z5366 u112 112),Z1836,Z1836⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5823 u45 45),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z518,Z4302,Z7283,Z518⟩,⟨(R Z1205 u20 20),Z4892,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2016 71),(R Z5510 u29 29),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3388,(R u61 Z6175 61),Z3388,Z3388⟩⟩,⟨⟨(R Z674 u46 46),Z4458,Z7532,(R Z674 u46 46)⟩,⟨Z1424,Z5010,Z1424,Z1424⟩,⟨Z2261,Z5595,Z2261,Z2261⟩,⟨Z3615,Z6740,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z6789,(R u65 Z21 65)⟩,⟨(R u7 Z716 7),(R Z4510 u63 63),Z7623,(R u7 Z716 7)⟩,⟨Z1490,(R (R Z5041 u63 63) u112 112),Z1490,Z1490⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5632 u112 112),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3947 u112 112),Z6987,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z891 84),Z4683,Z7845,(R u84 Z891 84)⟩,⟨Z1712,(R Z5292 u112 112),Z1712,Z1712⟩,⟨(R u116 Z2706 116),(R Z5739 u53 53),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4190,Z7157,(R u1 Z389 1)⟩,⟨Z1075,Z4827,Z1075,Z1075⟩,⟨Z1905,(R (R Z5396 u45 45) u63 63),Z1905,Z1905⟩,⟨(R Z3069 u107 107),(R (R Z5848 u53 53) u112 112),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z570 u28 28),Z4362,Z7373,(R Z570 u28 28)⟩,⟨(R u121 Z1265 121),(R Z4943 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2062,(R (R Z5535 u29 29) u112 112),Z2062,Z2062⟩,⟨Z3454,(R u61 Z6383 61),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R Z6842 u28 28),(R u1 Z38 1)⟩,⟨Z754,(R (R Z4590 u45 45) u107 107),(R Z7693 u28 28),Z754⟩,⟨Z1583,(R Z5199 u107 107),Z1583,Z1583⟩,⟨Z2461,(R Z5652 u63 63),Z2461,Z2461⟩⟩,⟨⟨Z295,(R Z4015 u107 107),Z7040,Z295⟩,⟨Z917,(R (R Z4719 u53 53) u63 63),Z917,Z917⟩,⟨(R Z1763 u106 106),(R Z5328 u29 29),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2832,(R (R Z5794 u45 45) u107 107),Z2832,Z2832⟩⟩,⟨⟨(R u42 Z450 42),Z4242,Z7199,(R u42 Z450 42)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4847,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5415,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z5868 u63 63),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z591,(R (R Z4396 u29 29) u112 112),(R Z7445 u28 28),Z591⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z4968 u29 29),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R Z5563 u29 29) u45 45),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58)⟩,⟨Z3517,(R u61 (R Z6551 u28 28) 61),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,Z6878,(R u65 Z70 65)⟩,⟨Z795,(R (R Z4622 u45 45) u112 112),(R Z7742 u28 28),Z795⟩,⟨Z1603,(R (R Z5231 u29 29) u53 53),Z1603,Z1603⟩,⟨(R u121 Z2551 121),(R Z5684 u45 45),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4059,Z7088,(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4750 u63 63),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1816 u107 107),(R Z5351 u63 63),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2868,(R (R Z5810 u63 63) u107 107),Z2868,Z2868⟩⟩,⟨⟨(R Z489 u106 106),(R Z4279 u107 107),(R Z7253 u28 28),(R Z489 u106 106)⟩,⟨(R u71 Z1169 71),(R Z4877 u45 45),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),(R Z5463 u63 63),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3353,(R u61 Z6031 61),Z3353,Z3353⟩⟩,⟨⟨Z641,(R (R Z4420 u29 29) u63 63),(R Z7491 u28 28),Z641⟩,⟨Z1381,(R Z4993 u107 107),Z1381,Z1381⟩,⟨Z2249,(R (R Z5581 u29 29) u53 53),Z2249,Z2249⟩,⟨Z3566,(R u61 Z6699 61),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z6922 u28 28),(R Z164 u20 20)⟩,⟨(R u65 Z851 65),(R (R Z4648 u45 45) u63 63),(R Z7763 u28 28),(R u65 Z851 65)⟩,⟨(R Z1657 u128 128),(R Z5264 u53 53),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2645 116),(R Z5706 u63 63),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4095 u112 112),(R Z7130 u28 28),(R u7 Z341 7)⟩,⟨(R Z1044 u29 29),Z4794,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u116 Z1850 116),Z5371,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2914,(R (R Z5827 u45 45) u63 63),Z2914,Z2914⟩⟩,⟨⟨Z540,Z4307,Z7300,Z540⟩,⟨Z1210,(R Z4899 u53 53),Z1210,Z1210⟩,⟨(R u71 Z2022 71),(R Z5515 u29 29),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3415,(R u61 Z6203 61),Z3415,Z3415⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4467 u63 63),Z7557,(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1428 84),(R Z5023 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),(R Z5601 u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨Z3619,Z6744,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,Z6801,(R u65 Z26 65)⟩,⟨(R u7 Z723 7),(R Z4526 u112 112),Z7639,(R u7 Z723 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5045,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2408,Z5638,Z2408,Z2408⟩⟩,⟨⟨Z267,Z3974,(R Z6994 u28 28),Z267⟩,⟨Z897,(R Z4691 u63 63),Z897,Z897⟩,⟨Z1724,Z5301,Z1724,Z1724⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5745,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4202,Z7166,(R u65 Z418 65)⟩,⟨Z1082,Z4832,Z1082,Z1082⟩,⟨Z1914,(R Z5401 u112 112),Z1914,Z1914⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5854,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z575,(R Z4371 u29 29),Z7388,Z575⟩,⟨(R u121 Z1274 121),Z4947,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u112 112),(R Z5540 u29 29),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3469,(R u61 Z6423 61),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R Z6847 u28 28),(R u1 Z42 1)⟩,⟨Z770,(R (R Z4596 u107 107) u112 112),Z7708,Z770⟩,⟨Z1588,Z5205,Z1588,Z1588⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5659 u53 53),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4023 u112 112),Z7048,(R u7 Z302 7)⟩,⟨(R Z940 u20 20),(R Z4730 u63 63),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,(R (R Z5333 u29 29) u112 112),Z1771,Z1771⟩,⟨Z2852,(R (R (R Z5798 u53 53) u107 107) u112 112),Z2852,Z2852⟩⟩,⟨⟨(R u42 Z458 42),Z4254,Z7220,(R u42 Z458 42)⟩,⟨(R u7 Z1135 7),(R Z4855 u53 53),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,(R (R Z5424 u29 29) u112 112),Z1954,Z1954⟩,⟨Z3318,(R u61 Z5955 61),Z3318,Z3318⟩⟩,⟨⟨Z595,(R (R Z4405 u29 29) u53 53),(R Z7449 u28 28),Z595⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z4975 u29 29) u53 53),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2198,(R (R (R Z5568 u29 29) u53 53) u112 112),Z2198,Z2198⟩,⟨Z3524,(R u61 Z6587 61),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,Z6894,(R u7 (R u1 Z99 1) 7)⟩,⟨Z805,(R Z4628 u45 45),(R Z7747 u28 28),Z805⟩,⟨Z1614,Z5236,Z1614,Z1614⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z5689 u53 53) u112 112),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4068 u29 29),Z7099,(R u71 Z329 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4775 u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1820,(R Z5356 u112 112),Z1820,Z1820⟩,⟨Z2874,(R Z5814 u107 107),Z2874,Z2874⟩⟩,⟨⟨Z493,(R Z4288 u112 112),Z7261,Z493⟩,⟨(R u71 Z1175 71),(R Z4883 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),(R (R Z5484 u45 45) u53 53),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3372,(R u61 (R Z6063 u28 28) 61),Z3372,Z3372⟩⟩,⟨⟨Z649,(R Z4438 u45 45),Z7508,Z649⟩,⟨Z1389,(R Z4998 u53 53),Z1389,Z1389⟩,⟨(R u42 Z2253 42),(R (R Z5585 u29 29) u63 63),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3572,Z6727,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3866,(R Z6936 u28 28),(R u84 Z181 84)⟩,⟨Z859,(R (R Z4659 u53 53) u112 112),Z7777,Z859⟩,⟨(R u1 Z1666 1),(R (R Z5278 u107 107) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,(R Z5722 u107 107),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z361 71),Z4102,(R Z7136 u28 28),(R u71 Z361 71)⟩,⟨Z1051,Z4800,Z1051,Z1051⟩,⟨(R u116 Z1860 116),(R Z5384 u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2956 121),(R (R Z5833 u45 45) u53 53),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4316 u29 29),Z7313,(R Z545 u107 107)⟩,⟨Z1217,(R Z4903 u63 63),Z1217,Z1217⟩,⟨Z2036,(R Z5521 u29 29),Z2036,Z2036⟩,⟨Z3427,(R u61 (R Z6255 u28 28) 61),Z3427,Z3427⟩⟩,⟨⟨Z683,(R Z4482 u45 45),(R Z7590 u28 28),Z683⟩,⟨Z1433,(R (R Z5028 u63 63) u107 107),Z1433,Z1433⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z5618 u107 107) u112 112),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3645,Z6751,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37237 ok37237)
