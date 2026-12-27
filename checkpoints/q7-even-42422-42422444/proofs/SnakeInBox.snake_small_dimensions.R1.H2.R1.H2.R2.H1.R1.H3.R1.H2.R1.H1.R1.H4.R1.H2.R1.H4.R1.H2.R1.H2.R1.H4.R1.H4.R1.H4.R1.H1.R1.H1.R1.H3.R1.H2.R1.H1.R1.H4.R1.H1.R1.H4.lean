import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s29172 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 9150449837458353291292) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 134702523875376) (lf 12819292319) (lf 12819292319)) (lf 1053968771877191842)) (node (node (lf 1155211) (lf 918828887084204043) (lf 1155211) (lf 1155211)) (node (lf 15637815461) (lf 1008905279289163828) (lf 15637815461) (lf 15637815461)) (node (lf 565257) (lf 5682272791614206427148) (lf 565257) (lf 565257)) (lf 13503521126143666798638)) (node (node (lf 1204243) (lf 981890277923356683) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 1008911876358930496) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 855768595756744730) (lf 1712209) (lf 1712209)) (lf 17248821441)) (node (node (lf 2214797321) (lf 9150287705672744402968) (lf 2214797321) (lf 2214797321)) (node (lf 855785096552431766) (lf 128650377511012) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610379350171) (lf 1044949475108126800) (lf 122610379350171) (lf 122610379350171)) (lf 3178801))) (node (node (node (lf 1335431) (lf 810731505138958360) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 1116978477548732444) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119024) (lf 1103509465208782916) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108608413863)) (node (node (lf 112711552966797) (lf 819754097556504628) (lf 112711552966797) (lf 112711552966797)) (node (lf 32438613270563) (lf 918834386253217846) (lf 32438613270563) (lf 32438613270563)) (node (lf 120410282221763) (lf 7010501415318493364236) (lf 120410282221763) (lf 120410282221763)) (lf 13577312605488242360368)) (node (node (lf 46731190542357) (lf 981901276328181844) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 1008918473428697164) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586627) (lf 891813891624452122) (lf 6107586627) (lf 6107586627)) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 837753100285984792) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 1103492968507588616) (lf 16711688377) (lf 16711688377)) (lf 15101305037) (lf 3506491))) (node (node (node (lf 2483200005) (lf 83570400100363) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 9150539918246993887276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 101164196823048) (lf 1613893) (lf 1613893)) (lf 66528037642341)) (node (node (lf 81605370723245044590002182) (lf 864791188308672523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 1116992771199893558) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 7453376395475658784780) (lf 114912724082885) (lf 114912724082885)) (lf 2007221)) (node (node (lf 99516339626117) (lf 119856096477274) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 1008922871475208276) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 828753601907441700) (lf 121510330671253) (lf 121510330671253)) (lf 3211543)) (node (node (lf 15944730714125) (lf 9150539907251877609496) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221082) (lf 1103478675661520916) (lf 855787295844221082) (lf 855787295844221082)) (lf 1843423) (lf 3293511))) (node (node (node (lf 581639) (lf 981870490002604060) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 837768494254080052) (lf 15503581351) (lf 15503581351)) (node (lf 15503843527) (lf 5534689831825006821388) (lf 15503843527) (lf 15503843527)) (lf 130857655943338)) (node (node (lf 2214731789) (lf 864793392365174842) (lf 2214731789) (lf 2214731789)) (node (lf 103915460059301) (lf 8634085135074296856634) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 1044916484389994516) (lf 5302214727) (lf 5302214727)) (lf 1810621)) (node (node (lf 100615582834835) (lf 126451354222603) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 9150593986731289870426) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967253) (lf 855785095679164458) (lf 8120967253) (lf 8120967253)) (lf 3211553)) (node (node (lf 8117414155484147122316) (lf 1116976278525575192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738356244535) (lf 134705744511008) (lf 35738356244535) (lf 35738356244535)) (lf 1585320401457250336) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 35736342749213) (lf 8265096193911231774748) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028272) (lf 1103509463866605616) (lf 175926223028272) (lf 175926223028272)) (lf 6778560549)) (node (node (lf 1155085) (lf 954857688331354156) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 1053941275965554740) (lf 12416589961) (lf 12416589961)) (node (lf 7047094281) (lf 6125012663782550487052) (lf 7047094281) (lf 7047094281)) (lf 131407411994831)) (node (node (lf 10134659219) (lf 105559827677195) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1053947873035321408) (lf 11879702695) (lf 11879702695)) (node (lf 7584096337) (lf 7453223280784909303834) (lf 7584096337) (lf 7584096337)) (lf 3293443)) (node (node (lf 101715094446217) (lf 774702705502683160) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 1117021358502314090) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245001371) (lf 8560181070686570725444) (lf 122610245001371) (lf 122610245001371)) (lf 3309873))) (node (node (node (lf 1335443) (lf 918817896196046872) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 810742497637990444) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 1103509465611436106) (lf 5033730115) (lf 5033730115)) (lf 1071984270166999238)) (node (node (lf 7527046286980775231620) (lf 918833289358835764) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 8486457137089800208438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 828753600296828940) (lf 129207314800843) (lf 129207314800843)) (lf 811059)) (node (node (lf 83418980732527781374738436) (lf 1053958868151468043) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460911) (lf 1053954470105088076) (lf 12953460911) (lf 12953460911)) (node (lf 14295916739) (lf 7453340374375221149722) (lf 14295916739) (lf 14295916739)) (lf 3293453)) (node (node (lf 102814874558611) (lf 864774698050256920) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 1103463281961631756) (lf 1531963) (lf 1531963)) (lf 14832738461) (lf 3309887))) (node (node (node (lf 10000343173) (lf 810733698323546123) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 1008900882047959084) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 1044909887320227848) (lf 55531042086981) (lf 55531042086981)) (lf 16712016103)) (node (node (lf 1433745) (lf 954863182198259723) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 918836585276473402) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 693635708623208468) (lf 112713566560397) (lf 112713566560397)) (lf 2039929)) (node (node (lf 6641530511650192507012) (lf 123152819290123) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 1053958868151599188) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 855785095276511268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162395)) (node (node (lf 1279038238836817932) (lf 8634058094784834912280) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559227) (lf 1103509461987557396) (lf 12953559227) (lf 12953559227)) (lf 14967070927) (lf 3178833))) (node (node (node (lf 1630343) (lf 85771235917852) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 864790092018352180) (lf 11879637157) (lf 11879637157)) (node (lf 7047012421) (lf 6124985642184786214924) (lf 7047012421) (lf 7047012421)) (lf 876645)) (node (node (lf 3288473609) (lf 981886979388424203) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 102262098395194) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 1044936278552674324) (lf 7449731143) (lf 7449731143)) (lf 17248805055)) (node (node (lf 12282159251) (lf 128652189499498) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 1035947768579670106) (lf 1499191) (lf 1499191)) (node (lf 8120868889) (lf 8560199074089963962416) (lf 8120868889) (lf 8120868889)) (lf 3162407)) (node (node (lf 2214846487) (lf 810733702350274588) (lf 2214846487) (lf 2214846487)) (node (lf 11732412989545260630046) (lf 1103486373316771876) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123709958095056) (lf 3391845)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 53328528777233) (lf 9150539909450900865052) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421881) (lf 134703731900490) (lf 106115691421881) (lf 106115691421881)) (lf 61029942616103)) (node (node (lf 81000834017446539126980612) (lf 1008900883859898412) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 9150620987438333214772) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 50032947060803) (lf 7305604284502109274124) (lf 50032947060803) (lf 50032947060803)) (lf 16040911055)) (node (node (lf 10403111059) (lf 954875276826345483) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 1116998268758130752) (lf 12819226795) (lf 12819226795)) (node (lf 123159329751244) (lf 828755800259641370) (lf 123159329751244) (lf 123159329751244)) (lf 3482023)) (node (node (lf 828746454143238280) (lf 8264952076524132401176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622839) (lf 1103472077786349576) (lf 16711622839) (lf 16711622839)) (lf 999920078253801626) (lf 3506485))) (node (node (node (lf 1089541) (lf 981868287690473483) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 837764096207568940) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 1103512766159634536) (lf 14161584323) (lf 14161584323)) (lf 1071983720075411622)) (node (node (lf 647185) (lf 981883684142137396) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 8486484158687564480566) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478226456714) (lf 8560054939110678544396) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2007251)) (node (node (lf 99516339626131) (lf 1117009265149542484) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460881) (lf 9150621000632472748108) (lf 12953460881) (lf 12953460881)) (node (lf 1728659) (lf 111063023042592) (lf 1728659) (lf 1728659)) (lf 3244303)) (node (node (lf 6862900449933387776138) (lf 8265060162915189489688) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414164371814563866) (lf 1103475376589717516) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1576312652513886238) (lf 3408193))) (node (node (node (lf 11074117765) (lf 837755296490422283) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1116987273641754668) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 936849886690279432) (lf 954875284410613892) (lf 954875284410613892)) (lf 61030076604459)) (node (node (lf 1695883) (lf 1008906378532012043) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 8265096210403906191418) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 828747003763834900) (lf 990906280989769868) (lf 990906280989769868)) (lf 140754200461496)) (node (node (lf 7822230220957683957892) (lf 126450683117579) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 9150621005030519259220) (lf 1482805) (lf 1482805)) (node (lf 14161600663) (lf 882806693175001126) (lf 14161600663) (lf 14161600663)) (lf 3326235)) (node (node (lf 121506572230805) (lf 1008889886931681304) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559221) (lf 134700509429786) (lf 12953559221) (lf 12953559221)) (lf 14967070879) (lf 3359067))) (node (node (node (lf 10268778629) (lf 1116978478823964700) (lf 10268778629) (lf 10268778629)) (node (lf 12416589991) (lf 918833287546896436) (lf 12416589991) (lf 12416589991)) (node (lf 5436399625) (lf 7010429357724455305228) (lf 5436399625) (lf 5436399625)) (lf 925773)) (node (node (lf 5436219409) (lf 1053944576715079738) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 1116994970223247418) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 828747003898052630) (lf 14966989007) (lf 14966989007)) (lf 17181687998)) (node (node (lf 18143619768341) (lf 136348770959472) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091763) (lf 1053965465221365856) (lf 105015777091763) (lf 105015777091763)) (node (lf 991257) (lf 909834889216999492) (lf 991257) (lf 991257)) (lf 3309863)) (node (node (lf 4228112411) (lf 819740901605031964) (lf 4228112411) (lf 4228112411)) (node (lf 12953575599) (lf 1103509463061299236) (lf 12953575599) (lf 12953575599)) (lf 140752589652176) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 702645106632753163) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 8634085118581622439964) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 869299194305118384) (lf 134706147819630) (lf 869299194305118384) (lf 869299194305118384)) (lf 128108608643271)) (node (node (lf 112711552868493) (lf 94565516541963) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044936280432230536) (lf 837769593765707830) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 99740291233317385855918090) (lf 101164465258508) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 62129856716849)) (node (node (lf 14161240211) (lf 112157702848523) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 981896875664425036) (lf 16040583343) (lf 16040583343)) (node (lf 123159329751184) (lf 7674611231267590848538) (lf 123159329751184) (lf 123159329751184)) (lf 3211529)) (node (node (lf 32437673631771) (lf 8264961083723387158552) (lf 32437673631771) (lf 32437673631771)) (node (lf 136902151184565) (lf 134702523547656) (lf 136902151184565) (lf 136902151184565)) (lf 14832853205) (lf 3522871))) (node (node (node (lf 4630585349) (lf 1008889888743620632) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 918828889500385324) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 693629111553441800) (lf 15235342531) (lf 15235342531)) (lf 7047274597)) (node (node (lf 385031) (lf 98965375549492) (lf 385031) (lf 385031)) (node (lf 129204361715875) (lf 1008906379606097974) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 882806691430170636) (lf 44535388921869) (lf 44535388921869)) (lf 1728691)) (node (node (lf 117108525703317) (lf 119856096378970) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959857203) (lf 8265123246295321624660) (lf 3959857203) (lf 3959857203)) (node (lf 5704933397) (lf 936857579513495584) (lf 5704933397) (lf 5704933397)) (lf 3178773)) (node (node (lf 8043618172539877081226) (lf 8265096191712208519192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 1103496267310956556) (lf 105015911276699) (lf 105015911276699)) (lf 15101321435) (lf 3547567))) (node (node (node (lf 13221798021) (lf 918820090991050763) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1116987273641852972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 116561924366468) (lf 8560172030501967134728) (lf 116561924366468) (lf 116561924366468)) (lf 131407411765419)) (node (node (lf 1695919) (lf 1053942375476805643) (lf 1695919) (lf 1695919)) (node (lf 3288702989) (lf 981886980059775034) (lf 3288702989) (lf 3288702989)) (node (lf 5436465227) (lf 765693303332274196) (lf 5436465227) (lf 5436465227)) (lf 2105565)) (node (node (lf 10256524826167014998022) (lf 7517011979) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 169328347742228) (lf 1008926170010091610) (lf 169328347742228) (lf 169328347742228)) (node (lf 14094483606) (lf 999900283486847014) (lf 14094483606) (lf 14094483606)) (lf 3473693)) (node (node (lf 846763051944411276) (lf 83570400722968) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 16443179040) (lf 12685058205) (lf 12685058205)) (lf 6510338129) (lf 3539291))) (node (node (node (lf 106507) (lf 819749699509993516) (lf 106507) (lf 106507)) (node (lf 15637880999) (lf 9150539922645040398388) (lf 15637880999) (lf 15637880999)) (node (lf 663621) (lf 7674512144379207122956) (lf 663621) (lf 663621)) (lf 630829)) (node (node (lf 11879456905) (lf 1116994971498381370) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 954868680830386240) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 738675003700281370) (lf 16040714443) (lf 16040714443)) (lf 2105569)) (node (node (lf 2214797335) (lf 8264843990133075312664) (lf 2214797335) (lf 2214797335)) (node (lf 101717107859607) (lf 1053965465624068192) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224209946) (lf 1044943977549987910) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244331)) (node (node (lf 6375858207) (lf 8265006121918684200988) (lf 6375858207) (lf 6375858207)) (node (lf 12819325111) (lf 1103509463195516966) (lf 12819325111) (lf 12819325111)) (lf 15504007363) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 918820092602056732) (lf 14966579351) (lf 14966579351)) (node (lf 7084410014100092207262) (lf 1103489672657010736) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6778806309)) (node (node (lf 1269899) (lf 918828891312324652) (lf 1269899) (lf 1269899)) (node (lf 12416491657) (lf 1008905280094470196) (lf 12416491657) (lf 12416491657)) (node (lf 7046995977) (lf 6272568601973985820684) (lf 7046995977) (lf 7046995977)) (lf 13503521126143398363182)) (node (node (lf 1543675923) (lf 981890281211904064) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 8634085138372831739968) (lf 7449468967) (lf 7449468967)) (node (lf 6510223439) (lf 891797393312579610) (lf 6510223439) (lf 6510223439)) (lf 3187075)) (node (node (lf 84122774184073) (lf 7822194189957278826520) (lf 84122774184073) (lf 84122774184073)) (node (lf 855784546461073558) (lf 1117021358502264932) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510733373595) (lf 1071984267011932264) (lf 121510733373595) (lf 121510733373595)) (lf 3211569))) (node (node (node (lf 1204363) (lf 837753097467133963) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 1053928082228723740) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620096901296) (lf 1103512763743715396) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 131407143526599)) (node (node (lf 6346382602072256233604) (lf 837768490630152203) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831877675) (lf 918834387058524214) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 7453223273088327909388) (lf 129206375243971) (lf 129206375243971)) (lf 974931)) (node (node (lf 46732801155093) (lf 1008922873824018516) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333678096) (lf 1008918474234003532) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107586579) (lf 909828290133966874) (lf 6107586579) (lf 6107586579)) (lf 3195149)) (node (node (lf 85232590957989897410068490) (lf 837753101091291160) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184537) (lf 1103496267042521096) (lf 136902151184537) (lf 136902151184537)) (lf 15101304989) (lf 3522875))) (node (node (node (lf 4630683653) (lf 1116976279800709144) (lf 4630683653) (lf 4630683653)) (node (lf 11611185315) (lf 981879283478380588) (lf 11611185315) (lf 11611185315)) (node (lf 5704884293) (lf 882780298318970888) (lf 5704884293) (lf 5704884293)) (lf 7584161893)) (node (node (lf 1187979) (lf 864791193341919286) (lf 1187979) (lf 1187979)) (node (lf 8633913991695816810634) (lf 1035927977370370102) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121510062301387) (lf 8560199054298754662412) (lf 121510062301387) (lf 121510062301387)) (lf 8121147495)) (node (node (lf 117108525670533) (lf 1117012563684425818) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 1008922872280514644) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 7453250307880231714852) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227927)) (node (node (lf 18143888187405) (lf 8265123213309972791320) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844155546) (lf 134702523645972) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101321375) (lf 3342663))) (node (node (node (lf 1122439) (lf 1008892084880637963) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 9150422829054728552500) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177349128326) (lf 5682263784414951669772) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 129207784521898)) (node (node (lf 3288473613) (lf 918836583665713163) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 1008908578629353530) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 828753600833699860) (lf 6375989323) (lf 6375989323)) (lf 140753864720572)) (node (node (lf 10268893331) (lf 126453166243942) (lf 10268893331) (lf 10268893331)) (node (lf 9002839869819446395028) (lf 1053962166686482522) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510256153) (lf 1044936280029069354) (lf 6510256153) (lf 6510256153)) (lf 3244321)) (node (node (lf 990895282651824268) (lf 774704905331245084) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 96111964126363120197550110) (lf 1103475378200330276) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123710025212113) (lf 3342687)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 18143888220177) (lf 954848889621086236) (lf 18143888220177) (lf 18143888220177)) (node (lf 175926223028256) (lf 134702926594110) (lf 175926223028256) (lf 175926223028256)) (lf 13134550210374361710628)) (node (node (lf 42334217805837) (lf 981879282806915083) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637881009) (lf 98963563511860) (lf 15637881009) (lf 15637881009)) (node (lf 860169) (lf 6272586616372495335436) (lf 860169) (lf 860169)) (lf 131407411994799)) (node (node (lf 10403094675) (lf 1053947873035026443) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 105560633278528) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 6272640667264605274138) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3318163)) (node (node (lf 828746454143238280) (lf 774702706307989528) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526455) (lf 1103458883646619656) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 8560226106682844512324) (lf 120410684874907) (lf 120410684874907)) (lf 3375413))) (node (node (node (lf 1597587) (lf 954846692946640920) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 810742498443296812) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 1103503968455868496) (lf 5033746499) (lf 5033746499)) (lf 1071984270166999206)) (node (node (lf 139275) (lf 954862082686615563) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 954863184077553718) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768067) (lf 7453232280287582666764) (lf 129207314768067) (lf 129207314768067)) (lf 679987)) (node (node (lf 86321931657363) (lf 116555749425159) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460909) (lf 112157703045196) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 8191264180520473935898) (lf 14295916691) (lf 14295916691)) (lf 3326221)) (node (node (lf 120407060603027) (lf 8633941001194523066392) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 1103466580496564236) (lf 34638576050203) (lf 34638576050203)) (lf 8265136760400524181660) (lf 3326271))) (node (node (node (lf 11074084997) (lf 810733704162213916) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 9150593961442522431532) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289283) (lf 828753600028393480) (lf 117111747289283) (lf 117111747289283)) (lf 16644907238)) (node (node (lf 1695889) (lf 954863185889493046) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 8633995063081749282874) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 6051225691885624573972) (lf 114912724033677) (lf 114912724033677)) (lf 206716307161192)) (node (node (lf 7822122132367603810436) (lf 123154631360608) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824099) (lf 116555749556308) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653250196) (lf 828755801064947750) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195163)) (node (node (lf 1279039888305586188) (lf 981868289167409176) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685107381) (lf 1103478675795738646) (lf 12685107381) (lf 12685107381)) (lf 1827035) (lf 3342673))) (node (node (node (lf 1122313) (lf 1053928081825431563) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 9150449850652492824628) (lf 12416508069) (lf 12416508069)) (node (lf 4765294601) (lf 6272559594774731063308) (lf 4765294601) (lf 4765294601)) (lf 876621)) (node (node (lf 5435957257) (lf 1008908580441292858) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580123788) (lf 1116994970223149114) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449862223) (lf 8560226080294565445652) (lf 7449862223) (lf 7449862223)) (lf 16040845503)) (node (node (lf 12282224791) (lf 1117021359777448042) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 1053962167089184858) (lf 34638307581975) (lf 34638307581975)) (node (lf 991329) (lf 909831590682116158) (lf 991329) (lf 991329)) (lf 3211559)) (node (node (lf 4228128799) (lf 9150395794262824747036) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 1103489671851704356) (lf 106115691405495) (lf 106115691405495)) (lf 140752589668572) (lf 3359079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 8486484144393913319452) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 134704134553680) (lf 106115691389105) (lf 106115691389105)) (lf 57731273252903)) (node (node (lf 95117487743109) (lf 94564711235595) (lf 95117487743109) (lf 95117487743109)) (node (lf 1044936280432230564) (lf 1053941276368257076) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 58829979623499) (lf 7453178237092054122508) (lf 58829979623499) (lf 58829979623499)) (lf 16040911023)) (node (node (lf 12013723795) (lf 981896874993221643) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 8265096220299510841420) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 7010528444612839030810) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3547567)) (node (node (lf 101165338640520) (lf 810731502521712664) (lf 101165338640520) (lf 101165338640520)) (node (lf 136901614297241) (lf 1103473177297993736) (lf 136901614297241) (lf 136901614297241)) (lf 990912328639266970) (lf 3359031))) (node (node (node (lf 872488965) (lf 981868290979348504) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 864785693166534700) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 5460866824533992112136) (lf 15235326147) (lf 15235326147)) (lf 1908841)) (node (node (lf 253963) (lf 1008905281906409524) (lf 253963) (lf 253963)) (node (lf 129204227498147) (lf 981884781841825846) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 8781415867995595816972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007219)) (node (node (lf 117108525670547) (lf 1008926169741606923) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544912) (lf 1053954470507790412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 127555697704992) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 8043492070650799079562) (lf 918817893578801176) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 1103478675124649996) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 12913153249393756454942) (lf 3440961))) (node (node (node (lf 13221601413) (lf 837755301926486044) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 9150620983040286703660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112163408068740) (lf 1044936277747367944) (lf 112163408068740) (lf 112163408068740)) (lf 13355938164155175485482)) (node (node (lf 1695879) (lf 1008906381418037302) (lf 1695879) (lf 1695879)) (node (lf 3020251149) (lf 954865382295502906) (lf 3020251149) (lf 3020251149)) (node (lf 990904631520952460) (lf 7010456383720266088468) (lf 990904631520952460) (lf 990904631520952460)) (lf 136905574121656)) (node (node (lf 7822230220957885309060) (lf 126453166162020) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 29140480991253) (lf 1053958868554301524) (lf 29140480991253) (lf 29140480991253)) (node (lf 14966907031) (lf 891813892429758502) (lf 14966907031) (lf 14966907031)) (lf 3375389)) (node (node (lf 103914386186381) (lf 9150593950447406153752) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559213) (lf 134702523695130) (lf 12953559213) (lf 12953559213)) (lf 1827023) (lf 3391835))) (node (node (node (lf 10268844169) (lf 810742494416699403) (lf 10268844169) (lf 10268844169)) (node (lf 11879637129) (lf 8265096207105371308084) (lf 11879637129) (lf 11879637129)) (node (lf 860231) (lf 7231790286609372577804) (lf 860231) (lf 860231)) (lf 925741)) (node (node (lf 9731940489) (lf 102262098051083) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 918839883811356736) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 7453178242589612261398) (lf 16040730831) (lf 16040730831)) (lf 140753462083774)) (node (node (lf 13745439023113) (lf 6641530511643681980440) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 123152819322976) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 936856486981271620) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 6375596059) (lf 9150404801462079504412) (lf 6375596059) (lf 6375596059)) (node (lf 12953575583) (lf 134702523793446) (lf 12953575583) (lf 12953575583)) (lf 1859683) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 702645114081869848) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 9150593952646429409308) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595545776) (lf 1103509464806129726) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 128108608643239)) (node (node (lf 95118293049477) (lf 94567329038380) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044936280432214152) (lf 9150422830154240180278) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 99740291233317385788735498) (lf 855760899175350284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584161841)) (node (node (lf 7748434236364146507923) (lf 112159515082828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 8486484170782192386124) (lf 1450033) (lf 1450033)) (node (lf 123159329734800) (lf 8191120065332397817882) (lf 123159329734800) (lf 123159329734800)) (lf 3227913)) (node (node (lf 32437539397651) (lf 819738702581776408) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416622745) (lf 1103486371437723656) (lf 12416622745) (lf 12416622745)) (lf 14832853197) (lf 3359035))) (node (node (node (lf 1409392645) (lf 83569594793995) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 9150503889449974857772) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 6272586614173472079880) (lf 14161633475) (lf 14161633475)) (lf 66528037642343)) (node (node (lf 385055) (lf 1116991672963498036) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 9150593966940080570422) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 909828289194442764) (lf 42336231399437) (lf 42336231399437)) (lf 134155586912434)) (node (node (lf 99516071190661) (lf 1035947770123173978) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959873587) (lf 981901273710936148) (lf 3959873587) (lf 3959873587)) (node (lf 5704818709) (lf 1044943972181000224) (lf 5704818709) (lf 5704818709)) (lf 3195157)) (node (node (lf 1286173) (lf 954846690597830680) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 1103503963892465676) (lf 105015911211163) (lf 105015911211163)) (lf 123710025195727) (lf 3211591))) (node (node (node (lf 73735) (lf 954848888546885643) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 819754094939258932) (lf 12282290339) (lf 12282290339)) (node (lf 12027736546106338197510) (lf 7674737322161552801800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 129207851638955)) (node (node (lf 7600842271574581133446) (lf 100064887177270) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3020201997) (lf 981886980865081402) (lf 3020201997) (lf 3020201997)) (node (lf 5436465223) (lf 101165002129428) (lf 5436465223) (lf 5436465223)) (lf 2105533)) (node (node (lf 10256632912558071889926) (lf 9329049700) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101716973740181) (lf 8486511200076538052698) (lf 101716973740181) (lf 101716973740181)) (node (lf 14899789974) (lf 1044936279760633894) (lf 14899789974) (lf 14899789974)) (lf 3490077)) (node (node (lf 990878240020267148) (lf 1116976278525476888) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12684992669) (lf 134703462531104) (lf 12684992669) (lf 12684992669)) (lf 6510338081) (lf 3162463))) (node (node (node (lf 221195) (lf 837764092583575563) (lf 221195) (lf 221195)) (node (lf 15637733513) (lf 981883681524891700) (lf 15637733513) (lf 15637733513)) (node (lf 7047094341) (lf 8191020978444014092300) (lf 7047094341) (lf 7047094341)) (lf 1957999)) (node (node (lf 14026940553) (lf 954868679756480519) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 954868681635692608) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 765696601867157530) (lf 14966972615) (lf 14966972615)) (lf 2105537)) (node (node (lf 1677910025) (lf 702645111464624152) (lf 1677910025) (lf 1677910025)) (node (lf 855785096552530086) (lf 1117015860944175200) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1558295504352788506) (lf 1071965575314260038) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260715)) (node (node (lf 10671579287) (lf 864776897073512476) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 1103478677137915946) (lf 12819325103) (lf 12819325103)) (lf 15504007331) (lf 3359091))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 8486421093999130017820) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 1103490772168654896) (lf 1581121) (lf 1581121)) (lf 7047258149)) (node (node (lf 1400971) (lf 954857684640038919) (lf 1400971) (lf 1400971)) (node (lf 15637880997) (lf 9150593965840568942644) (lf 15637880997) (lf 15637880997)) (node (lf 860241) (lf 693631310576697356) (lf 860241) (lf 860241)) (lf 13503516619794991923246)) (node (node (lf 1812111379) (lf 1008911876090232843) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 1008911877164236864) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 909811792090497050) (lf 6510223437) (lf 6510223437)) (lf 3195139)) (node (node (lf 101715094462613) (lf 8043555118842196099096) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 136347495825508) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610245066955) (lf 8560199081786545356862) (lf 122610245066955) (lf 122610245066955)) (lf 3244337))) (node (node (node (lf 1335435) (lf 837753102903230488) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 1116978477548830748) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 1103496271203270726) (lf 1597507) (lf 1597507)) (lf 127008828350631)) (node (node (lf 7526974222789667537028) (lf 864790088797028363) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831894059) (lf 8265096208204882935862) (lf 58827831894059) (lf 58827831894059)) (node (lf 129207314784459) (lf 8560027917512914272268) (lf 129207314784459) (lf 129207314784459)) (lf 974899)) (node (node (lf 29139004465157) (lf 1008922874092453972) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702701) (lf 9150593979034708475980) (lf 11879702701) (lf 11879702701)) (node (lf 1745107) (lf 936849887898239002) (lf 1745107) (lf 1745107)) (lf 3244301)) (node (node (lf 102815008792731) (lf 9150422813661565763608) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 1103509461182251016) (lf 16711622809) (lf 16711622809)) (lf 14832804045) (lf 3162431))) (node (node (node (lf 4630814725) (lf 774704900767711243) (lf 4630814725) (lf 4630814725)) (node (lf 12148056227) (lf 981879284283686956) (lf 12148056227) (lf 12148056227)) (node (lf 6778626117) (lf 891787497707929608) (lf 6778626117) (lf 6778626117)) (lf 8121032805)) (node (node (lf 1187975) (lf 918834384642424843) (lf 1187975) (lf 1187975)) (node (lf 8633913990596238000266) (lf 1053942375879884854) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 8781559983183671934988) (lf 114912724082829) (lf 114912724082829)) (lf 8121147447)) (node (node (lf 117110136348821) (lf 123152013983755) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 9150593983432754987092) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364884) (lf 8560054952304818077732) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277079)) (node (node (lf 1279039888305635348) (lf 981868288362102808) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 846779546229620890) (lf 1103489670777962516) (lf 846779546229620890) (lf 846779546229620890)) (lf 15101321423) (lf 3195211))) (node (node (node (lf 1237127) (lf 1008892087766876188) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 8265006135112823734324) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436399685) (lf 666609712812425228) (lf 5436399685) (lf 5436399685)) (lf 1071985919098699946)) (node (node (lf 5435957261) (lf 954865381221548043) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 9150593969139103825978) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 7453250299084138692628) (lf 7449731147) (lf 7449731147)) (lf 17248936159)) (node (node (lf 10671562903) (lf 1117019160754192486) (lf 10671562903) (lf 10671562903)) (node (lf 9002857884217955877012) (lf 119854284439642) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 991317) (lf 909828291610361904) (lf 991317) (lf 991317)) (lf 3277089)) (node (node (lf 1302559) (lf 7822230220953321111580) (lf 1302559) (lf 1302559)) (node (lf 11732417495893935505438) (lf 1103478676735262756) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 141302345490641) (lf 3490145)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 35736342732825) (lf 8634031075386093895708) (lf 35736342732825) (lf 35736342732825)) (node (lf 1441187619047604256) (lf 134703329247300) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1892455)) (node (node (lf 80999653353768227677749252) (lf 981879286095626284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637815433) (lf 1116991671688265780) (lf 15637815433) (lf 15637815433)) (node (lf 1663051) (lf 828747003226963980) (lf 1663051) (lf 1663051)) (lf 16040943823)) (node (node (lf 12013707411) (lf 105560632983563) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 1116998268758032448) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 828753601236353050) (lf 123709085573325) (lf 123709085573325)) (lf 3350935)) (node (node (lf 84122707067016) (lf 9150359763266782461976) (lf 84122707067016) (lf 84122707067016)) (node (lf 136902151184567) (lf 1103464381204840456) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 8560226107782356140102) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391797))) (node (node (node (lf 1597603) (lf 954846689523597323) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 819749697698054188) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 1103509466014089296) (lf 13356277955) (lf 13356277955)) (lf 1044962122311188646)) (node (node (lf 253969) (lf 954862086377865268) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 9150539923744552026166) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 828755799320117260) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1666396739890462770)) (node (node (lf 99516071190675) (lf 116557561593940) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686289) (lf 1117004865827799116) (lf 11879686289) (lf 11879686289)) (node (lf 1794259) (lf 101166210138144) (lf 1794259) (lf 1794259)) (lf 3162383)) (node (node (lf 120409073885339) (lf 9150449835259330035736) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629418) (lf 134699569905676) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1826911) (lf 3350935))) (node (node (node (lf 13221568645) (lf 819740897712504843) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 1053936877919043628) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 882806691161735176) (lf 117111747289221) (lf 117111747289221)) (lf 1925227)) (node (node (lf 1302667) (lf 981884780365135883) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 918836586081779770) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989769924) (lf 6272586620770541846548) (lf 990906280989769924) (lf 990906280989769924)) (lf 140754200461544)) (node (node (lf 7822230220957885309074) (lf 1117015861950873696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550824083) (lf 1117009263874310228) (lf 12550824083) (lf 12550824083)) (node (lf 14967005383) (lf 828759099599880230) (lf 14967005383) (lf 14967005383)) (lf 3244315)) (node (node (lf 86322065875085) (lf 1008889886126374936) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 134702523662358) (lf 12685107373) (lf 12685107373)) (lf 14967070879) (lf 3391829))) (node (node (node (lf 9739988966106397196292) (lf 1053928084040663068) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 8043699249423435006004) (lf 11208532105) (lf 11208532105)) (node (lf 663623) (lf 6493920523659648335884) (lf 663623) (lf 663623)) (lf 876589)) (node (node (lf 3288604689) (lf 102261292744715) (lf 3288604689) (lf 3288604689)) (node (lf 846771849111306380) (lf 1053944574903140410) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 8560289130689348747284) (lf 14027448523) (lf 14027448523)) (lf 17181819102)) (node (node (lf 6715326495144419672198) (lf 136347495825415) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512784544503578662) (lf 1117012562409291866) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794649) (lf 1044939579503476798) (lf 794649) (lf 794649)) (lf 3227943)) (node (node (lf 6375612447) (lf 8264961085922410414108) (lf 6375612447) (lf 6375612447)) (node (lf 12953575611) (lf 1103490771363348516) (lf 12953575611) (lf 12953575611)) (lf 1153045214564942032) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 53330676293657) (lf 1008892085149630492) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557171377) (lf 134705074077790) (lf 106115557171377) (lf 106115557171377)) (lf 61029808136231)) (node (node (lf 95118293082253) (lf 94567328940076) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044931881714614408) (lf 1116991671688364084) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 99739700883462732043010058) (lf 8781343810401557757964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1076488969238724782)) (node (node (lf 14161207443) (lf 112159514984524) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 954875277900152908) (lf 12819226791) (lf 12819226791)) (node (lf 114912791199888) (lf 7231889373497756303386) (lf 114912791199888) (lf 114912791199888)) (lf 3383707)) (node (node (lf 101165338624136) (lf 810731503327019032) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953526453) (lf 1103475376321282056) (lf 12953526453) (lf 12953526453)) (lf 999919527894007962) (lf 3408183))) (node (node (node (lf 1409359877) (lf 1008889888475185176) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 864785693971841068) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 828739306377019400) (lf 13624729795) (lf 13624729795)) (lf 62129454243941)) (node (node (lf 385035) (lf 98962757812235) (lf 385035) (lf 385035)) (node (lf 129205167038635) (lf 9150566945342316298294) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 8560081960708442816524) (lf 1679437) (lf 1679437)) (lf 1859795)) (node (node (lf 117110136283283) (lf 1008926172627337306) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466419) (lf 9150639015030982262860) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 891820483057057824) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 8043618172539944263818) (lf 918817894384107544) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559979) (lf 134702523580428) (lf 105016045559979) (lf 105016045559979)) (lf 1576312652513787934) (lf 3506497))) (node (node (node (lf 11074183301) (lf 864776894657298443) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 1053936878321745964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 116561454579844) (lf 7305793433487435923464) (lf 116561454579844) (lf 116561454579844)) (lf 131407411962059)) (node (node (lf 1433759) (lf 100062269456395) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 954865383100809274) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989720716) (lf 7453178241490100633620) (lf 990906280989720716) (lf 990906280989720716)) (lf 1153058410180968632)) (node (node (lf 1237015) (lf 128649974808587) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 9150639019429028773972) (lf 169328347856932) (lf 169328347856932)) (node (lf 14899888326) (lf 909828290939273254) (lf 14899888326) (lf 14899888326)) (lf 3391773)) (node (node (lf 121506572230797) (lf 1035911484024848408) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559197) (lf 134701180551200) (lf 12953559197) (lf 12953559197)) (lf 1826975) (lf 3440987))) (node (node (node (lf 684626317392527492) (lf 810742500255236140) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637815463) (lf 954862083760619572) (lf 15637815463) (lf 15637815463)) (node (lf 581641) (lf 7305577262904345001996) (lf 581641) (lf 581641)) (lf 827469)) (node (node (lf 11879456909) (lf 102263910432826) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 918839884616663104) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 101165136347158) (lf 13893198023) (lf 13893198023)) (lf 15973728446)) (node (node (lf 1677910037) (lf 6715317487938654404632) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091751) (lf 1117015860944076896) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1044942878038360132) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 4228112407) (lf 837755300114546716) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309487) (lf 1103489671985922086) (lf 105015911309487) (lf 105015911309487)) (lf 6913040483) (lf 3342703)))) (node (node (node (node (lf 1138823) (lf 774702701744422923) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 1053928081826021404) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151800) (lf 1103490773510832196) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 131407277777095)) (node (node (lf 112710479093893) (lf 1116987274916986924) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 8265006136212335362102) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 909804095509102604) (lf 120410416455883) (lf 120410416455883)) (lf 7583965233)) (node (node (lf 1220629) (lf 1117004867103031372) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 8634058123372137234508) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 7453277323980437848090) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 50031738724379) (lf 9150404799263056248856) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 1103489669972656136) (lf 16711622837) (lf 16711622837)) (lf 14832853149) (lf 3391803))) (node (node (node (lf 2483134469) (lf 83572212662296) (lf 2483134469) (lf 2483134469)) (node (lf 55528894341157) (lf 954857685714108460) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 828747002958528520) (lf 15235375299) (lf 15235375299)) (lf 7584161895)) (node (node (lf 647199) (lf 837769590141796363) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 1053942375477182518) (lf 129205167022243) (lf 129205167022243)) (node (lf 5167996941) (lf 936849886958714892) (lf 5167996941) (lf 5167996941)) (lf 2040053)) (node (node (lf 117108257235077) (lf 1035947770391609434) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282405043) (lf 981901274516242516) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 1044946171204288544) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227925)) (node (node (lf 18143888236565) (lf 8634031073187070640152) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 1103509461450686476) (lf 102816351084699) (lf 102816351084699)) (lf 15101321435) (lf 3227975))) (node (node (node (lf 188423) (lf 954848892238331932) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 819754095744565300) (lf 15503515811) (lf 15503515811)) (node (lf 13893165251) (lf 8560181037701221892104) (lf 13893165251) (lf 13893165251)) (lf 130857656139978)) (node (node (lf 1187857) (lf 1116992772475125814) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 9150566947541339553850) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 855765297221861396) (lf 6376005711) (lf 6376005711)) (lf 2007261)) (node (node (lf 10256632915856673923078) (lf 136347495727115) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 99517816152213) (lf 8634085152666482901082) (lf 99517816152213) (lf 99517816152213)) (node (lf 122059885166742) (lf 1071957877524906022) (lf 122059885166742) (lf 122059885166742)) (lf 3522845)) (node (node (lf 990895282651873428) (lf 1035911484695953432) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7084401006900703232156) (lf 134704133701664) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332689952801) (lf 3211615))) (node (node (node (lf 352267) (lf 837764098019508268) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 981883682330198068) (lf 12416589989) (lf 12416589989)) (node (lf 5436383241) (lf 8559955859918876213260) (lf 5436383241) (lf 5436383241)) (lf 13503521126143666995246)) (node (node (lf 14027202705) (lf 954868679756480523) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 9150539929242110165056) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 792718200034033690) (lf 16040714439) (lf 16040714439)) (lf 17249018081)) (node (node (lf 18143619751945) (lf 8633778871607937433624) (lf 18143619751945) (lf 18143619751945)) (node (lf 855785096552530070) (lf 126451354222692) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12765570287405265141786) (lf 936859785516154954) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309867)) (node (node (lf 12819095707) (lf 8633941003393546321948) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 134702523826218) (lf 12819325087) (lf 12819325087)) (lf 15772442819) (lf 3391859))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 999903581552459926) (lf 918820093407363100) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356162593) (lf 1103496269726875696) (lf 35738356162593) (lf 35738356162593)) (lf 57731139018789)) (node (node (lf 1663115) (lf 954857684640038923) (lf 1663115) (lf 1663115)) (node (lf 15637717129) (lf 1035926877187637300) (lf 15637717129) (lf 15637717129)) (node (lf 663561) (lf 6051225687487578062860) (lf 663561) (lf 663561)) (lf 16040943847)) (node (node (lf 1812127763) (lf 1008911878976176192) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 9150593972437638709312) (lf 11879702699) (lf 11879702699)) (node (lf 7583965261) (lf 828752501724708890) (lf 7583965261) (lf 7583965261)) (lf 3260675)) (node (node (lf 101715094462601) (lf 8264916047727113371672) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 1117019159479058534) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 7674737355146901635140) (lf 122610245066907) (lf 122610245066907)) (lf 3260721))) (node (node (node (lf 1597579) (lf 918817891967762443) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 7527082324569524437036) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 1103509465343000646) (lf 4765294659) (lf 4765294659)) (lf 131407143297191)) (node (node (lf 7527046280383705464964) (lf 918833285130780683) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 954863183272247350) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 8781388846397831544844) (lf 129206509461699) (lf 129206509461699)) (lf 811091)) (node (node (lf 46732801187861) (lf 116554944118795) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 1035940071327170636) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 1044936278955327514) (lf 14698586323) (lf 14698586323)) (lf 3260685)) (node (node (lf 120407194837147) (lf 8265006119719660945432) (lf 120407194837147) (lf 120407194837147)) (node (lf 9150449853405433594008) (lf 1103512759717183496) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14832803997) (lf 3244351))) (node (node (node (lf 9463472261) (lf 774704907143184412) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 1008900881242652716) (lf 12148121765) (lf 12148121765)) (node (lf 6778691653) (lf 936823494652723208) (lf 6778691653) (lf 6778691653)) (lf 8121098345)) (node (node (lf 1302673) (lf 918834388870463542) (lf 1302673) (lf 1302673)) (node (lf 8633913991695749628042) (lf 1116992771199991862) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849541) (lf 828744804740546580) (lf 121509793849541) (lf 121509793849541)) (lf 7986798647)) (node (node (lf 117110136283269) (lf 123154631262304) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 1035944469373681748) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 8560081973902582349860) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293463)) (node (node (lf 1279039888305635340) (lf 8486484142194890063896) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855786745484361882) (lf 1103490770289606676) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101321375) (lf 3342667))) (node (node (node (lf 1368199) (lf 85768618082315) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 864790091213045812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581701) (lf 6051198665889813790732) (lf 581701) (lf 581701)) (lf 925803)) (node (node (lf 2214731785) (lf 954865384912748602) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580123812) (lf 1053944574500438074) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989319) (lf 8560081965106489327636) (lf 6375989319) (lf 6375989319)) (lf 17248936127)) (node (node (lf 12282175639) (lf 128650377510923) (lf 12282175639) (lf 12282175639)) (node (lf 9002857885867424645268) (lf 1117012562409193562) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 696345) (lf 1044936280431722544) (lf 696345) (lf 696345)) (lf 3195173)) (node (node (lf 2214846491) (lf 810733701544968220) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 134702523777060) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1153045214564942032) (lf 3514795)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 954848890426392604) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926222913568) (lf 134703463465030) (lf 175926222913568) (lf 175926222913568)) (lf 61029942616135)) (node (node (lf 81000833945388945089052676) (lf 1008900880973791243) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637880969) (lf 1035926877858742324) (lf 15637880969) (lf 15637880969)) (node (lf 50033081294923) (lf 7010456379322219577356) (lf 50033081294923) (lf 50033081294923)) (lf 16040943791)) (node (node (lf 14161191059) (lf 1116998270033264704) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 1053947873438023744) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556881) (lf 6494019610548032061466) (lf 123709085556881) (lf 123709085556881)) (lf 3449251)) (node (node (lf 101165338640532) (lf 7822230218754297856024) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416639129) (lf 134699301470216) (lf 12416639129) (lf 12416639129)) (lf 999920078253867162) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 954846693215076376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 7527109346167288709164) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 1103512764549021776) (lf 13624713411) (lf 13624713411)) (lf 1071984270166769830)) (node (node (lf 385041) (lf 981883680853491723) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 981884781036519478) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 7453250294686092181516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2007267)) (node (node (lf 117108257235091) (lf 1117009264881107028) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766673) (lf 1035940071998275660) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728707) (lf 104465953177632) (lf 1728707) (lf 1728707)) (lf 3211535)) (node (node (lf 120409073868947) (lf 7822338305145354944536) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 1103472078054785036) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 12913153249393756454942) (lf 3375425))) (node (node (node (lf 10000375941) (lf 819740903416971292) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 94565517000748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 116561924366530) (lf 891813890416492552) (lf 116561924366530) (lf 116561924366530)) (lf 7181459499)) (node (node (lf 1433739) (lf 981884783653765174) (lf 1433739) (lf 1433739)) (node (lf 3288703019) (lf 9150503897146556252218) (lf 3288703019) (lf 3288703019)) (node (lf 936861435992506508) (lf 6493947549655459119124) (lf 936861435992506508) (lf 936861435992506508)) (lf 1153058410180968632)) (node (node (lf 7822230218758660702340) (lf 1117015862219309152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6863008549520194945170) (lf 1035944470044786772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14967005335) (lf 855785095410728998) (lf 14967005335) (lf 14967005335)) (lf 3277083)) (node (node (lf 103914386186389) (lf 8634085116382599184408) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 1103509462121775126) (lf 12685107357) (lf 12685107357)) (lf 14967070927) (lf 3490133))) (node (node (node (lf 84122371432581) (lf 85769423388683) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637733541) (lf 918833286741590068) (lf 15637733541) (lf 15637733541)) (node (lf 7047094343) (lf 828743704692031500) (lf 7047094343) (lf 7047094343)) (lf 925797)) (node (node (lf 5436088337) (lf 1053944574500093963) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580074636) (lf 9150639005135377612858) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 6272586621870053474326) (lf 14027448519) (lf 14027448519)) (lf 17181819070)) (node (node (lf 1253401) (lf 136347495825419) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 1035951066443448416) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967193) (lf 891820490707484740) (lf 8120967193) (lf 8120967193)) (lf 3260711)) (node (node (lf 2080595991) (lf 819740900799725596) (lf 2080595991) (lf 2080595991)) (node (lf 12953575607) (lf 1103496268921569316) (lf 12953575607) (lf 12953575607)) (lf 140752589668560) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 85771235328007) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 8486511165991677591580) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197695665) (lf 134705745166440) (lf 141300197695665) (lf 141300197695665)) (lf 108203214782563847118798886)) (node (node (lf 112710479126669) (lf 1053936880133685292) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044936279761125512) (lf 837769592960401462) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 99740291179273090748661770) (lf 765688905285763084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856913457)) (node (node (lf 12013756563) (lf 1053954472319729740) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 954875278705459276) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 7453250302382673575962) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178761)) (node (node (lf 1269787) (lf 9150395792063801491480) (lf 1269787) (lf 1269787)) (node (lf 106115288703129) (lf 1103478674856214536) (lf 106115288703129) (lf 106115288703129)) (lf 15101305051) (lf 3424567))) (node (node (node (lf 2483101701) (lf 1008889885857349643) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 918828888695078956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (lf 66527500755045)) (node (node (lf 647179) (lf 98963563118603) (lf 647179) (lf 647179)) (node (lf 102816082649251) (lf 1008906378800791606) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 855785093665898508) (lf 44535388921925) (lf 44535388921925)) (lf 1859763)) (node (node (lf 99516339658901) (lf 119853479051275) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 1117004865827897420) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1044942872669356064) (lf 1744981) (lf 1744981)) (lf 3326223)) (node (node (lf 8043618171440365453450) (lf 9150503878454858579992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 1103490769752735756) (lf 105015911276715) (lf 105015911276715)) (lf 1576312102422429726) (lf 3522881))) (node (node (node (lf 13221666949) (lf 864776899690758172) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 9150638997438796218412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 954875284410613892) (lf 7674728314962298044424) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407411962027)) (node (node (lf 1695903) (lf 100064887078966) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 9150539925943575281722) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 738671705165398036) (lf 1695823) (lf 1695823)) (lf 2105589)) (node (node (lf 84022336846697872777953286) (lf 128652189450340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 1117009263874408532) (lf 169328347856916) (lf 169328347856916)) (node (lf 14899888278) (lf 936849888703545382) (lf 14899888278) (lf 14899888278)) (lf 3440925)) (node (node (lf 103914386137229) (lf 1053925882802765848) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 134701985955872) (lf 12685058221) (lf 12685058221)) (lf 1843297) (lf 3490139))) (node (node (node (lf 1138699) (lf 819749693805658123) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 954862084565925940) (lf 12416508041) (lf 12416508041)) (node (lf 7047012361) (lf 7453151215494289850380) (lf 7047012361) (lf 7047012361)) (lf 827437)) (node (node (lf 14026940557) (lf 1116994971229945914) (lf 14026940557) (lf 14026940557)) (node (lf 4228259887) (lf 8265096213702441074752) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 828753600967917590) (lf 14966972619) (lf 14966972619)) (lf 2105593)) (node (node (lf 18143619768329) (lf 7084252369413516525592) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 1035951067114553440) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275482) (lf 936857586492899398) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195179)) (node (node (lf 6375596055) (lf 9150422815860589019164) (lf 6375596055) (lf 6375596055)) (node (lf 105015911309471) (lf 1103496269055787046) (lf 105015911309471) (lf 105015911309471)) (lf 15772475619) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 774702708119928856) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 85769423978524) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231151792) (lf 1103496271069052996) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 131407277777063)) (node (node (lf 112711552835717) (lf 819754091852234763) (lf 112711552835717) (lf 112711552835717)) (node (lf 32438747504683) (lf 864791191529979958) (lf 32438747504683) (lf 32438747504683)) (node (lf 129206509478091) (lf 6272631652368769122316) (lf 129206509478091) (lf 129206509478091)) (lf 62129454063665)) (node (node (lf 29139004497941) (lf 981901273039798283) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 981896876469731404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 855785094605422618) (lf 6107603027) (lf 6107603027)) (lf 3293449)) (node (node (lf 85231410240267290920763402) (lf 8264979098121896673304) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526425) (lf 1103490769484300296) (lf 12953526425) (lf 12953526425)) (lf 15101305045) (lf 3440955))) (node (node (node (lf 4630618117) (lf 1053925882802143243) (lf 4630618117) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 954857686519414828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 7453178234893030866952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8121032807)) (node (node (lf 647215) (lf 837769595577647158) (lf 647215) (lf 647215)) (node (lf 6862972516324592599178) (lf 100063075139638) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1044936278015803404) (lf 44535388872717) (lf 44535388872717)) (lf 2007253)) (node (node (lf 117110136316053) (lf 1053962168901124186) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550840499) (lf 9150566961834990714964) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 1044949469739221024) (lf 117112149942421) (lf 117112149942421)) (lf 3162391)) (node (node (lf 18143888236557) (lf 954846691403137048) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221098) (lf 1103472078591655956) (lf 855787295844221098) (lf 855787295844221098)) (lf 15101321423) (lf 3260743))) (node (node (node (lf 319495) (lf 981870486713761803) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 837768493448773684) (lf 12282355879) (lf 12282355879)) (node (lf 15503777987) (lf 8560226073697495678984) (lf 15503777987) (lf 15503777987)) (lf 130857656139946)) (node (node (lf 1140957193) (lf 864793387331960843) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 1008908577824047162) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 909808493555613716) (lf 7449747535) (lf 7449747535)) (lf 2007229)) (node (node (lf 10256632915856606773254) (lf 136348770959460) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424759972) (lf 1008926170815397978) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794709) (lf 8560081977201117233194) (lf 794709) (lf 794709)) (lf 3178785)) (node (node (lf 990895282651873420) (lf 1053925883205468184) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 134705073340448) (lf 1564735) (lf 1564735)) (lf 6510223393) (lf 3277151))) (node (node (node (lf 614411) (lf 864785690750451723) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 9150566944242804670516) (lf 11879620745) (lf 11879620745)) (node (lf 860229) (lf 8781316788803793485836) (lf 860229) (lf 860229)) (lf 110620845065368920025317422)) (node (node (lf 936845489248239752) (lf 954868683447631936) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7449468971) (lf 8265123235300205346880) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 101165404782618) (lf 16040845519) (lf 16040845519)) (lf 17249018049)) (node (node (lf 2214797333) (lf 702645112269930520) (lf 2214797333) (lf 2214797333)) (node (lf 828762948696850582) (lf 1117019159478976612) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610379350219) (lf 1044946176573243466) (lf 122610379350219) (lf 122610379350219)) (lf 3326251)) (node (node (lf 14966579355) (lf 864776897878818844) (lf 14966579355) (lf 14966579355)) (node (lf 12819292335) (lf 1103509463463952426) (lf 12819292335) (lf 12819292335)) (lf 15772442787) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p29172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9a1afc6c106bd1b3e35e86ce8da71af43694d938106364a0d9c083036506c604181b0836f020c0db4e8b830a3a2a115c6c104552c960338b249d9b1be43714ecb863239fa3bac775055139de73b806c9d93060410c419f80f604140de819e9d8f17f40174ec58bb6086a737c4cb0a291c6e38d88010f0a0c7c339832283b70b3c3c141d983b61b840ec478385ee03b4203831e8eef1e0c3bb4e53805a093a71ac7430f4d1ea672984218fc21ea220cc4210db610623e3c7ad0f8d1d2640787489c5738ac1518e348e5b01e407182d5007a0232381c0ed00fe39bc2ef87030e593b0e04181ff1d6d3b06085802e9d7f05942ac4e7b9cf60aaa6cec0851b391cce0268dac84ab017c12a40c18e660302737c4d91cdd3af602f836b1c8d3aee07e8eb989de036a75bc0fd1d6b13c406d4e619cc20242759c32901b5085e20382169d6301f473847bb8e961eea757c4b50a293ab6741821a9d3710ac74d4e479c8e0302755c0fd1d4d3aa63dd87c590221f12753c085060e036a258c087096139260608e4902b112ce04384b29d4b019c18480da9d470dac3b84ea186d639c274fc03301211cde39b80c09d3b016c0bb81589d37194424d4e8582ee3a1274cc72d018138be71782548ffb204c3fe86ac9d2b016c74a4e979cea1e1274ac03700d93a4e0bb80e705ea1dc2748c05b1c5138e620383228ee3016c72987e10ee2094c00780051c71394e02d871f0e8e394a723ce4704ad3a3e3a1874c9c7b004c0608e3d0e091df63f0877c9d1b089c1754e8b821239f23e1c7ad0f85398673080c08e5f1cbc0604e779cee085a744ce750e490a9e1d582a69d0f01f4153479d90261e72742c05b01ce07a410b81571d071d0c3b14e678efa1f843944e0f810203d41728e66900f201c3d9470d8e1a1f2a4dec9bd023e048c50649bd937a049c4be47d390261f4a3cdce0f0f35201e40488068e6b1cd406047cd90261f326ebc33906ad1dd63ba8dd7063d38562048e150f353a0619c83549cff13cc06d4e5d81e639723fbc0c7019a1fda73ec06504020ddc0b64e7b818238f43bb4e79901e1dd23b6c8010ed939de3b18e7590021c6a739c177042d39c602e80c11c92057a737c0f1018139b640a879a9c4338843654e6b8eee1e0c1904e698672388e71186ca8e47204439147818f020c82733c0510145399640887769c8f391c3b64e5780be395a731c1e7037e03040478e618e5a203c3904e5f81c60b541904e5d8102011c051470d81821c3439b47318e6203023dec8010f79396e3b887e10f81396638583209caf088c12a4e558856116a729c06d0006055a728c08d063e393e391878390221e0a726c08709da036a725ce4901811e263c480c08e8720043a14e498e86391e40087308f131ccc6e581568e171c2c3c4473f901e1cfa722c05d006e039c0bb8e2980da030471487168e9f1fc43a74e359bb20c7a3b4ce350ed1390e0f781569c83203c3b4474b90221d2a71fc0c10e9638f6408872e8e071c0c71dc75f043106d604181b48e8b1d143f8876e9c73055c0368e378e7e38d640787169c671d8439dc8110e7538b60428e2c9b8b021c6e24e318e161dc2717c77101821c2c39a4e2d86220b0a0dcc083037138ae1118252837304440dc478181821e04714c80f0e591fde02780a28e231c443fb4e0d8cce29623ccc08303711c4e38987989c0338043cd46d18d7e1b426f3c22f04621aea3e8c3d50b52379a38ace0d0e2a1e6c3e883af0d5615da713c16706fd38960ce81c49c470d5c710c8050f1b204c3c64e1d8d823872387c8070e1e1ecc2044e1f8636102270ec33d06c1386e08e83569c331aac1ab4e17845200ba70ac7150f5d384e28f85769c2308542054e0f8e2a38363d7840a9c17102c1b78e098f5e1e4e40a87929c0f1af41d286d09c0b084c2054e038d7e14942d381390a891e3e3c7840b0e1e1eca700c8150f1537fe19b83569bfb1afc19f813f06c137ee3e888150ea537e608c8df7822e1aea6fac8150fa137ce387879706dd37c66f586ba9bdf1d5c6f6c8090f1d37ae014802b0c0137a611a83130581379e04b81de9b431abc6d04de586220afa28dc30f0581144628880cb0a35378e1e083c5010a089c18882c085c3089c17082be9bc3154c2a6811a8bcb10d42f24ddf810e13d421a84b296631b041ca83d106bd2cbe0848148964f2c9c59786350c822cc2597cb370c6e2cba593cb2d165618ec5934acf95922b3c3208acc9bbb373c62f847318b5376e1908dd98ed2375e40787809bab0f341e247a5901e1e926e9c6fb1ba30f4c3714dcf890a11b462e4dcd8f7e372e3f887449b93118c6e3c6190d7508ae1e5833f06bd034e06880d3005d08a6114822b0d75371627b84b29b8729641e68af09b8313fc06d4dbf8d6a155a36ac6ff0da936f626c850a8f93137428585b50f921f6e40787da9b7704240a54db98d7a1b426dbc4f10a31179604384f50959178e2f285e30dc536ae043842f1b5536d62778db380d210b42314db189de14626d7c06309de118a6d6c06301f601d26d5c4c109da12b26d4c6b11b4f16a46d2c3db0dc5368e3588da187aa367e2d486e29b3b0c4c1614d9b845a0afa3f4c8130fd1366635c838f1b2f098c1bf4d958c4e2c926c9c11903653646294852b005d363e19d83e107592c96116830f04cd142628385091649) (ReplayFast.packedGroup 6 0x3fe625784b31fef166c7ce4ff580fe138c3f34ff382760d9a7f8c5d90b693fbe07a82df014d3fb60fe83bb03613fae27785149fd30c1c16e8fe7844e0afa025c04b00e93f9633b8a589fbb01947ee49618a5a25827f1cb2505293f867e480db01060f127efc5a31d9905ee0bd8c609fbb01a42ad4fdb89fa1bb27ecc6990ca23cd27ebc0330972023a7eac055029d3f4e31382669fa31bf43714fcf8b82155a7e6c651092d3a4e74987249f97005c1274edf80863b7a7e4c0850622036a7e3c65f1bbd3f16074806c9f87040c0838c629f83045c3cc4e4980ba39227dfc059005d3ef62fc86ba9f770cbc1e9809905d51dde179831f0eee3a1a7dcc2f304420b2c1544f9789ea3e5a725c1e91c9605727dbc33d07b20d827dac1fd07760c442014fb3877637927d8c0f5014d3ebe6f687b29f5b16a405081e29f57108c78385f09f530cac2114fa7826e0d827d2c24706bd3e8e09f839706c13e862cf86e29f3f167c2a14f9d8a5a163a0a9c10b036105360a9801702993e6e29385429f3303dc28b4f97886a118a22cc0a105dd113e227801b08b13e5607b80a69f27014c7c8c4c9085e11427c7c5990a4e15127c6c33f07893e2e29385489f130e5c1b34f878a4a151a7c2c5250a893e0e1e886e29f030cf41b14f7f8f3e37b46eb4f7d82ce0df27bdc2b51ba93de62cd84a50b193dde0b3855692c306b42c7495192c225427bac1430a913dce293858c9ee30f343714f6f900e102a7b6c1390a893dae09381c89ed30e7c2114f6787be102a7b2ce6d0ea53d8e15a865e92c319bc4b04f61856a0efa7afc33907653d76195841a9eb701ec03c8f598426071a7abc51f0af53d5602f87c10f7a38c4398800b04a91f462d487d107aa036c7a9c08103bd3d4637084cc9e9f166c2c94f4d80a602926e6c05d0ffe37340af408d838602321f1c2f7080e0f8a7a5c5f70cb93d2617b84070e6a10841f14f478b46078a7a2ccc50c2a33027a1c047014917262e48f418a5a163279fc1fb022206c22f7c5871b2517a62f786d90bd13bf60468efd04313cf60c2816c9e77101c0f58e769e7314b42cb85b90b193cde0d881b50232163279ac2cb044239aa763c5ff1d8d3cce31186ba9e63180435d4f2f8b4e1b8a796c30b066510de21c84370d753cae1ec835e9cf701f417e83ab1cf53ca627784629e4f053c2d381de9e4b14942a14f23843e3a543b482529e430cf41af4f1f80ca080406d4415882a1b8a78ec6f90b821bc278dc18502913c66101816c9e2f198c4364f158826100a71dc73f1c753c4e06f803300d93c4606c85129e1f15cc0d14f0d8df61bba785c20508053c262d286e29e0f0c2c1028eb69e0b08146e04f038296054c086835e9e0317dc3314ecb840201947654eff8432023c77ec7230ec13bee72984549b830c646e04ef98e7a1c9277bc74504ad1ab628f86ac9deb1d0c0ac4e5581da070c01d8e549de70ce41d64ef1897e023a777c5a50a8939561668e549ddb177c10c4eeb82b2372c3834ee9885a1142773c02d08a53b9635e86e29dc7176c10c8e839d0605626edc2f50c221a5c6ed82549dc31f9c71d46ad8f461ab276fc53b02513a3e0ac8e8f03413b7633185ff049d3b6e1d484029db308a41274ed789fa36ca76ac6c10d7a0e9a769c40306321bb2768c2011d7704240b64e9f8cde262274ec6e70cc139ae1798e6b05513a6e014811306c2093a74cc3a9080a100a749ce7500d9399e07b84cb014d398e21684549cc30524014824e9cab023473382a88eeb01f416582210ee9394e21984310d75394637b8db89c8f1be42e086ec9c8b1e4c3c54e2f81c600f416a8e2e9c8705dc7214e2b80be38aa3bac2f30ee938e600d8e529c5f01e47284ddd80f239826e7c05f1c5d372602f8e46902b0384731481380d23722408c1e91c890a9e03e82a6901f0bdc71c480980fe3a6a400c4eb0b6d1ffe2718e548ff718cc6ee47f980d23aea3fac1e91d391fce0f48e928fe301e474f47ef890e373a036c05b00d9094e02f8252812301e404842a980fa0aa20d0c07b0341068e03d81a2811b01e4046449780fe125a22dc06108b5096602f825884af017c12b415f80ba057a0acc05d02b1056e02e815a82bb01740ae415780ba055a24ac07f0929126603f8498811f01e404742ab80fa0aaa24dc07f09351e5e40487968eab204c3aa473d90021cf23f3c80f1d311ee640787ee8f6f1ee43db47a38f721e8a3aec7b90eb91f963f387e48faf1f9c3eb47cf8fce1f3a3adc7e70eb51fb63fc87ec8e13205438447eb902a1faa3d6c7ad0fe91f8e3d687e28f971eb43e547e18fc21fca3efc7f10fbd1d963f887648e0b2044382476790221d9a356c7ff0d591c263fd86ac80271c2400947078e0e004a382c705002539de073805b1ced390e083805d1c85067e0f3819e9bfb0f2c6fe4de9810a37a228dc0850a3537960428de485c3021417046d58d7a1b52767c0fb1b6112b604384ac8153020405440a78102029a1b1c6c106c50d9636083649b2b019c6ca44af810e12ba133c06704cd0b1e04282c6857f021415f42c1810a0b02161c0850585366e0428d9a858b021416246cd8d7a1b322a2c6bf0a89118e034846282db01940b6407580c601d2052c0810149028e04080a28a971afc2a545478d7e151a2a1c6bf0a85152635f854886c31b041b043678d82)) (q (ReplayFast.packedGroup 6 0x243a167c6fb019a008c0b68155059e25c444d86731139226e1e98081010a23d2224c67312e10b3e1d18db882ab11240aa82cf1135233e339894091370f7c78e889b119719cc33b895a9137226c4488561124a222242bc56b112117ce04080850106322c67d81c31999153e1518cfa859f11240aa83df11ae214c00e82cf0a9e213c2f9454f8db21bc42a7808501021b8417682eb0dba021c45086630d6e09f413f9012909f021404086e111e90b3e3708081010a213c1f088cb10ad0556224801d059e05543708081010a232e43488f5108d230e1b78e450d9521a633b886882ab11244298023019a05b40aa88c3023a235c48d88cb126a233a465c921119624962d28914919737cc4654921823a236c4a58cb7117204fc2b0892c9237235c2cf85a1122a236c4a0833b033a0ebc3d0875b0fae072448a891b12812456338866f1229246e496891b097a3d5a47fc19d127d235e04380832011230e22482cf10a6235c3708023019a05b40aa8087010202141cf8921065623fc33186b706c2230c65b8925037a070464c4921804603340b6839f12071b8436c842291ff23fc4b48673112d23fe333866d1135235e3708081010a235c43c88f586560baa461c8b90ce621d2450c8a10cde19a44b448a192ae199c4ad42cf8892214c16788a11185231e12382ec8be706742f948a18dc2020404288d710f20bac176831b047210243d8878d1d02091c45042cf88921b8400e885302aa0204042833b0d8a231c42b836f0f2a1e5c3ce87b31b1e102418d82cf05d6211a463c0cd019e100c011816d010222cc0c28d2f0106347a459c0810106218445945f39ac217ca3cfc1550f3d112645488c71f0a11242f98d01124121868058cdd0382326a2f9c853003a218446786c50676055406780cd0102100c48183e1117e0dbc80583af0f3a1e52224c0cd118e3e1400e8853019e112420185f31e3a232a2f9c5f31e3a23d22f9c1550be60674040808319a6323c0e188bf1e3a23fa2f9c6c50676021c042885d10ae147c1f0836f0f2a1e743fe8d8f0be6193c78b44498892340638088e0916740346804449918e3e1400e885311961bec06680231f0a05b40aa839f1f060f7c20e83d1116611240ce89258102020c67f8c8d03863342459c08310ca2494459819d024e33427c1c6c506763e0c3cf88649f0737cc2244e458e2620326f9c6c506761e7e0ce83af1be61e7a469c6c11f05231e0668023003a214c0b68155019e047446383df08061bec4708e45027e40142b588d2a00b32dc2b588b29c8b391401180151f06054249accb7116204fc49048e18b8217aa463c8a9118e3c742b58934918f231c00e885311c2213c0ce801d1c8a008c066816d0306061400a802511ae21e41eb901691af19dc46b48e1804603340b68185003a214c8029007033a40642b588e0a0330334011816d030a231c00e8e450306005401283d1202f0d3c0a885252025405628c84d0a02703440138083187a122c23a8d2710263482802cf1d0ad62192463c8c7003a39143714d61804603340b68185003a233c6b088609c8b008c00a86c10d7e0542463c56b118d35868038902918f008c066816d030a00744638d611e3a21926b0d0070df6238678e8906918f3c7446948a9810e020c3e8c52d0b2511262b0885c803b214c01180cd02da0554040808311c2112400e9005115100762248023019a05b4701885302aa0344067801d0102020c1ef840307aa1f446a481d9023a04dc4638cb7115a15844594cb78d8a0cec1ab8e4506dd24864908561126922a6454893187aa1072454c081010622a409b81d89153021c7018081010a24c41ed82eb05da352418d823911ea23fc65b8d6b18161b8c20485a90f621e3425e8e811151232e465856111a523fe47f8561120d352604080830b46077a498ce03126235242b288fe9a931b1419d8081010a020c1f08d61196e0dbc3ca879703b21e343d9811d08120d5c16688749263380c2b288ca918f236c33888c691eb23d42b088ff07c2232a47ac90707c2234a45fc6c506760f847054449804603340b688e110a6033c22486db07b60f541ec8403117d23860408083030a076245fc087010200540428db911ba243c44e83e11ac232dc15182d112d63b746a4444990a6008c066816d1c06020404181d903be047409b81850db216a42ce8db9123a250c49888bb0a3e375c3c887cf0a7a11244af4853804603340b68081010622fc42988e1030a23d447c8db9200b1b6436d81de91eb22fc4298023019a05b470188e70102020c47a81df0b46158447548f5917e214c01180cd02da380c47380cf07aa100c2b0900491c322fc42980810106076245fc8e1117e1bec47088bf11ea21f47d4c3d31f51404643e88f58ce623d2807c6ff1b71238601180cd02da0e7c470500d99a6070c647500b837a06fc63848e1819a033c2018f1d11d622fc470856b11f1238601180cd074a05b245fc8bf1ca223e245fc8e1117e03340678403200d402629685cb0b29401e04090071a5e0f848044d2f996e06fc69750099e3a15ac4755007810633fc68f821307c2401678e88eaa007014c053500182ce14942a18db38aae156427d8db285b71e3416d8358846708cc11a86ba9fff3e541ed80a49d531384215845b1d52126a28bc0fd0a2d3ff6272842b0c2a116a7fdc1071c91) (ReplayFast.packedGroup 6 0x4032814c58903650b861da82e0a04f07a40768e48a04b0da47da502380f201fc65550218df217c280fc5130542114280ec1f702b1406e2608dab20333e3c2285017863a103a6c4cd8908fa120c6c64d899b0e12246c450158386038404750138b4e3e12808c73d0e9940360e18efe9a3f00ec0708d1ea017184c17a80ed1eaa116c006801119ad40262d2854a9d1f11bc747470d86d61fca20bc2d50121105620b84148a171c3428550078d721572802c0e905ea1f9c7248717000601b27fdc47308fe31527eec481091636227d6c2231b9d395e17d8e569f071a1c7a54f2785aa1e0278bcc5d08ce316277cc473173d33f60bc81e904352536362892f9c4237fa491c9230b823f72491c92f105720ac4a6856519fa248a749c48709163632497c5d7125d3a3e2348c569d071ad42ac481580f62052722c3011d4524be415856b0abe33f44974e3d8f1a0d62705c5a51f0937ce63281e918c1374623a8d789b3f11ac6b94d6f9d26023a68fc1c31a3d359e252865c9ac3028426a4d49843e335a697c1ef1ff5347e0478ef90251340641a8c4e99b71e3c6eb483588e211f46b7438d871a1b52415ce51074a20ac67e8cda905720d467e855f105533f6034806519eb14942ac4cdb8ace15b44914cc7874239420b9c17302ee05f4663417399b605cc67a4cf984b21d140af4cf187b63eb266ec59d0dc50f8e0f583e299af0bd46e74cd383de07c47054cd18d6a1ae411b4ccf879a0f02665c59d03c5326e10f8c8f86060952642c14f029232062d3854294eb011c07980749417034c231496989fa118a332c5f70cc9259634485f70c51255e264894b885e12b22c3c5870f31251e1e78d9e927f15d40d143e983f20c141f4493983de041c0af49358a5e10f435d492d85f60962492c1f502bd245e2cd849d0b9123fe0f78107037a05c474748eb91d6170437c85eb0d86167c2b28b4e91d7391c4758687115a167c2b28b5291d722b42d088e78cd619a459548cf8df217aa465c3db03be3d1c0858798916313e432a843d095d22b637c88e09153143c2f3488d911a22a44bd8123141522a608f8127137522364c989e7024229d2444cdfb038d220e1e486e290f3149435d48758e023742436c3911b7117b62d185ec90d30fbc48d48618a5a16347cb855c90bb12942694857868604d41b2484b87b602841754847810e0214780483d853e0204042832b048e0ba2419c24706cd20866b18cbf059a359a14fd011053e2084224c449113920a61e8835e904b021c041859d0b21208637f82111b71148e06880c3010e020480a448f8cee251a167c5a909a10a7e4658211059e222424788470102008c00a80830ac22244380829f0a460f4443a8151024e207e66d8cd1037e31ba291c8910b422092247c4910ac22242167c879042200741678571103d0b3e16780810106123c42383d502720782247c82f111a0674167848f0fb2215c0b7882f111a101404080830bae1c042f585ad0aee148c6468cff19e203840f48e830435123e417888d033a0cec3d183af07be123c78e8890891f175c42b42cf8b4a0a7e410888284230e84167821111360e7c40f829f0ad2222214fc395073e0a7c1cf881f091e15bc1508890904b021c0408027002a208437188830d7e115426948218cea225240dc3d3116517ce19b811f06ad123e0118015073e0e540a4421187420b3c108848e89230f546a4448f804600541cf8395104a0a7c0a4856f11d615a447382a18b3e3e12108c39f072a084414fc3d5117508464348023073e00541ca8149059200740408025010617cc108885d10da320464281711042093c41e823d190d08461cf83950422067445488b1033a008c00a8149059202040128833023e093c49c823d19ae06fc6334211804600540a485f305420a7c151801d010e0204042808304220eac425819d10c2198433186eb0d6a16544674211804600540a485f3010e020403b808310ba206c2cf85a510da324c6408c851f8601740f48171107220a44108211024a123c4178832891f123c2488e3c90db0b3416881c319fa09f467c485d8102020c63182cd05a2333c13e8cca9097212c2cd8679122d214e15185f3810a17cc42981bf03823362429c5f30102021463581bd192d212e47f886c905f021c041859910a5206e40d884b1042049c417484b8242047c456481b9036212c091885c859f23e4167892510e2067446b8942924b0f541cf8395117702040118015010622ea167c0810046005404182cf10e20f541cf839511773c9c0ec48b38102021417548538a4e164a3cfc081010a0bb2167c2cf0f3e06ec0408023002a0214041839f072a210c0a488bb023e318c66582d119991e7e0dd8081004600540428083073e09f41ca8843029222ec08f8c63199e0b3466642cf913a02040428925113a0f4c040808502ab09f4175401d819a008c0b688b3073e22cc429801d02aa0b3c37d88d7201e21c446e8943067606741d787a10fae1e7c35186c70aee25942d686ed0d0e25ac33389708f3f214c167801d02aa22cc807887111ba0cec46b879f1285249619582e892371bec37848b3859e055400e8853004603340b680cf0806246c45983a510e1246e72888710106235c4a1819d1a3d231e1eb88c69167061445942cf82aa214c01180cd02da0b3c48d89218dee381a48dc8dd07c2))) (q (q (ReplayFast.packedGroup 6 0x16a4269516b8b3a16328b4c1130ab1459e1118e7aa2cb036c04a88caa2c714d42c751619cf21d7a8afc197077244742bc49838aca15c44c1515d86a614f28adc5591e321552547c6370c822a3a8acc1ad0b25455e37e886c8c7318e45c348d38e02234a8aad14306bd454e1f68f1ca2a3296411e8a94a29f09bc1bf4399873210728a6c3cf07fa06941e04fd18b463f4287cc3fb21f20efa8a5c50f0a1a036a85ace03216945262d3854494db19d453651478d7640fe2fc903ea28b112c2a449c98cd227228a1c245049600ba8a0c52f1f7944fe21b855ca27b174c376513b81e21a6417c8780a24f449c3c5513981821f7c2d750f7866e048c1ab43a1874243da89bc5a71e49293652686670cda19a45274faf872636e2708ce111f5e0d5a89ac6f720c644ce27f86f0a26313e484a512f81ae144a7d3c39b1f4d44b61cb8fa6a25713dc25851298a5e1aea893cdf50aed449602981e0a24713dc2575121871e389a88fc577223b16b4378511b8bb6103a4b0c5cb12c144662b3910c95531b143618aa8a22f157c55d5115866e1b141b64af78ad62bda889cb610a3e2d12888d111150a157c53c51118ad61594539510f8aca2a92886c9d30abe27025aec66716b90ade87f83be8043008411b82b701b5442e0d48de2a21312c4883c4f709f22952882c5a70a95440e1e083c3010a43fa880c083010a0f0a87fc34b069a00ba87ec0830102078287dc3ed083942e685c84d2a1f30c4c3774e0d885e12ba52bca570cda383270dc51d0d56386c2a450f78c921b5287ac34507f20f02879c34507f20efa7cdc7b1081d2e062cc8f9a94af2e243398a5694ab1bdc3764a4d94aa19bc3398a4c94ab2e0433b8a54a1e305b42ae50ef8bf61aea876c04f01ea028a875c3c507820c4416050e9868a3bc2403c213100d439e35b83bea1cb015c22950e38b32149c870c05900aa152286fc6bd068a1aea387c70f0d9543761a283c6a1b7016422a50d984c6415a86bc561156d435635786288fd71fac4014e1f87be387a869c103204d1b3e1c886cea18b1b0c86240a980a202a2868c33706a9433e35886e2a19b0f241a283eb07813d6618d82e6881b1d743db8213079a37541df819707be3d64206808906360baa865c66b0cd22cb2864c43d0c01431e14d8f4305dd431631b86caa1870fe43784e199c3214f2860cf6b1eca417285fc66712b137ee6fd8f56a17b13b428c509d8192032c84e50bb842608344e6507d87a641f285cc4b309da13524d4c9a913f542de2b590b58ae227324bec21312f93b0604385430a8a10bc76050b3805612ca7bac5a5089a3dd2858c38b07012c3e085814895272c3c54950af8dee1bc2856c0d501ae4272855c66916c942a6355857a9fa31af47e850a78a5e00ba852c1670ab5428e1fc86f4a1431bec376509f89f20c4c84ec2c7005a12ca5aac66716a9426e1be909983f6425e08881b292370fb448d5095926a12ca848c12721211fee29886ba8fdf1fec3f750938a6205a42ae50918426423e6ff908d9f5e103a403c40f100e1b2a845c669160142266f687d49bf737ec7b550878cd22a02842c32f05dd420e7af8e011d0141f619582ee95cf2bb43378ae6961f19a483e4b0996122c3a840cded1bfd41fe31f8b6e9c970174725507d8cce2e124d4c20f135141ee3378b52a0f3084c0e24b098cde2c2283bc0c9018e0b1c01481b0a0eb042c0a850738cd2199c585507184920bba837c32d05dd41b63338669143d2f7e333866916e517662ec85df17bd288e33386691695287650e866f14452a4e5c4866f17052a265498a890cce2a2a549c66f0cd22a4a465c5a311953bf60708efc9dc707b47714e7b83e239ea74dc1091d3540ee27c903aa01b03848064ec981ce3b227f8c4dd1fe137360fb8dcc9cab0bcc72a4e938a023a4a6e0c0811b81105e01e84169d1f11dc7474fdd88ea3f7249fc1f3127d21762cd885c9de31afc43c480f81ca3bc2046c03b01190a9e17e82a6901303b4407480189c220220fcc1f910011ffe03087fea0bf167482f506b83fe40a27d3c3d91f4d40c607a9030a02b00ec80a4d618b5235827d1c3d11f453f4e18b8fd29fff03dc7ff49618b3a25823f8c0df0fe141a630a8950a0ab1bec82a458783fe161a170c31105c1419e37b86cca0cb1bf46dc43a38746403a2f7c1ff0bdd37a632b8de8a0c71bdc3774d9b861e366a830d05d11d9417e0d68590a0bb01ec03e8f5ea0b713fc18980daa0b30cac20f5057868a0dea369c6490da541561f786eea0a710dc794505182ee3912827c76900d935fe1658782988313e418986590d2924b6111892c9667172c7ce4b299afe360c3288d6291cf239c59986710cde2ca2599c8e7170219d459948e78cce239a61bc59f0a8905ce0b98c3702e605e4620463d8c8618f43238b7e9d2711c46c447fb9d261fea826c3c505ba378a3f7ce930fde317a749c4751d25161e08c85869b83018c0798dc0a0971d140ae5049843e0c041294f4381e63d0a823c0490212060c0a550458a4e163a821c1ff02a5410635d8e53207f17ec017503d8c3a25a281dc6591ff1146e116851aa07317f4251865c9f8b00d47e25037803610bc49a833d19093cf608483731e7940d615a82e6a0671bec20e503185be014c051502f809a01d2647c615191d40b62d481e2a05716942a4500d8076) (ReplayFast.packedGroup 6 0x4ac408e86dd0dbe1b5c35e86c10c862a545bd8127144a17ac2f88f470b7e03dc28a84c5099645b47f252b18d7a1afc95852b58d7e4ace2b286450c8e2d2a958cb4d0c862d5a957c63b13b127ae508812313d54ab62b0856913a12d465a68b570c6a2d425bfc66f16fd4aae2a985eaa55318ec3208b46a54f2d2c31b8b4ea54b05940c652a38cde2a52950c0f503c54a7e2fb865ea53b17dc94dc6870cbd3d661f08d8f08120a747ac4f2f8d7e0f6c7975299a2de00ba94bc6fb07a60fbc7ae5043a086163294ac6870c514a4e32490669dcf0064773529181d23a52947c9cd0cde2742946c68720a94a2e08e8f84a36346c4017505f894a417a944c5d50de14a1e343862aa50b45ec82052838a5a464a717c40705ee38ba74bce971d294a06292927f82ce15628f3c6bf23cd49f62cb85a3036549ee37082eaa43b169c90e51b9808e46e278dc5251f0a150c02b8f1aa4f314947bb52758542167c936c0570a8541ae15a83c3077e1adc08b906b0cc5326693a926d193149de2d385489e430e1c790527583863262939c1c3037a322212bc30104ad49c632c82c0a26744cc34a526f86260b1a70acd8f07c238525e8c6fb21f61bc25d5c38b083107060e08bd103862eaa0e0c1c1037a2eb264ccc99037a3232936c1c119fd49ae3b28786a4d300a40a45267804e114a932c10702b1498e1ea81dea4c308cc15f4f3783fa0eec79b494b89ee252a92fc59f0bd549761198de49d2f3a5c18f525b89da145278dc1091e35496606380d70a2938362768e0ca49f005c927525786760eba92ac1ff0361494e03e807b191549463a587608eef088416587768eeb31b4633877518d5493e0158452a49b00b4015834f1ca53ab60f48ead02ad492e0b88c6ea49313c428a524789821452776c0ef1dd92cbe0248b2ea48b01240a74b6f96de2d1c2b08b7ea4870034920c0111b9d48fe53a8290a47b12947a7523b8b322cca8e8c5c123a217a291cc167032548de09f8366a46b48c451d8a390c8228da8b4d1690d7548ce02c824ea46318cc833522f84c2036a916d181005e04b41b0522b87960d92914c5f908be18b2913c1451f6d489637685cb244713dc25652218d72155a90fc5af03421d2c3ee521d9b22150a90dc519093e134a90cc29d1de5484e1e89212895712ac2c652178a62156290ac3851c39484e1c28f20a42301648cd4f99898a3e62907c6fd0d99440e0329103022200ba383c6150c2235e215dc2bb055a2932022c429008a1c1a906c1cd03653ad607d8063040a3ad2905c085061e036a904c10503ce0682903c2c3057e08d432e4ec98bb607b47645205822241aa901c1f702bd47d68fa87b0a08b166482252018df60f548ffc6bf1e5d47f61ef911ca3f717dc7b151f99b9605628fbcdef038947d63ce91f0a3e7049c6ff51f186720eba8f7c46b1b1547b62d28542a3d70ce438451e98b3216328f3c5990dc5479619d83e106d9478e05282ee9ec30f347b051e19ec60ad487351dd82e24772865c6fb219545b6050916ca22f0f6488b51598b3a45627b6c5a71ed917b638085eca13f196484f4dc1840a370281ac3cd2069105e0718416811b038404651d98dee47628d5c5972355458e2ce9162a3430f2c8d051df8dfa3eba81bc43b206d3d260ba8ef48f1301743c44cd383ce334a715c1eb1e910a961528e2aa3bb07a48cb508d8ede1c74036800504a93e6e03d8d2e85b742346eb42d985b20b6c7cd4327865e0c9c06d51db8b3e17c28ecc6ed06321bc28ebc3db1fa147560248074a3a719243664fa587ae3e92349c6930ddd474637c8f1d1c8e22b41f983f109e61b8406d80fd0845473e0938dd6a39b0f5c37151cb80ae11428e4ce25238f37bc6eb50f98dde0c4c87c83c3022e06ca8e2cac50cde2af27b7cf6f0d95127624e858ca3871be47d050fb87e60fc406d50cb879243ea5c4c59f11592cd68658b890ce22cd2842c09521093d4e0418f52a383020404384d2a37f05a42ac91910aad46f60b4837ea3770df41358382a36345ec3fd412ba1fe00bc09581a90a6246c28dcc0f3014d164e2ce8592907315ac2b88838a2d7096c11b510f8e961c622e4c3d51e8d164e8b585930b9207fc06d4afda21e2bf28dbc5a721fa04e445d41e1821e07827eac1e303be042c7ea51b580ae053a8d9c02f0352440a21fc52f087d46c60b1811aa35f04e42f581d90b0e1512589c56f162546b62dc85eaa35716e47ce51a9810602141e2519b810e466a8d3c3d9035204c40f051638356458a8d2c307061a197a8d1c307057d44be063912e901f00fc40751a1867e0d828cfc1fb022205b28cec1fd0f31466e217802ea33315ac2b28ad08f571a043d687aaa32f040c0ac519586220b1a8c9c43b0959443e2b5910e8f1f1e3c1aa519189f6118a8c7c79903b9069e0d3858ea31b45ec35d518b861218aa8c4c10303d239228c3c42d141546162169180989f11bc2448c4ea30704c4017518186820d0c017517b868e45ea733c0531ccd292e525855f148145fe06b8462a2fb14b48b5517b869200ba88cc4f10a25401602f9004a21b4464886856d168945e60a28366a2ef14c41a486baa2eb169c6c8802f026615128b9c1671eee156c2978462859f02841675117826e0d9a57ed11715592bde57b8afd0abe2c1a57bc56515ed45c60b5855ca2df043408786baa2db)) (q (ReplayFast.packedGroup 6 0x376c12a83bb06220b243b982c30f5a193433f42e185ea017c6e787351a921e0410e82230fc2319c1648c6b0cfe0b847d98de50c9a0edc875530b98664c261418c6ea60f318c0f38c64a60b31ec0f68c649d4731840bd8ea2a6070f3c816530184d631ba97fc27918dd4bf610092fb02da005c236847518f236b461952fb98de061c97cc47518654bde63281e703da318c63d919f030e154c61992f588ea31d2979cc8f18e94bc61478c6e884f185421384e908b508fe11082cb047e3a1c977cf7f23e14bb61ed809503c54bae88692e98aca15c42b589b899330d7c70e805502952d062b4856f1681207e64c881e9ce7039c7394dd5879a375220ac4c7082929962b08a650ac2049c4fc4a3b8cea28ea973c16b0aad069e2ce81a6a5cb0eac1554f9180a61afc7c852e380ae0542970c0531fc937566ea81fd077d48c68c984ad23521aea87ec1170361258e07d91d492a711c42328c589297131c2bf894a91e3084c71248c7828a0f642d390fc8547228491882a312b618ec4a942a392c648c2045c2a30115124e0408085118d022e0438081010a020c0458caf1916124c0ce88f092c718dc3208962a5bf169496ec0870102134296dc6d90db63d4a41ec7ff1079228642388a08ccb021c0428664a46348c44b84d898c6611dc6c452d9819e030c19952d7a5ae23d24b8c95f0cde25c296bc3ed06560a7a96ac0cf019a0a7c20152cb98ce181c63950dd810a020c1fc90dca57f021c0428662a55706fc10c52a58db21b3247ac081010a4a9414f83d311e94a9604280831f193d761e98f5ca547098c31686b706f508460428083071608447c6c3c907851ffe042808307963e323ddc7ff0f7624fa94ac5f72529496e2968594a4ab3e5c79484d0a35300b4015834ea1a7091c88b4f4f805614cc7a792550b19425e1e682df06160f140fe80da83830f6c0e0500d856a0f3481a8fc585da03d40524e8987ae091c1734e5b8dba1b5c2f84c19974a306461647f19d121fc2010c47108fa0082710c49f0cb933f635986df010a02048d482eb053d30ae318864a984718dc4ee40218042309a60cc471184d2a3e5478a870c762a2a075c0eb01d2301a608cea50c552f4e3628e2121a10706193841e8027004c0e08bd30246159435e8c0393b619bc4f04bf9898a03dc92d4bd38d7a1b045e98bf5a5462a325e9c6c10ad22f4c4c941c197ea1af435f8bf90ade07025fcc0130d7e16fe2df89ba97eb4b2c5f0c6dd11592f4e36087698cde26522dfc66f137d07065a6866f16ad008661080591fc9004e2df81c100e2004c7f286bf08aa10bc01084250d7a1da4325828704f60a343068be717e630046078c11043e0bd427082551cb6116a3b4c5bf038201c40098fe50d7e11542178c17004305bc147828904ee061c6138c2918122f845fc8bcf00fe138417a90d280270704038807302de16fc009828f05120a0c0c38c2118122f845f88bcf08ce11e4076810323ba309c61687410e863b3c27785150e461cec3b185d7096a105c76f8cfd177a06ec3b480a2802716fc60b86bd038201cc038864b050e09ec1468be70082183403186dd0d5e1acc606846708f2303c6098bf31802118422f8ecf0a2a017c10f82f5258e12d48e082550ed638c43918417176a13146088f3900fe10a40098101020604140178bcd17a600840dc476980e6018c36f86b1051e0a240c38c0905ce2f842ac8557080e13ec60d82051f9117662408487183d07069558c19038205bc2df86bd0bb21204610864b0c421874142828b0c1a2fd46118beb1806326c3b48fc48bb34aac0e085d897b7087c5ddc2f504a9176695f8fdc83834b5c2ec86bf089e132c25a844102de11d40e092d917b62edc38c8bad8e4640520e0c6df0d7e113c265811d0dba078c0c684c1096a05bc36b86b109de154c95285eb0b1a146484b80dd038201b438c871d0e461d940478bad1d922eea2ecc4870bb22f7623a8c248bb31afc22784b502de04747f28053031a154c2ec848717ba2ee461581ed2019306695592d702de16fc96a8c18a5b31afc036848708ea037c6128c1d25b22eda60cc6bd182e30343258c19209f11d46074c198c1a3f9430e862100a6016460c8bf3176a2f9c64d80df209d4b5624092aba5b64b545cc8b9d0a762e4435e85bf174a192c30692d70dbe1afc13c828b17262e5c02f82f5043e09543b58723257e11e45d192ab17160bbc16a8417088a28f2955c4ef0dba1b5c07b85190a2a13145d0807f08521c1408192ab17194b5696d8b910d7a16fc5d2864b0c1a1afc22784b5173209e41458b93172e0bd410f82550ed61c8c20b8b8b00a64b5296dc5bf174a0a145cc52d98996113a96bc6bf006200d401d8043173a2e2c96ac44f1cc6132c5cf846d17454b4e96792d1964219c45b952cf8cea19bc59145d98bb22f742ed85df18554b362658f4ca5971afc964cb430cde2d02963c6dd0dae4b162e185eaa5871acc36f80cf2352100a960c6dd0dae08142f552bfa57e30746068475051e2e7295fc4670902303c1478b9e9edf1b147b752bd831a0a3c0c74a4b8d821af435f9111149608f495dcb4d0abe2dd295cc5650ad62d0295ac04d1cc53f9635f8e628b7f4ad4958811d0dba1b7c36b86bd0d82157c7f28a8d170a2dd40938a210bd617c47a385bf01ee145426284cb22da4ade3398a509fcb) (ReplayFast.packedGroup 6 0x140c3818c7d0c3a31fc181823e8e07140c0ae8c7909f631940f282a3047e0bc417a931f18d908fe8c8860d0aa631840f4823f18e24a4475a8f9b18d61c0c631450382ba31e4632855318c207a48c8860d09be31fc11f82578dd631c211fc36b2096095a0aecc6509f6154c63081e92322183403181e501f608fc63f903d0dd631f463882a306d6036c0ae83130e8e31ac212ce31125908fe6328c6103d210920f2c1e50f5231a411f8c79252237dc6198c651b5e31ec101820503fe31846388c631f860c041b5807b25961e242818eaca59736bc63d82031d7b3184725c17918c936be6fb8c33047e31e49488daf18ea1ea463481e501ae031c26e8e4b02de012c03a8c67003601342318c730c1a11ec9658d492629392e11f8c791bee30cc63285dd09ba4a443d48c6900be07947258c61040207ec6388c63060201ec060876525ca086a725c23f18f2137463292911b5e31d43d48c69262207f4638830106d63af43068f9718ee01fc72553119bee30cc3d48c6926220bd4989531198c608fc63c84dd25223e6a987c48718f13ab675692e5880e4c4a75ec7a918d208fc63c9291259607941808ebca59708fc63c92910f5231a403d80b518c607ec0fe8c6104b231c2948c0ef18c941266208c769d8b0a3c9254dafa64a08fe11f8c6d1bee4c44619423f9bee30cc3d48c6901ae031c28c92590b4236bc11f8ec518e231bc141818718ce31841b590489d8b0814467423f82de1ea463482f503ca035c0638c6f030e08fc6304daf81ae031c28c92590b421ea463482f51d8a31f46fb8c3301aa1ccc03a804b2596006400d803118ce087c6d782550ed61d9c12082c9059631ac16084d30cb2196c63f862b0d2e2df26d7c60d0c2636bc63a4ec59bee4bc46194df79bee31c410081fd18ca31847e18ec5203b372c3fa4ec5891631f46fb8c71040a31ec9a081fd18ca039c80e8c751d8a318c03d87a918d2017c0f2871d1d2a319c94880c09d8b13ac2718c7f1d8a31da948c7a918d20bd49a2501d9bee31c40fe8c6300f63194073820518f608046308fc32682122c63e87a918d20794273901d200a372c636871d1d2a4d226fbc48b18fa37dc9874ec5886a40f26fbcdf7268e318463280e7040631ec0f284071d8a4d1c6308c6501ce07ec631807b040631ec3d48c690602017c0f287610ebe39943f392e509ce31fc9488c748f071e0c3398808a68f37dc3d48c6906d60c042458c7d18ca039c3868f23268d4d261408c66a68f319c9a2c28118d94d0e0738c64a68308040bd533f890631ca99cc233058d4b9605880bf0f5231a40f284eb18f6080c1028ea318e13c3e16384b307523c3a828d05118c94a4605880bf0f5231a40f280d70b5a138c63b84351d4607ec6318ff920761934635822325c91ea699c8df7266e1ea4938c0ed18c91ea699f81e501aa31bc13b827904d630cc63e8c6700b64a443d4871f18f61c2c9a08c7105ee3fd463b8c65080e35fc3c1832318d60b2463f822d24e14d0699f873f03ca08040fe8c611f86056299fc71725224ce2191c2f906454a462458c7d04ea09bc636929118cd4cf67d68c70a62b4c5463e47a98406081463087a918c91efe3ef87bea67709e46345339a65230ca99bd32f18d94cce97f8c7c8f534cbc9998c7f186631c40f28c6d05ee4cd41b487a8a66b30cc638840705ee039c9808c671d2e0b2c6358d9508ee31d2999cc3301ce31c49978c6d0d2e20243c293011cea4cc674a8c66a65f09c463747a981ce101c3d483e686471a5c191532d85ee0c146368c7f01fa13cc752532b84f611bc63e532984ee31ba987cc6d1def0a2c6374e0d9dee057212cc1f500ba0dac67c87311ce21db4007825899f300240058cf89bb31a6407882f1062a0c446348c6b1c1a319c72b8dd9261d335e03e822319ad24e61788309061631a4638822306d609643a28938a64f31fc06484df09d213ac2728c7918ea31ec63b929f1bbe16e46db53238c4e31d49918c3301f64c962368c78a647189c63a861f1e2942763758c7a9fd31c5c39f815c9d3305bc0bb816d18c13a1e17982cb1d2e3a647434f1588ee31f26fbc18118c91c0e1dd8069040a13ec7e480dd06221c0c63680f91fd230cc63381771bee31a479183691e2a31ba6fbc32d1b35326e637826b18cd1c0e1dd858709f608147e48ba90e0631dc2c4909d0f32196c6fb470399360eec2c384fb040a3f245d48702a03f1934163470381ba017426c807f01821d941dd808502f2177c381821b037610147f690771f6a005c01585f72319326e02e8f97232231dc0158fed02f206ec3814425860603ec2128c7509de08fc64d8611263108fe031876b0ede39943b38dcb02ba05641b58003020e3f0c6378c7101060a0c0fe8fc918ce036c635830b047e31b264dcc9b0f834c24633442581f60c0c30a84e90f823ff4213845b18ee31cc21284ed0982013480f47c18f7e1f046e58e3102b24c860078254a63f018c07c80daa63b0ea40dd81b0a63707ac17b87e69d570bd417d8c6d1d5631aa7dfce531f7d4c669788c7ca62f0b2c63542e189ce0b8463d5315851a31b2989cc6d26230a24637530f85960c82986c37918dd4c2e2348c729f5b0dd46374eb580fa3eb2706c47126151eb62608e0c85c3138426d8c7718f2021c75a42c38d2e184417a82e100fa01ec0058c6b18c6)))) (q (q (q (ReplayFast.packedGroup 6 0x7c4638820b1866319440486970d3231f463c82871b5a319c409800c8417154c97a41f1862231ac1118c8f1f8505860889306818331941538c7f1d72044463181e703e2082c63b82a718fe008c00f81e502c2036c06e83b518d2017c03d8303020200ac01480c10e6a1d3c3f08eb50d0a31ac3268f0e83e307c463a8161005610ae306846283e30a9c63f8023003e07940b080db01ba07c463883b518d2044463183030c2a13a4215420b854e31fc011801f03ca058406d80dd03e231c41da8c690222318c18184e5041631d430a842b98ca079c215420b854e31fc2728023003e07940b080db01ba0ed4634805f0222318c03d81130606378463d81f3041510ae03d8dc906d24bf2153c023003e07940b080db01ba07c463883b518d2017c0888c6300f60454089830300562ea437586bb18f607cc0fc8c7709c6082e2ba80c10fbe16da0fcc655209905861da8c6903f2058463584d700be0444631807b0606082c63a84fb09ea13f463d8c7718fe07cc2ba86510e6e1f1c153420ba64a07e40b08c6b09ae032c0f88c71076a31a40888c630606008c2778ecb09e231d463f8c7b0c2a07cc75a41f9876a044408a92911f3631e427884ed0b2a07e49a18c3283f3318c9488c7909da31dc2788c7b0aea13bc63f8c6503b203b463681f9051a18ba0fccc6501da31b4634929118f213bc63a86151426082c13f89c7001a319a0b0c1f118e20584637837725ed05860b084f509da16ca0b0c11118c601ec18184d7076a31a402f80c10e9e1cdc3e381f9019607c46388101002e00a463b842b058e0ea449f8c7b09f613c463a8c7908e230cc97e816100e910ae63b8c7f09ae01ec181805f0e6e1f1c39a87e10c9a0a9c2ba8c7b09f613c463a8c790c2a10ac33f8507092d0a9e26b802b002e126c24c8429096a114c63941f989ae040401484fd09fe13e463a8c7b18ee15d449f842b1b5d07c61da8c6900be0444631807b02260c0c080802907be07c40fc8f9b0ede1d3c15384d709fa13fc27c873718ea31ec63b87c70aea24fc21583ab0f7e126a153c76f0e9e07e47cd811118c60f7c1da8c69022a044c0148ba9054e18347998c750efa19b4635477d83e20c0c080802b04460eac75a8e57034613843b5857318ee3994259864d055519b63438cce854f00ac0fc8f9b0222318c03d830303e20ed4634805f022604547f887350efa0f7c014901f199e31ac11182a70cda39ea80fc05f1752193435d8657203d413625984af0b36163a80fd16718d53fc65d48ff118f6138c63b85038a061aea7f8cba90aa631d47f884e118ed3f0e2a98c748edf00ac089811503f2044463181f100f60c0c1da8c6900be3e6c06084d70ede0f7c0148ba91f8631d42708c771fe2183472b8c6b0cb2333a7f8c6951fa7195435d4fc397523ccc4b44f9b803e008c0f280dd2522036c2798c7883f3044463183b518d2007c01181e518fe3e6c06e929101b631e427784f109da31d463d8c770aea07e23dfc64d199e31aa0fccffd0f7e07e27cdcc7f0222318c0f883b518d2017c03d83031f363ae406087310fbe1ef47e18c750c2a490422d4fc38222318c0f8802b0aa631ec7f88f2918f13e6e3068c7f0222318c0f883df076a31a408a8113060600a45d486bb0bee333c6358eb51d73044c08884eb09d231ec6f08c74999f0b1c66782c0876b4c341da4eada65611c461943b5822a044c0148ba904ce0ed463a8e758c4a1aea1dac115022600a41da82669b5f126c1d4901e876b4ca41da8c328ea331f41378c66876b2ea435d861b1e290c0e01182f1003e07941da875118fe00a41818e7504ce1a2406d861f18fa36bc63a846f18f203ec755c477186539d6181932f18da0bdc99e4daf876a0c0c5d48daf18ee39d43a88c7e9ceb00a47e9865522ed1d463a883029b5f0c0c6d7933d06920ed45d4830505fa31fc63586570ff537de00f802301f63ae26d7c48d076a0c0c178802904ce3f4c7a543b586060ed463f875185f24cda1dac3b509e613f42d9cc7908da31d21dac30305e2007c01181e501b64c8c34a4303815e0bc4080802b002e007c01181e518d20c0c18082f505f631fc6388c6d18d61ea463c85b3263e31946198daf075243fc1dd83b518c61d448268c670dd61a5463d8df7022a14d463084b302ee31dc74a910f127d37de5d48f3308e231d23a8cc69060231c41818c7f213a31a417d8c6b060631fc32c8c77060231c46d783bb18c60ea400f8c650f5231e405f80bb020217742ba893f0ea21f8c2d74daf98d20bd463681e500460bc42d9830118e2007c06d82fb18d60c0c63f802917520b1c6f28657065e45dc20145b398d20c0c63f84f918ee13fc63d801f0f5231e417d8c6b060231c405f80bb05e20404014868d058e0ea41dd8c630aea24fc3a887e30b66177463247a9860631fc0f284f31d551e9e32b86ba8a0713e432a8ff887cf07a4632406b98ca07a41b480dd018631b40f2806b02ee03fc637837518e24cb420383e70f4e39d41359330847f184c1478c7c801b31a410f8c75191e1dcc3b687c309d20c0c30a816f00be116c006823f0a0631ea11fcc6503da1cc40768c6d051a08fa381c30d1cfd140e0ae8c7525e208fe2398c7c82bb4c640ae842d08fe31ca0aec4fb00c607948c8815d18d2188463e82a3090a31e407d922e82bb4644632815d18f2) (ReplayFast.packedGroup 6 0x460d1801118fe0304630807b02b631d4181801f004607941868f9b03e2036c98f80fd1866319463c817709b634ba0f8c01118fe056c0f88c748347004463f815b18ea068c0f8c4f32649068e6369271018231840f7830300f6017412987370fc61cbc732815d18d207c4637836b18e20da40d1801118fe1bac63d82c318d605746348223018231840088c7f03de0c0c01581e517521b9c2db85b50ae615d463b84b3095a193415583a90806104463286e30bba130c63c42c3818231840088c7f18da07c40ae8c6906d631c43758c7b24e207bc181807b00ba094c39b87e3005616dc2b9857518ee19642594253818231840ae8c6903e20dac638801118fe056c63a84e7213907c663681a302ba31a40ad8c75018231840f88c7104a60b8461987f318c9094e636927104a507c60d1927102ba31a4129815b18ea0304630801f0046079426b84db01b631e407d8c330e1a31920d1d271002231fc0ae8c69018231840f7815b18ea0c0c080802b01b20c641898c7118d60dac1d581f104a6068c270857318ee1a3c259401182ba31a40608c6103de056c63a83030c2a13a400882c318da49c4281836b064631c2161c01102b631d40ae8c690c2a03046308307127231aa008c15b18ea0574634861501823184080801f0046079424c801101ba4a4493882c301b631e4636836b09e213b46388c6f18f631dc2098edb0f7500460ad8c7509d205746348615018231840f7807b00ba0c0c39a87371c621f0c008450382b631d427480c118c207bc181807b02ba31a430a8dc88933056c63a84e902ba31a430a80c118c207bc03d830306d23724161c15b18ea03046308101003e008c0f280dd2522036c63c84f109da31ec6e68c7684c3056c7568c7482bb057499942538182318403d81ef02020c0c738415d82b631d463782771d55056e0608c6100ba0c0c5d482530c1a05740ad8c690c4e188463f8c7d0586318c03d81ef04c21cd43f0932f18da1a5c341426184a6056c6348261003e008c0f280dd2522036c2778c788587045c08c8e7482b7030463083e70056008c00f8017018231840ad836b18e20c0c129860d02ba0c8c1b481e518de0b0c6368413080643fc3fc8c7925223ad46358fb50a62046a161c0c118c20b0c61982530c1a0c0c080927118ca05dc8fc908c86470c2c1888c6d18d649c475a42c382b60304630850309360794129815d0182318463281e9064637dc63c92910c1a2ea4637828905060a3c6368c6718fa3524161807b18fe318c3118df8864718341858261062231b46348c6b24e2335a0aec3231866056c0608c6109320574281cc7106d6126e9948c6882bb0c8c61984d704a6007c01181e502ba036c7e48319264d057607d815d18f2137463d449998ca03040bc8c60864703040bd80b1017a094c30680c118c20c0c080832302b110ae6388fc918d50a9e0608c61003e008c0f282a684a700ac1298462854f3c1c07e8c711d4a0dac634425381823184181810109ae13ec27a84ef18f631dc63c81f700fe4a4475e8e4882b7030463083030202056c26b84fb09ea13bc63d8c7718f207dc03f92911ce1056e0608c61060600ac00b81e508c618341538c7902b630cc6fb80fb18ca01d40f4826102de3834634415b84a631b4938802b08c61834060830302f6056c191cdcb211a31a4105c6210415094e1538c790056118c00f802303ca094c07e87f90e063a9c99342a7818231841538c7b06460ed62438c328647392c0ae42a7a52200ac231860d0a620304630830302022ea40fb84dd1ce201ec67c8c6318d2045c73a415b81823184080817b02b5094e0608c61020200ac129830906160c1c6348c7118d6118c30689250e8a24b2129c0c118c20c0c080802b003e008c0f28ba901b61fe498f80dd18f230cc632817703d21e2403d8c63022e0464244881318f907c63a6876d044605861b5825281830c0c080802b17520444089811518c601ec060816103e231fc186831906260c5c6368c7118d631a493883ab00be0a9c63a855318f6140c63b893f09c638fa153c0c103e231fc18b8c69054e0c4c635822306060c3463682550c2631f418c8c7118de044463183ab24e20a1463383b50eed0a9e06081f118fe0c5c634805f0222318c18c8c71062631ac1d58223061a31b4938816101b201ec181810100561dac3b68e650e961cc415581a309c2193415341f186461dac06081f118da0c24634830718d6088c97980c103e231b4088830b022619ec6f086f48647044463180c103e231b41858c71060e31ac1d5830918d2088c0b080d9060604040158e650e960aac0d1864d0ca20a9e2b984b318ed07c61538c7503e231a406080d90056098423142a783e231a41538c3300b6044463180c1062a31c41878c6b075649c40b0807b060613a439a870b06460ed62038c64864749c43bb83230ea10a9e0888c63018207c4634831518e20c3c63583ab18e2319420392710eee09b463341f1a4e2058406080d90222318c03d802b03e231ec27582a71866126463a842b24e20ed224cd2710c2a0ed66a487c0854f058402f811118c601ec18187310f7a1cd471882a718ea1854008cc8f0022116a153c0c101b20454089802b1752204c105c48b18f907c675c825100be49c40b080c101b20444631807b022a044c181802b002e2ea439a870b1c62)) (q (ReplayFast.packedGroup 6 0x4c3c00280dd018a030c0068c3300222ea463281811d2a01b40af8c670062117c70b406b8fb6096463a855318f631b40358c6905ea0034619800501ba016c63281ed0bb602fc63b85b50b6213ac2b98c7f1f2e1a1c6ef406b80220794035930d02d901ae00280c9001a30cc5d4816725f631d42a88de70416099a002c00500bf31e400683b4800b096463a8005260a154c6f9400580d631dc03f825918ea13bc02f8069047e07dc63482f524e207940c38eb5000a10aa0c3c00d186618340af400580be08fc0fb8c6905ea0034619927100b600440f28dcf1b9200141b4836b1c52061c630406b84b231d4277800d1866491c2408c7280bf096463a805f18f201ac1558c7f09ca3e5c63b405f854e31ec11f81f718d20bd4938800d1866017c0d18c7104b231d403484df09b231fc63b80871e090aae0f2825918ea01a40358c7f09ca31dc72684d7047e07dc63482f524e20034619805f034631c47e4932680d70a9c63d823f03ee31a417a9271001a30cc02f81a318e2096463a806900d63c12153c23f03ee31a417a9271001a30cc02f81a318e2096463a806903ca137427584e318f231fc63b83191c99017e12c8c75001a30cc2a98c7b09d631fc245805e854b13b4923426188ee017a0fbd2ff04c207dc63c426184c20c3c635831718fe08fc938800d18664bfc63e86972602319c79a864d0ca231dc3d6933e84c3098412c8c7484c3095c63c806703ca13bc06d8027054631f43108f2884b3003497c4257801a30cc97f8255891231f211fcc6d018308fc06042539d32319211fc00d091630ca0c3c16f02d90036989930925e231f40c38c7f0546018c11f8c7901f6079400684ef01b6319c24d92f118fa1a5c178927118ca184410f82551bb61db4165878518d620241888c70830f4bc463e82a300c608fc63c80fb03ca003427780db24e20c6c6328011062e0c4c18c8c6918d631c4203930918ce0a4c3ba8777054a0da41b58c61030e05b20edc1db0361003611f8c7901f64bc463e82a318ca018c0f28c7504a6003463f84f301b60c5c189831918d231ac6388e570eda1e146bf87c0801b31d411f8c7925e231f49848c6726161ccc994800c84a703ec9788c7d0546018c0f286130c1e31a463f83171cfd08fe97881f7890a31f20edc3a907c5068e63081f51d45057e23a848118ea36d4639415d8c3a192a02fcc6f18fa4cec63e80c118da31bc632927103ca017c17a828f050a30cc633821f03023c8c74a83690e2e1c7c73c8e410e1609540ae87830c1a31c43758e8718f631ac05f904882bb0c641898c7103b631aa0adc42d2079030677b8c7c817f07b47fa40b181fa1c0a00fcc65186605dc00f8257016202f403380ad9c8a31a200fc06b03ca007c1868eb680d700440128015004e021c1518c7718fa138463a861d1415007e6328c3318da007c26b81e501b602b463486eb00d631c42038c3302ee02c405f9335260231f4633861f1d2e2c9498b40ad8e1a095a00fc317063231a43868c7080232ea4015815b18ea004463181170232007c26b84e909ce138463f8c7b18ee16247e984b2803f004463180c118c20c0c080801f004607940ae8c7b015a057c63f825309fe036c0d18c791d8603ec6328c6d186605dc81341a3815a057463d815f18fe094c0fb826118d2056c63a80c118c20c0c0808c6503d211c40d18e49186608fc925415f82b631d41308c690c2a057463d80ad03ee0304630830307ce068a056c26118d2056c63a80c118c20c0c15580ad058631fc30a825918e20c2c1888c6d18d6376472b8c790ee61f0c7fe842718ee36ac63940ad81b20984634815d18f6056c63a80c118c20404056929124e231e463682a7061a0c1c0af8c7f18d61d1c30a84248587098463480c118c20c0c0808319062631c463581f506d63ac2155c26118d2057463d801118c6030463083030202162463b807f05560b0c63f831918e207d475042c385560044631815d18f6162463b857304c231a40ad8c7501823184181861504b23aa46388651062231aa155c0d902ba31ec0608c61020202b4948927118f231b4153830d060e057c63f8c6b0e821f14155426184c20c3c635807d06060c2463692710182318402e831518e207d439887430202319472487f5249609dc61942ab8022318c0ad8c750ae616244008c7684c309840ae8c7b03ee0304630801f0046079463c84f118ca036c0f480fb186605dc0ae8c7b0022318c0ad8c750182318418181011c9201fc2358c7718e616246d541f7803e008c0f280dd2522036c2788c7883e342847da415d83e2057463441f198ca07c4636815b18ea0b0c63f8615018231841818c6f03ee039c15541f783ee068a161c1f118da0c3412982c318c9094e0088c63005600a403e807f18d6094c63b42c383e231b41868f9b018231840fb8303020239240bb924b05570a2461941f1818231840fb815b18ea0c0c080927103e230cc632900b18fa0b0c63f82ab1d8a3922155c02900fa01fc6358c770556196493742c3a4e2030463081f702b631d4181861503450aae0088c630182318408083a9077631c41b592031c6a0f8a0f8d271018231840fb815b18ea00446318303005600a40d1861518fe07c403e807f18d631dc189825389f2196416381af096507c60608c61060607dc080817b1c91068e7aa924308b5) (ReplayFast.packedGroup 6 0x1ef61d2906483471c042d183d51f56068a3ddc5a11d991ee687a834507f2426a3d6c5a30be11ea613190b08f4b3f5417747898b4617aa3c1c5a11ee1071609381c48efb13cc28c47778ed61db43918785082e19c472f477593f619bc4ff47738b9e1a3485047718b2612a406d876f8b9a069a3a8c5f70bf60b1a3a7c5b91e721eb42f447378ab204248ad471f857a08da1d5cd4b0756353a38dc2910e2f0c54133470d833a08341f08e251eca495a381c19d24ad1b3e2928f850a86015c2298433085a15542ac82031e7a3bc2348ce0906d91a162e5852d1ef11a0e3e6915d0ff919fe05e86b5247911162238445162d19f619884228cdb07a410c463d82fe3bb231cc17f1dbd18be12a86011bd600640a443998dfe0f441cc46238b8a185634886ec80d301a48c2400b89ca002a2f3c0190052052a2dbc02d08a916ce0a08131207d16c602b8efa8b5f192436745958e02220a283ced30de106160c28e8b251205b2281c4ed095913a627185db0b5d139e0bf8eed1c663b7a26dc1df009e0772261c25b1c4d12ce08790a68937410c3e84499821606ca22dc04f014910ae33182ed09f2255a213c63d084e191431f8b7c884f18f45c2863d0c710b1601682bf058a0c4c81c44258776161a210c2b5079a0bb2126c14104990df61c5837c88230f5c8c0836487cf113481543e587a23e221f1c3d12426015490a4389867a0e2409d8362876b0cf41c48f7c864714947c292810a8604f4097845f250909663378b5884af096412b8b58862f0f6c0ee425984b2391a12bc66f04ad0c3e36d86e125890c0e2fc845f0c510b8619e83891c4d0b0e6b68d630756349a155c3d7048e3c82130c2e905de1b841e6909f09a1096612b825904c22d72126c24d001d0a9e1f78f1c84c322b42d086670ce22c7212cc6c30d8a1a1c347868d127a2da45588b5b1276170437c8f1d0802036c12c8671163616842f342598d86143c3388b1a84af23ac5af42558056006c0a4425384a6048409189e884a7283c08f8a76847f13b426284b08023004465a8ca5059632c2116cb1f0cea2d92112c6710cde2c62105c9c503ef19bc4e541e583fe1e620edc9af136215844db41a38e0224c20c3c5f70c9505ee2fe912882bf019c0af40c58d824732060c2b50cc502fe01785ff057a02f62528662815b1b6426684d300d703dc051405f879e47fa01cc10b241900c60e18e2e803f0f5420f40118022357c1688d4680230b541668d44801b07f40ec400b88523f32002c4c9200500060028c69265e0034619800118da0be40058c7f04c231d2002cc6f0002001406287a918f20bd4636800d18660a2c12a400b80020bdc63882f318d60be463f82f518d23eb46ca400180020034060800501fe004463b8c65003e31d402f8c611866002c63480310e2e1cfc7208f970c1a4c843fa401180be318400684e509c60042018cc65001631a402f8c61001a30cc0bb80c1000a03fc0188001003e31d406e806d030e000c6398db50c1a4074846400b9936017c630800d186605dc0608c6d0062001406e80c903ca3a5438b871f1cf21c2c01c8c6b1afe002c63840398e3e1c2c38b87b9018231b40188001003e31d400280dd164a3654306862118fe31f434b83210592146c326867c806300041b4803118d202f402f8c61000a03740068c3302f61dc2018c369017a017c630800501ba0034619930118ce31940bb8fe91d29007e02f8c61001a136c27484e718f2004663f801f18f5003e19f922a800301ac02f8c6107ce0002005c2211d0d0006005800118d2003c00280dd001a30cc02d8e29006200e401b81db18e5003e002801103ca01f403f807b18d631dc631822d07763fb47d987990b064bb2000c05f001a30cc0bd800501ba0304636800f080a1c6c00280dd001a30cc03680bf000202b2007c00b00be318400783e7015902fe02f8df2815b0304636805f18c200348028c32801f017c630800501ba0034619807d00f602cc6358c63204a1dc2005c05f18c2001406e800d186631c40fa8c6502ee02b499b800501ba0034619805b00be318463881f500161cc43b68743017e31a41b58161001e249205fc0bf00be318463881f5001a30cc02d800501ba002c3f38717030e31cc0d18031006e076e6338225000a0314061800d18660044017842d04de3c5463a41a3817e017c6308c7103ea0034619805b000a0374005801103ca094c7144187801a30cc01c81a2801702fc638805f18c20004005818718ce068c38b8e4102c24c0463441a3800a03740068c3300220794129806c830f31c4632800d186601ec631800100be31840fa800501ba00440f28177080e3cec74a81bb0e2e06c43d283a907c902fe63880bf18d2061c0d18c73002201f4635822d00fe31dc00280c52422319c004836900be31840fa80dd001a30cc0bd815782ae38dc74a41a3800a003461981a318da03f423e8c788347061c03d8c6300120da402f8c6103ea0034619801103ca31940bb840702ae3a143a381bb0842076a0c3c36900be31840fa800501ba0034619805b0fce1cc43af874304ae017c63081f5000a03740068c3300b600440f28c7901fa31946368e43080e38ac631931d1ce5057e1128fbe817f017c6308c7103ea001406e800d20a230ca035cebd00bf001403580fd00bd01ae0068c3304b231d42a8806b0e2e))) (q (q (ReplayFast.packedGroup 6 0x15b457242db8bc205d453c804118f2219412b87af04260b6c12b8c7914f2010443281750bc21ebc3f2d1c711e11ebe415894f16c2067434e8abb0d061eba34ecdff1c02323a2f0c17514f2010463c886504ae0f342f08ae515ba2b5c3f287b10d391f9628f878d0f9a0d6429e860915d51a7610983cd0db6102c1ef86ef15e21a1c3338aee8bc31b6c6eb878b0f2237d4736875b12e606745b0821305b7375c3c687b10f221f9436d82db08160f7c3788b6d0b5a1a742f04973a3e241e41ef8b612226447a0baca7900820f6c63c886504ae0f5c1e686e10db604740938907042605d46778d470a420f7c3778b570d0e2d52483cf8516891ebe6eb87910eb63894106928e8f371b4478d85568b5f0f843cd8c8e84af0f6c02083af0db616bc12b46838dc21b7c19142578db60f5c1ed8a7900821a0c3d782570ada25ca12bc6db07a60f341ed8a7900821a0c3d786e104ae21944fb89f313020ce41f085631c224a2c50848658db6474a3d7d1d314351a0e1ed804118c60ebe510866f1449095e8e98a00808329e41ed83d304ae01042b589f8808315ac12b89e90f5e010453c8c7907b60f5c1e683d315fe06741d7864516010ebe483882b06721b2437086df0db60ebc57b8571134e0c8c54e86c51c450ebe2b886c9134e2bdc2928f850a8604bc0db836d0ab23c6c5978d2108ea30f21b6c42d18ee118a12bc7af13d20ce40208c790db6375c3c58df51cda0db42b583af04ae388a1d7c56b14f2191c3228b7284af1a8c12b819d0d060eba1b6ca7907b60db42b5856514110db63d7804113d2248c16483ad067229e41ed86e10dbe15ac432836d13da388c3618571142e0c8c4bc4a0f882e393c72f49e9879a29e42b589e595c619bc56f48ff839602243d9c12f07ae0f3436f924d127a31c411982e88f5f29e41eb87978ad61e1e541866f15011e162b589908e7731d40da81fd1ef91c4e33789e88e1319bc52e4705a2f600bc2ff8ef08d3700549334683a3fa15da327caf90cde2bea29ccaa70cde2aaa1b6c64514290106370811d06da3e1453c80410d922bf40b3838f031d14868fa840a86db04743648a790dc23e1497540418dc20f34020811d14f23e148cc404194f20f6c1eb83d3008229941b68041023a1b841e98f850cde2be21b6ca7907a60f6c020811d07ae1b847c28a6515f505d6370928a80830f8419d86c5023a29e41ed83d70dc20b247c28d490f3a363c92b8041081622fc3d987af02ea24e43cb874106da399417d82230552199c32787090a7231e4290819d167914861ed8a0e80830cec36283e11a921e7492b8cd3020a363c3c686c902fe06f4290836f0e261e5c40687b30d961024076869b05e60c843c287870e7a1d9410c856113ca04a402090d08a4306f40bf810500fa1e3402e91dd11fe1d0439d87671dbe444486880410442090438281290c0614843414d4987c20cec36287950f6220141b6836f0816102436591dd01da0bd43a3870b0d360c8265bc4f909590eb636283e1067632dc1ab8e230f161e343c98e6d0f62445492b840b08120bd4669810702f203b40ac83ad0e8e18ec72c4cef94c633bc4fb45c38b864b9a6a3c19d167e049c53f4aed95da19ac566411b82d2046a6a2cacd0cea2ba2697c66f0ce22b22693c6711615342e8c88e82960706740938b029a0306748938dd699f317948c9855899df049c56b4cd780b2398a667c5c11da532d61218249005d0c7e076831f24d6086a652c5251f3d29e637086db11c127ae6eb820d23ed265e4cb89eb0242047c53c49979382260409389969937046c81f409181c20242647c3e124ad31fe87e8df1036130ee3378a70962715a458947f39a1e33ec6858cef0fe630ea63ec3730ab1279e54089e70426299a5b8c66f0cce2dc2581d1c703892b568458b0295a72b544fa812714c12b16840875693bf14b42e58ad293af2afc3348ac4939f273c4ec866913bd273e337866713ad26d64d9866f13690c063688f1b0ab10bf618082fd1a951f8e3f18b03143208344e74c7b8a5a2b4e5698f9c98f3172c63c4b7196e22e0c2b08b4898f314b437083db079a1b7c7ce8f3f1b7e488435d4ad39e7e155a3a2cad315be158457543ada4ae0eb449c87451cad31de2e98fda98eb045c0db4c73a1562daa638c12f027a00ba49dc1e712750616084818482c30c040b0495388de254a637c4a11e9d31b61e6906a98d70f548424c69918e46da4d7c5a3135d319e07e877c98cb1c0492f47898e021e22631c3a50da531862d2914498670e6c86940cd819a4b0a597c183165d2ea61c5929696fb17dc9434b6989da3e625aec1bd2411019e033920a9153168445446238df2188a5adc5991ee52c7603c92529637149493a41b983f606e2558c0f72599284e2cf854a93ff0fec87c49fd82063d224e3c3cf2365164e2968592936f137c89d49b18b4646ba4d7c6db235926ae00b8e9a92fb0d1c87748a98e0222a249fc5251c0647a40d9493d80aa385a49dc0e1255524e60f79264926306244b1492d80a610bc2648452924b038c793488383fa3f22404c1791dc52006400847508da119c62b48019002120423c8c5a9003361c2438c548ffb34046bb47f5828604cc81f47e38fc6083c10a89fc8fc725f44d547df827e3e12367c6cf0da11f461c590328f87166c6e947c1844e49ba3dfc265046d) (ReplayFast.packedGroup 6 0x49bc18886ee87270e4c7284ae3872239423e8c3ef0fa12b7e2d088ac95bb0284176438587a20e1256bd2950bca3e0a568c39d1ca127b61e689ec95770ad487380c0956b469407a83328a6714cc1dd923c8a6712943758660817b3de482f86b50b36129405e8f370b2112ae4918533095600ba05fc92308a648f40d780be955b1aec552c9231d8d2a7609685bc95371a1c8fd45bd9246455229ac6870dd906c62cd84a51ef216446d18535036110ee2de88ce8863172c2ab41e1856216a405081e1086210ec26941e192460f3c4e3802f077607820abc44b23d903a60748156950b248c0a0918295031c0420e4a7f8e02108a53cc6fb0845234e2d088d294a7294c1b24a6b94d60d92539c6bf238529ae35c8c3694cb16647c54a638ae6068252ec07f00f633ca529c6b90a9128ee0a29104942f07747ff81d888b30f6c22c4a118df21bba504c3e1081527e60a283d924ee1ae41b049f78bee1a1c31849f380ae44924f6c2b51ef60f0c35986b70dc61b9e3738f62912f149c6c94397949e19e459542e9a1f640ca0c8c39f0cf9019644b8c5f23de3632031c13f072e0ba4031806503210ba609f83e51f461ae42a385450b4a0e5c6fe834305d21afc908836b0d6e1ae447389538cba198c1899260912f3a4c4a98c5c85d30d047d1427386da1562132c6d70dbe108a118c4f5250508be5bd85651685004613b804d1fca10b4132801108c60364133822f046221e42db401193da09cc026827b04da018c21684550c4e3f9429289eb025e379c017919b010a0204151866505d20044594889693db01347f2842d00ea030c06584630c4a097439d89eb88aa382c22949e980820bba4e1d0a108050996026826500ea013412d842d04c6282c29891911eed0996216804d1fca018c06180cb22f6118c13286251339270603c807f192526e635d85858b0a13dc8c949a59b2215224ced129236126463338b82931f31c42a3497f8d7614ce29a8533005d25e65638b1107c22bc24b9c6b51935253e0c48d80920f030427c8f628447088c17d82a891ff2d74887803491ef17fc159865e90670f3415a82ea86d70f5c419416183ea0dac825816090cb021482d482b83fa0ee487e47e5818e035c28c47db99f2488c0b385fd126a197c1db92308f9f1afc78447b39a1636fa39dc06300924a62383cd830e0e356a38aca510cde296234ec25312fe049c4ca469194a6296431a8a508d0708040b6417d8d06076201ac03501ce05f40364683999606e22f0c0fd0a3116fe37d83ed003d0e161f7838520650ebe1c38fb686031adc31542db814242e212bc257165a19e452842578cee28ea104c6770cea48d20e2c2b30bfe45aa039c073052105d61ed83ae812317fc11b404181220f6c0208175144a010404883db02ea19bc510417594f2010463c809105b6095c0ba83cd038a2b943708209168a0c0408e890686032d840ce869d1bae2aec3c8875b1c4a083480089d284132d840ce86db0a6e049c8e7878b0f2237d4736875b12e5071663c8091008207145b3804118f2024418081c5838a06740488041079a2bac3378af0838b095c10482db0426010463c8091079a1b6c0e287570ea61d6c6f68df50f6a102c1ef85bf223a384a2dfd1cf15b9082616d8213008231e40488257079a082459f8ad7033a14f41e683db18f2010404889c105b62b5c2df838f0e7633fa2dfc5af1559082616d804107b631e4048825702ea0f5c1e686e10db608242df85e10672047c29e8e1107c22ad22f0c2130bc2067455a8f8507c2047466d45e18a4a084c7c2811d0d3a26740978543036e0db42ac8b2f0bc1193e94587e48b7f1b840ba900104ae082416d804118f20244601853d0b6b2d9c180c66f16d908261e68091008208242b689a484130f34048804104ae05d43708209066e400454d42098dc23e1408e85250a860f34048804111f223dc16d821304ae05d4800835715361e44847875b063623fa048c17507b60f5c1e686e10dbe1b6c1808209012115de348840a841315b4104453d823e1f92104c6db0abe381c2df409198f229e41ed86db0dbe1b841e683d702ea0c0416d82570592024459c85671c0e270a048c6db0dbe1b8418080911c0e2b442b3899e81231b6c0488a091c0e159c4bc40918db606740488209023e381c4dc42098db61a745528faf13d626e2048c19d0a3e049c58191cf04121e2c3c88df50eb61f3c7ab85771ed614f427184bb007e02442da87db0e410b6e53c83d305b62c043378b0485b701041e9864f16220f4c02082db0c9f157c36d86df0dc20f341eb83db02ea0c041e9864e84af1b6c36f86e1079a0f5c1ed817504ae0c0453c868286030c0438a46838db636e41d286828f5f06742d746838d0615b42b38a728d0726442af898e86033ebc2928f2506021a0c92691908f37067464747158a4a3e14180868304aa4642341c5250f35178668184751871095e02083d717e905d61eb86db02ea095c2d685e10dd9095e1eb804110ca0f340ba8a6304ae31e453f819d07a629ac53c8a8504261c5436d83df0dde17863438a8882eb0f4c020886502ea2c4416dc66f161905d653c804110ca095c1e686e102ea178429282db15ca23dc47c82130d062a6c6ff908f0f220c6c2b6875b134a072c7c280890f66150a341c86500820f3416d85e111ee23e434189a514f2)) (q (ReplayFast.packedGroup 6 0x1f8e3f1866912f642ec4d48ad492f727ec4bd82151429215e3608a4d07ae091c42b839b246e239c3dd8b709ebb1be478e85c1199e08049104f55813241ba7a7c01b1e93027c02b90b89e83467c6df4f358d6e3cd464d4f3b85de3cec1764f3d95ba116479dc325058d3c7e35c835b1e3d294e1388e8890af215c52688e707ae1b043dd92e890af2934473849310ae0dac7d281470d72055c64d4857892616941eb824710ae3cec529814706b6316a79dc3d710ae1b04225844d19362fd429f84109e731ae4295852918c60d8a492c079124908be364822e9bef174c6fb4e839b063a0a79bc3d922f13cd622f86309e670cf41c3826306fe1b040b4914118c53c9e125805706cd3c8e35c8f1f98c23c4278dc6fb0c2a37da78ace4b18c60d9a75cc02b08be3ae2788c3411c960f9c64d4f0f8ad615c494743fb87fa0fec5a24cef8736326c6774f09872a0f4435c852b0a5216f2783cf0d1e0b174c67f4efb87da37e22e4c5a30b92042c931423784ba08da55ec667157933be67780290b7937de37d8df685cb0b947d84ef78df63bb2611cc2313b13bb63e788e6953b0e6c1e58a9d23410f96125813b07c9265653b8569132908de15882369dc73d0c7f14edb957215845554e2b87a60cac7154b79903e25ea5b8c6c916e23b1c3348b5396a615845bc4ed39506158453b4ec79c6a2dca0cac1950212064a762c33715313b0e10086f09d83175437648ff8aea23fa75ec0190486478a749c0db1e3e17542ab482b96823a4a0a9c82b03fa054c1b04e3f9d1e092c1228e3e8edf1dbc296916321e13ae6297915a9d6f1ae41a1915a9d1f0f6479583670282326a71fc3d9150a326c1b04df1840a08042ad4d878682361a6c4cab105dd35de9598b890c8a38fa62dc6bf1be131566c48e8f18aa11ec62d4c4f989e314423b8d769d6b05340004b2b8df637f40c8861519fd110e2218b2a9d6715c42b289ba9d63117c64d4ead84da0a0c1bf4eab8b8a036a754c32707a6107a028c05100aa078a753c29b06ea0a52430c5cb0b322182751c531237d3a862e58f4096ef19e45384b43a55a2d0c2b789be969f2ddc2b08b4e9d370324788422f8ad608ba1d7ca85075d37ae6f5916e9d3310042e386f09d2f191483f4e959bd645da749c9cd0ac226ea743c5250ab9136e26d80a724c51dbe296876e9d0b481c3304e8396521aea2c6c6b50b19081e0b582069cff1afc29386ba9cf7397c0174e7980921522739c3ff01b50fde02782ee87eb0fd41fb80da9ce301041764c399cbe30e2725c1471c9539962d28e650a8a150c2258c709ccb16942948b2918e211342a54e5fa4da151272cc20501b50c0632283009caf147461b4e4f90d213fc82a4e4d8cee278a180c6c9084e191c180857113b10c06131863302ce0e3c890838106021bac9104b478c762d1c4ea4e4b826a00ba722cb2918e230da21dc5970875390e2b48b4a968f15a45a341c189fe07021f5c3eb07164362720c6c9084d38fe323856b16e50e2612583889c6f2dcc3398a469c6b15845a54e2996fa378e6cd929c96630f348f045b3872a468419f8b31048a092c71486c1096638d46b685b30bee04d40968de29c6b12cc35d4e338a5e35b26f1c33f07922cc41ca824b1bc64684085814a9c63026c2294e2f823a49da715c39f14fd38a619f83951f4938962d085f09c2f3e74296919f0aad38461ed8e0d814216a40ef48758b3e21d2704c32b247e41f26e4cdc9014232f2700c701003d31ae0938e228d170e54619836b048e0cac0a0829b18d601d2062c5a10189068e24881a30f111a26344868b01b52596344896509ea3d2a444c8890af537f61cf8f5c9bf344cc3774df783220ba26f9c5a51ba537c62928d6c9bc316644ef4323864640026efc325065a036a6edc6870de937666bc84671ae935f60d283269ae3174c06d4cbd8b4e078a25fc4f3099d12de65e84bf097212dc65c44bf9ae212fc65d4cbd997a35f425d8d729b9f0fbc96a8cfe8c2b174c30a4dcd87aa1f426e4c5a70a8a152c294845300a6078a6dcc79924c531d62e285c707e231d26d7cdff1b5b04746784da3a49a114a56ec3db15b936563258d8d852e36341494d918d2a1bd26c6c0f900e9285e8cf81dc9363169c4d88f6d027244142f885eb00a6132c2c38a169b0f179c1b24d0b8662342a4d2c5a32041248e49189a490cb248c43242e992460ba24bfc92312fd25ce4918972933b248c4ce498f9246263a382c9230e0924f6491893c996b248c65a4c71924631c23fac9230fe91dc649187709107248c44141a39246068a191c9230645104649184108967248c2594d83924640fa6b6c923228d16ce49185b29ac7248c7264d5f92463efa058c9230161352649190968383248c0e04d4792464632685c9231d652f464918bd09a07248c90e42b792460ada193c923064d33fe49190fa99e7248c8e84cef924648b24e3c923138d04ae491812a8b27248c2c94cdb9246466a665c92322e9326e49191809927248c8a54c79924645ea63ac92322c9318e491914298bb248c87f4c3992463b025fac92320812d864918ea696ab248c7e44b4592463f8259fc9231e092ce64918f06965f248c75b40db9246036a017c923005d2ca64918d90960b0fe478e4aff867e0e6c7d24af9954a3d8a57bc20d023e336a577c409053a0c6c4254ae5858e) (q (ReplayFast.packedGroup 6 0xf8c1258e63099e1f943fc43e5874611842f083a308c20e341ca83d10d820ca4198832b01b643b41f2835f0b620a044c643e58b66018c1d1839507a21b0435c86b700d24984267898d0c3a3f1c2cd85cd18f50e8e1c6883d0746018c1ca83d107ca0d7c122864b1b3e0f441ca83e506be0d849758fa5066201541ca83d10ffa1a0a1f2c39507a20d0432583e50df6106a1f2c3430d72456c1f283d107c6091c19886ff0ffb2f7c52646ff872a1a0e32587fc87c70e546e8832910010e8e1ca83d10746091412583e306c21ae41a18f1b22b50f8e360835d096635b4096873687470e541e888290d720d0c8ad8df70aa90e360318395107a2822031c39507a2018c909833d07c61bfc1d186d1071a1fac8a743e380c60e5441a833d0d8210dc1f1921307a20aac12286831416464429889ab0aad20d60318395139e1a0e1e89213067a098c79982e106fe1fac62c885712e1018e1ca900f0a221a0c1948063106a3c54125828118ad3ade77a8556906b1a0c41e8eb707a20e5478b8245049620d421682810a221f7a78bc0630d060ca478ac3951003192c4004eb780c6273e288864b0fdd200641482970682099a031c83d0d0614441ca83d100c6117c40089cf089e26324e7c3d1107a117c400828104ea05741b388291e6a04ec9754801939e3bc41a183411e29018e0318511072a113c232406387a220f41ca89cf1de2018c75b46838a220e543418801089e192c3ef4dd1872a192c14d4801907a1a0c288839507a220041b383610496113c64d845f08c9200641e85110d82200402a835d048a12cc6b6812d25d520061ca829b0522188438bc44f10011a0e1ca83d10e2e0d9c1228f1707a20d9c125883d06c2326c22f834300c63744137830320661bac3418e869ba30f441b080632066326c1a186831ba11c5e1ca8f5906820d7414887171eb2051c41e8c9b026a14940318f729eb304d40a3883d072a0f441af8c5b048a3c5e3258d9e80d33c9c0344f098be217ac07e92489dd33c7c1b24c578fde3ba44c6c98d091611fc2428c569c673f747fd8a1c9b1717dc62fc7fb1c6600ba62cc5f71de126364c6848108f2317a4c6cc59090e362a4c1c9831482159c4c64ef581ae3aea6f5c02b08a9374679a845f0dd63a1a506c8c7028a28326ddcb290a8d367e14c87178e2e1062253c4a71895360e3ff829e9af7278432189da9ae714443f74835993620d2669c5a509a531561e8832b14f131461e88c4f84fe29e2626c087094633ba5efc51901a213cc81c8cee8c27373c34683f30b8a270a308cbdf0c22184c6bd4bdf9aa6183c6ae43a18dfe0e8438d44a79aa611c46ab4313894e197215fc313057d2eee32f8661010e2a92584c05708a9052e015801b02952b9e781836695c31b043ff833f12fd297e27785e088370a6438b841a80cb3154032471b8e36106a50ecfdd1e2d286627885ea93af374462947df8fbe275c244847b1899275e629847d1ae919f6380867c8ffb313c4eb44658ffa11946cf8c50941b112c7c44a098b4a0f4478491ed0a8a112c09a8f110b790bd610f82f51775275e6298d8108e235e24e7c6b70bf217ec41ace4b06c114162828b3688cb20d42328c4c8fd70d7c1b080551b751f7e6c08c51090635ca3bcc7eb0d951d3e3a78ca48ecf287c0ce8b648e8b3ef46c18d46860f116456e8307267106ae7508b33094206ac017419b8336275a1b7d0d7154d066e52688e70ece066c1eb86c10f75066e3b38a0905921d144e7816f0fbe28647cc8a0d0d8a35dc36588030f2620143ce8a1d15c20cec1f08c8f1b1e47941b78cd30336088c77a8778943b35dc1098f6f07c22b9a50ccf9d0ecd2836506856114311d9e3a28a89066e282447386c51aee388c52f8a1d024e1d9a52fc6c51aee2a2419b8e231447047470545978b2e3b32218c52d08611f7e5848745949a239c02089cf0e8a1b043ef87bb144615845ef474594be282447386c520e635dc36588050f1a1d147ac85a1144637ac5444a5f939e297c57f8f5994121b146bb86cb100a1e3483691f31511297e4e78aff11ce35dc56f86c50d9620143c68a230a4a16942a2856b1eed282647389cf186635dc36286cb100a1e346d78a888e8b010436286cb101a1edc402879d0d922824334874507c23d647b7823917a6279a504c6c50d9620343db88050f1a14942d28545023a37fc3348a5f13ce28223efc5a50fbd3e7e29291ec98d70cdc6354f9d95fe273a7cdc3e1191e06f47b74f99827e0e6c1b54f8b86960ac41e28dd509313e267888360939f15c44e74f7d8d8a1b2c402878d1bd53dde08e8dff210d21be4a48f5b10dd3dce22f915a9ac3358466d82ce9bd74a2c6ff469d9bd6052a129c69d04a626fa6b8c5a311592d262ea8d708ecf41ec5a442418ece09027b6cb2505212c06184826693530b9c1778b25247d25ee4bd90bb13522c02788c6b91e212a7619f8a9c8b671ffc2d94e998df24b126e7c3ed1b9d07e635a81f89a931c043d64abb879a2aea637c59b18dd318637c8e98938301ec4e047778a52318217ac2f50eed10ae215865e993300ac81b4b71867a326256ac0811a9127fe06a89fe957b07cc90f47718a5a1dc22dbc0190b6d13a60f684e8942b14b424d443d81da4c6a0fcc43d03f100862448020808b01fc02249fba202440a15bd101056d275e4eb866f1579) (ReplayFast.packedGroup 6 0xb141448a6b1ae50b1603582ab07ae091c1778ee31d11057e2e09172827f2a94162802e80e701cc06d406b86ba0cf40af882f027e057c035824506ce2c1c1cb4367971220e2035c15f06ba1b245c48a35027e20e40358396827f0d7451a815f067a0e2409f8e1d06c61b84122854b0a8a1ad42958f3919b6021420d425f87fe097c1bd415f949a0d74180833d146a1b041b387ff079608ac8d0824504960fe487a90572376042c0af89fb086e1faa1b3c35d067a28d436083b5118e05ec283835d146a0d9c011885716e10d9e1ae824504960cf4360899d18c61ad40b485570b820d9a463c3b506ba3c8442bc6db0dc223841b343b586ba28d41da82e102ce09b40c947eb84da09bc50e43b587120cf43608f81025a0ed4170816704b6366c3f58bbb010e1bac6df866285230dfc82382908fd72a9401789350fd520be62c885680d73e0409f81471e42489c19e86c100d6392c12d8d9480d7112c49a8cd300d63d4233fc82f1601141e28383968357235c0d5435d94f20d72283c3d90b523d4c4c4435d86ba126c71b8561147a19cc5a5449b8cde274c33b8561147d10c6647867f1b1d0d862e589df08621b64761850686bb018c0cd8a1b146a126c4b183d90b4e051479b8a3b118e0d84793835c92c7018c0cd839712c61a1c3328c5920723c424b1c3970b4a28d44b1813f0a463ce42a2496380c61b2451a84270c9634cc4bd89630e29126e031819b14360e5c2528f8f0a4e16640a2849a946b28d41cb4b0b8a4a1b041ad8135028e2ab251aca3500c60e1c0cd839b1616169436085251c1620e472f835b026a2ab2585cb89146b28d453ccadf072d28d61cd882b07361f7a519c6871c8d18a62fe8687086e18c413786289437286c360833f0ffe05ec54e496392c6084c4e94a1b870a286c2b789d2943715bc71b49ad850a09ac5be47158e2a19cc53c4715946a19bc519467f853a065c33f42158e2a26b410a8a1a960f14940ab8e4b1c1508d65008235150343ac540849896032a9473f4a01878a291c24c49ad935a1c545004a8181aa0b045234a7f8cde264253cc677161529665bf8b8687430e846118569100108de2fd8236948f0efc0fe83c494171ffc54285f7141528e67cb8ed70cb928361eb82ee941328245284a0b84ba1c7a344c33f0ffe17dc12390351ec60ad41968dd50d1128263398b848d171a2c4c049f99c6e274e33b866f1491273e92485ea92c719bc7264619a17a134a2e6c6e1243613521aec35d048e0d0c0f185cd03ba029c063879882fb0a5c6c6861902f911164b185f0831711140c549b5848e3cf24d5c79903bd262e04384351c7d10ce016802b08661fac1238d6118ce11624c4ce3f12e317f4162c2c507a1234e95c92ba907b3f1417348359e863db2414cb2d0ce22e12400d2a716ad1ff61258ff2852f0a6c58082968fd7198c15f865c870b0e1474f898a8fbf19bc5a14715841e083458346ff8c6a27821d1c3a30dab19c43378b2c8d17274c10989ac8c4b18946bd467d936a19c433a89d88c4b191c32289d88c3f19d43378aa286073cd413d83028c330324133461381f20bba2e6c33f19360b1422e45b381aa031c19943c1a33e3b441e045b18c3e197a189c68d06251576346913c86cf0d9c339866f131228f42b18a4686cf15741b383848abb262c51f85631491117635b83d11935110e5918561162d106e3318a4c87a3128c33143a3966e19d45c243a18c822d1a1cbc3970ce619c43378a36872f0e5c33a867714710e665ab89e10ac62dea1cac7150ce619dc5c243858ce619dc4ec43678ce619dc5b9856316950ba6102855682fb012c03a804906cd018e1ca806307a205f4627921282fb31540318c5102f90a6621b855882fb0f4453c8d831052018c1e88367009203e403a81831bee4882031c38500c60e540d1883d02fa018c619817d00c60e541e88e3f048e0cac345802d005614bc14c417d87a20e540be8a7885330e84148915b0c42192a0bec29905d205f40318395225a0a0436a92ea85cb3b5c3f7417d9b060a64174817c8317110c5a5417d86ba0cfc1a18063072a0f4419483310502092c36a92eb031605940be80db05ca245c2d4918e85d3018c1ca83d10b4e05144fc8f27141a0b940f14299872a018c1e88d831d1e0cc414c845d05d10a661ca80631e560f446c18f37222e0d9c97583310d720e647688f050ab9018e1ca806305320e8a1c6c02b1d450a6614c80630e020e541e886c11f4248e419e921307a21fac134837e85330a6412380630e020e541e884231b06018c1ca838d0836234c227441b80c60e5414c83d1050219f446987df0a2a13cc723429980c60e541d1832b05310e8e1e88a7e85330e540318299074629321f1ca510c8629621c6c70114120e321d1c3d104560ca433e8612871b167c7844299872a0f445408063872a403c03140ad908e362a031c38507460e3403183e305323e5c1ca83d11ba2091c122824b0c96398c056841a8533018c1f185b107460e541e8845f05320d9c1b0834318c516c604280810ffe0a7c93d852285330e8c1f183950d820f9402a835d048a317c30c862505310f9614d862105210f8e1d1838d00c60e541e88a5f0b620f8c1b383611c1e0d0c03484cf086a318a1f1c063071a0e8c52f85b107ca0f8a2d8c0150102021c73184ce87c73e5c194832b21da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19bc0be414b86d60e5209ac06906d6179a034c0690b9604d42ce8e16826b01a4031836080d3052c034835b25d6047406a800d00c61b042928135028e051487782931d0501a60a592eb001a179c549824707ae0d9406a8069108e3c8a14bc45b05d909361ce86d2840f1be4343929f0a6a2844157841a83c3014c79d40698d0e2b5c034929e8297003418986f9018a0e520a0c5f70a6a26e47c140d595a2035415585e681ab035419f83cb0ffe0d7c36081410b523e9c8a685e7048e09347aa80a108b22b747d2800f0842469c1928ddf056207842088b49227e034a0a0c0d5067e0f2c3ff835f0d82179c1238aff1eaa003c1e08141040e361c0a5869d0c02027c02b86bb05de0bb429683251e922d2436c8df90dda0ff45a28c41097d081e0a0852510c21aec7c58a010c020ab421b8b491d0d050634282b5140103561af80d50b520f643608141040e091c4da8f550926028422c8add060e00a401683250a5a2d2416d89ab01ae42b434a82cf0dea36d46f84207801a295c0a0c35f01aa0f6400686c10f760e542d483d91ea6091c050814115b905f622e89da81ab03541af800d00c61b042f382ab07ae3e941b58335023a124c3dd817d052e1ff46778c6f040e19bc5c38b57158e2db41b385f50d8e1ab2103cb0d15d628845b38b75040e3d94478429781aa179c1eb817d1f4a0d041b5824705562b9c024864b052d0d9e5128af112f22b1c3818b6c840f2bac560879b16cd04c606d8b490802081a06ac35f0d8204c4342859b122e14b459985cb18fe07f406a8d908263018c36085e707ae0d7c3dd839b070e003409883990cde0d9a098c0630bce0f5c1af8493048e0e6c1c3800d1e3e04c41b2811d14fe08c22f3c00d07290e06136838082fb0dac7d283d7048e394491b814702f9141e35a85fd08a61522045c96b10e223e444e891d0116250a1afc35f1ca20c4a0bec33d0682192c0be4235846a21e42f38a8089670acc41e445d94422c345608b670e1a2baa1b3cb0d12f60d9a219cb4d0ac62dd220dc5c70805104675d8e8b02123c6406a80d71b2101ae78c806a876b3b9c72986008713367471686ee86cf2d9c5108aeb0f5e2b021afc39d062700341d14231944a2bc44f0823116210a4e438884311f22374487870d128508c6563870d16d907c618881538cbe19842fe84ac80d739f43784067836a07f40ff86f0801b018c360806b0556091c1eb819b09260034343929f1f060abc033835f06d6054c7aa87bb2072127c06d8c9b013e015c7c1849f0d0e146426a86d91d81054e03583d7048e019c1af86b900c60aac0cd800d1f061a1c54d849303e22df494a896515ae262c863832d1d4a17446ed86ed02a608c20f8c06b00ce018c155819b001a3e0c2fb8687153607c413a86310bca262c1b041f180d6091c03182ab0336003424983d700ce0d7c1b586871f0617dc1778bf9125a013c64d84350c6209ec232406780d6018c155819b001a1a1c47b85f709260f5c12386c100ce40e40f88b7d04e20bbc04f841122de00ba0f8c06700d6018c155819b001a1a1c47b849307ae091c360828b04f20bbc04f8f350159019e03580630556066c0068f830d0e4a7c249824700d22df494a896515ae10d403382711419019e34388f70bee1b04033835b009e25fa033c687253e0f5c1b284110d72024c03385d11bb61bb40f882318db2163a034cf830bee1a1c13c863108be179411892250b961b646ed81f10b1d003603580630556066c24983d7048e1b040068f550f760d9c1af836b0d721adc1c4813b19de313422e8313055e036c14982df17be133c0348ebe85270d9c364864b05250e2603583d7048e0d9c1af83410d6e0dac00680630556066c24986c107120ed4133829700921cec22e8f030946112c16f8cd2876b01ac1eb824706ce0aac4d443898d8201ac03182ab03360f5c3dd82470926028456e842102830acc8168141150a40e4251843322d90d9e360806b00c60aac0cd83d7001a1eec1cd8247092604c497442c5805e12cc084855682632c2c774400d80d60aac1eb8247001a0d7c098836b0282445c1a0826702f90a4e03582ab048e0a4c5928e8884cf1b243254131826201ac1eb8247001a0d7c35b836b00c60aac0cd849304ce04ec67783131bbe17540b2922084cf018c03582ab048e066c249800d02620c9419682c507ae0d7c1a0826725d201ac123836b0d92051c6ca42c587ae0d7c35c83668263003403582ab07ae091c17788351d110036162806b00c60aac0cd8493048e1b04006835b028204c40bd8aa5150a1aec1598a5319a100361cd82c500d60aac031819b07ae124c12383650d721adc1a18389064a0cb43b8800d05be198c2f2915a801b078c36c855d1bbe0034944438980d6091c1eb82ab0d920bbc744809501362c94325807505290b1603580630556066c12382c507120e86806804f08410e261cd838925d20e24162839b00d6018c155819b048e1b247238f1d0b8219ec34783df0806031c22d8a0d063617a428083a10cfa15a455486cb1016203438887b70d42102457d4389858a01ac03182ab0336124c58542c5858a01ac12383d706ca0d0c1cd92e91e3a170473e922086cf1be478e855d1d250b1603582c5048e0f5c1b286b90a8d0d765b9867516450b16031806b048e1b2415583d706ca066c35b8a390c96) (ReplayFast.packedGroup 6 0x16647c78b81142a397c09784b319b50d0e007808b1a4d092e1258f3a81ab098c300408b801a239c1a1849311ce19bc007867508860d0c35f80d50ad2281c25486d90b322bd4045835d045a084c29e91c90cfa04740b384f70a4a09cc7c344a98cde0d0c33a800f15ea12a4045858d86ba193c11644a981aa0e6c1a1444391ce0d0c24980d50cde15a418088eb0d962014401878d0116110c6eb449382960e5a221ce81023a180c72b91ea86870034221834311cd10ae1a283e4868719d406a8343068a0e5c1f2c421201a3dec7b090350926005c0fe81b324fa241c2dd84a90b190d0e180866f140e15a458b8acd11d6049c73442099ec2387c81a4207824e0d643048e18832317dc6a341419536081a06ac141001a003c0cd86c90cea03543208b2315ea2a8c5388a070426158458b8337041218140a5878f07c22b3a06ac6750282003c0cd80d50c3e1b14365880d0f6e19bc1ae83970886281c0a58e0507c22b3206ac00f01aa2bd20a0c141001e28cc0cd414197121b2433a8b27001a19bc30f83e511d6281c6358b16801f16f40c885e70df600341a1839711ce10ac7c1832b206a1a1c29a86bf001e488c8d48140832306442decba9072d06462de839707a61bec0c8839f0b91179e1a1856b259d16f61a18f0e89ef1a1c29a8f4b09ee1bba2b4c3e50b790d0e2fa85e70ad20d0c1cb45698c5219f433786750ad22c5a2f3c6290bea179c2fc8e4313b1179e32285e70c53106c1cb45e78bce17d671583968bcf179c2fa85f98cfa19c412f45f58cde179e475800d04a60e5c473832b206a0c3c4ca45c986560f4c83e8ebd1e861c6a2deca8b0ce229ba2d7c0fb0a291646198832925ae036a2a7c5ff0e3d0d9e2fd836683f313e40fc43d18bfa0f420abc52902ad13de27b87da8a670e7c6fb452d87a62caa26dc3db1b9112fe0068ed889570f2c25540bd8a6602f2249c0f515a911760f1810b23390dae07b8f9506d6005c8ce4343868624544ad43a198da1bc212fc5691629052e15a900d04be0e8400b801b14ca112435b814b1ef5112606089070959110e33a866f088510ae9688e350ce2158458a441b8d7e21d2208c2b515763e3459884f91af90f9633a8c3a87b30c6420f43d7a35224d21e5c083010e16421e2c3cf21e50f060d490f4875f174c6ef439d943217c2125c04f04950e6e2cc8de10b963a8487488b121450cfe19f8aec873314944c743658b3e40041b2438784b61c7a1bfc5a70286078a1b5c5a307aa136a1b3c3470f7d0d8e2928f851cbe0d8a1b2c2a1163614941b1c255237e05221afc5cb10d10d6e2d185c91b710d0e38083ef1c9e318475443419c061e1219fc6670ce22b2a189c31316ee28aa19dc5cb12350c7e51f91f313c50c4e3388673144d0c3e711892f06722a62183c11d1f1d0c0e8a9829f19e50b862b28a7685b715ac54142cf833a29f2155c3cd056a10aa14bc7f11e250a4e17b8407063d0a46298916884bf40340298420849b15ac524424b907a116c06482c6827704ec51786711461091e159842a848b394c0a34237804a009c30042359f2e25a433042319c663ca44c6422b9b2605f684c8556829737540d9414784523cc20a2c68f0d1a036a09dc6790ce62b3209bc23315c904d637d83f10d2504b6362833b11850356338866f15e5003e0078dd2818b1adc4b940ad894a166c91e85910d6a1b946b3408b8cea19bc5664071842616ba034cb751442084c586400f8afe4282006c00d01aa003c15583870da60e52007c0d5049a01a419f87ff01aa1b048a0808b00e202b41238237150a003a056c6c101aa01a419f9141011601c4056800f14162932056c0690ffe38fc19f83cb01aa318c4d6910a81171b0406a8069067e45041e585cb01160f14599925b20763fdc36c9224811702b43608069067e14b435d85cb1e8101c606a8069001a01c40458069067e0f2c36080d5015a08d462c8a3325d502b606a8069067e0f2c3ff86c107362bfc54e8fa70ffa08ac8d0802d0bf218a45708a8081171a24549407180d2003c123800d234203544d68a5680d3035412680d50d8201a403880ad0a5a25f446b80d5067a1b048a083af011502b606a8069067a1b041c391410556003405684491c7d02b60348387067a0354131837f037201c417082ab001a018c0458085010e21c444e88f9121e210c4a18f01041a06742a7896a8117035419e86c1070e098c1bf914102d20b8479985bd0db61b84045826305220dfc0b5825f0c2a036c07e902125d5022e0a38c5a80e30354034833d070e0aac00686c11f6e3e04122824b1e6602b4438889d11f2214c4b5406981aa1b0403480710a5a235c2e580c5027604b42aa8eb11ad901c6034800d011604dc619807114ad022e00680c50116179c549806907363e9406a83d702761a1c4238f8319de3134217845f06061444232408b80d2031409d839b01aa003403186c11c8e3c747ae86f915be1a1c6678fa52282022c1878cee818b0034034839b029501c61cd836b01aa17dc3438de30cca18c422f929b018a0d041a18f352346318c03883e4818b1b041b187fb18c501a60318069018a0d842e588d701aa38fc22f876e818b04d42f380691f4a03140a2800d2219031603180d506820f5c12386c11c8e3c7437c820724de333c06280c71fbe0a5a0a2c063026a047400681450462)) (q (ReplayFast.packedGroup 6 0x1fe4318457780523f2a2b7c075205e39e22a7c3db0f49152e114849a8a7b1af437b8da682370d2408d45398bee366c2d84533879a43d2290cdef0395142604c80fe8a0b186428844218bfa06a45528cb50136108227bc3492379135e12a8776838b0d1c0e244d18b4e050c4f9927684b70cac1ca4091868e096c11482330121130e0ab8ccb089a050c2a544b39dde114c2a344ab869204246cb44a9952a18d454844a38bfa1eca24ec5090a0a2dea24dc2331079090e1a283f91ec1071612181c48927015412744319cca003a215c49f1d09104e325806488230d1c2614387868a0e1a206d2a106650fee159831e823714c408d43e584c648a46c68c79237a32d21bfc09b06fd0e6e0b38d991f9d0dae00a802708aa47021aec5a507a2112c25182e309a504b6096808b0b5222b2123c5ff048d0d061598adc8653093c1138edc825b0034322812c859f128c017412d859e022c01b835d01420b2425a819b0c9a06ec1b585710ad6269c1948341133204b44cf436b859e1f7a1aec2cf0ae215ac33b8986859f022c167835d0272136a1aec35d0d921b1457e435d81161b2c402878d0cde3b4c6d78eda86530b24419842104fa0a0413f8328859f022c701849a815b16a41e780ad219e0b3a194cc53052e32fa056c1ad015900de0068036863f16748b184aa840f1bec10340379aee00da111c1571995076e2e7849c838342cc3cc4037806e480404540378116076c2d480371ba6226c35981c104460bee2d4889b07aa1bec6e986b3038236846d480a119e2498c08582fb06ba107a17dd19d1ace1bac7bc41c18df60fb48a6891b03821bba111c3d50b521bec0508cf124c6042c18f82078656081a01bc3290116076c11183f30b22135c198841307da4b5437d85a907aa10140dd86e31b42305c5ec8171071209d4146828117fa2fcc5cc8be700fa0bec01b8811179a0dac0b78e7703da14cc60a436b9da2285a111c6fb0116081c04581db06520fb496a86fb1b4229341f683f30446025c0b88dce844716a41ea822320590ca6194808a86bb1bc437781ff061a2cbc3cc858909a10ca61ea86fb083e23d4198832916921bc21a5c41110650c7e7ea814f00323cea170d0390cbe0af401742cf894a4562111d263021646d442e879883b70e5c04586fb0656081c111867524021b2458981da8447088c11dc32b09221e24700843b0b7e31d2111c7891a9210ec2e285c70b2238042df836b06b5081e1ea8f6882e30514710408b801a022a092c4410c15022e322866f069604940cd8171040e022c5e98239061e1b1436588050f1a253408e86771c160c7a0b8c66f01161b1436588050f3a05c4103894d024e04941a5811d04463e6c7058ad28447382c57d4171840e022c362812503361934365867717a6201411d879d059d04b636286cb10061e4c402879d129a0f848f28d8f025a3dbc387822302e203b43bd87650cd90b3e362866f0eea27d46c783e11ede1c3c0768e6a840f022c36281250d9620341a5819b040e1c4c3378677117229a451582b5061e0f441678a83081a0d3465a42cf8cde19dc51583cd14e60b82103c1250116066c1a587130d8a1b2c402879d0cde29a45308431059e323a045c709040e022a187c3cd056a108404f809907a2020462e82b7148e0fec0a2849f0cc1081e0928677061e0d2c0cd866f153e28b454d8ac3218a2014406878d0f9a1edc103839b14462aaa045c70906ba19bc4f88a9911b6049454f819b06961a14559808b0d8623ac5618ab90d0e158429e88f7155639944cd408b93e2022c1a58e23023a049c705853887370d5c1ac833504720822187c66f13e1094e2108209013e3172092cd77001a19a409286bf07ca37cc1a5412587ca10ac09282530cde2d4a129d1c50d8a0e6c49741258df6110c249866f024a1b1476d412587a61bec33786cb061e20141298ad30f1a1e747408239065637f409282e6892719bc475830f1c56094a221c3ed074110ae33782e087cb0f941d68677069616943378f7d14590f9624d8adf06950eb6337867714550e6e71589bc817b12940608abb0d6a02f21aec6770cde28b21a5c00d1aee15a4007823917a6187a1a1c0551cc1022e19c8ec480e33b9c919400f801a239c038808b14de0d0c1a58b21001e2bcc2b08b1507362c6429286bf14de280c109839702962b248e4853d023a26cc7c38f8524fe1b642168c7709ee118a1a1c3ad00e2022c007834b164215bc4d9819b0ac22c543648633072e0d741a143ad80e2022c0078af314060d2c5908aa10d8a066c2b08b1504262f4c7b7880707c22b240a582d7146d0d2e038808b1712159458a434395ae2c9a120c34b0a9d04961ef921880e3003447383430ad2090404581250ce219e4038849307360e5c0a592d115d208b43b382130b1a14f48e485210db2276408e83df0dde4a047c3868706d901c60458493072e052c9688abf15d20f8457b807084832e24092c8e70ce204942214199868a0822092c125060219c404584930ad20e5c5a5842b024e351419c88eb1c4504961a186710cf20f942214071875a049410983370d8a0f8403888bf0aee1e3c0cc9197043e09043a0444381163b1a1f2c08b092612a4020856916962afc09383ad15d20f9422186b30b2d12a60458a4e8927022c50f444387ca403435b801b08910d760a580410a4a) (ReplayFast.packedGroup 6 0x35440d085731b550126001818f19ee338c08281810e66354476f80490e7101760768216806703740428b3f1ab2000c671818109e634b444180ed03da34340de8575043249445ae40058006338c0c080dd0062101c1498ca904360b2400286f50ebd000e019800280931cfc49c4033821e043401581011aa601746a88bf308f211fc019400380ba3544001843d09020124625412f801a0522024c049194a0542080c55100bb01746a981591aaa138400181011aae2ac4654807900c2015c21e85d7030211d42398c4b1ab61c6c3998287051a33dc0068d2d1a8235340f4803d05aa0a4c77e8d4f037e343483a81fd093204bc5ad85bb096a16ba0acc1011aae041e06e82a482031bfc02ec05d0006142c5c4843c80bb10b402b800301ba00a4011805d1952116c0808c4b00ea399422a410180062ac40ef405d821233dc0858d0d03de040421e85d7030205643a187630ecd00ce6ab8d5b09de204a001c003134a10f2001c0331aa21c3c0018ca9039a34340eb804f037610f406e805d09de01d40c18cf70a2a041c2eb8bf3098a35542f18d590aea138c55e405d9aa61544019c0031952037401984cb1fd616e43308c4a8067355c37f80031952013c06e81df00ba312a001c003189600cc0efc4871aad00ce0ef8d0d039e34b40018c4b087a06ec06e80331fd616e2019c03301be2fcc25a808f0bc61c9c6ac87651d91077e6968003189600cc06f8089087a168c0dd85d7030203740cb893b03be1d8436d8723011e12d44e787ac807f13ac6ab40038006355c01f8d5101ba137c37fc46d1aa5137e02b805d89be04e403a4003807e354439981390006137c6a94003807e354438d8cf70376060421e85d70dfe34b433687610e461d8c3a1875f03d20174399813901ba068c03c815900063bf404782c9096a472c2178d550a2a138406c84f30fce0ccc6ae82f91a9900fe37f8441087a00fc67b84810e22312a3b3c93b1a591c862f285548e3f119c6a94711994a053a01fc03f03761c443938467101e023c6a98d57096a13bc06e85148e2306ec21e85d703021d943368d2c8dff0384696453f85e2036a0a7c1090092060c0a7443d8a7e3544387843d1ca24bac06e81830dfe355c6db8ecf0ab51bfe29f856f88f2354229fc56f189614fc2dc456f8a7e015c06e80750306156c29f8d530dfe03746db453f80ae10f4731450b801a4b8a26fc0571cc510f621e8d570e22354c38f8cf700ba037423c8485090e35446ad8c4b0a7e1504143828d02b615bc6a08d4d1aba04e469680f109be0be434c85df03d224946548f4d096a1324285807f1aa91c7e21e8d5701ba11e42438d51189614fc2a081830add1c4621e86ff88da355a31bc637255e276a31bc6370dfd10f628880dd087a36c46a9443d9f3e10f4388871b83061cca21ec4c11aaa138426590231952018425a80dd08e6356c0978475205e312a097cd2d19ee07a40708181025e04e40c98287051a35046a6803d082e0b5439287211bba1d0c21e82f31272353c38d8d4a8e2311d462541819a5a06040bf8ce283030604625816f01ba47520a7c00d029d1bd66aa807f087912fe02c84be8aa3119c6a84151801a0542275c487189513762a98cf682f31bac6ae40dd89d6355c0658bf3090e11e42368485189635446a98d5b01f203cc216815b1a9a32a46968d5d0d32177c17c80dd1ab21bd40f6881309ba154402e8cf681bb13ac6ab8487189603e46a6846d1aa612146ad84791aa2056c6ae82f909be34b42ef80f3195201e434c80dd018e154c67b805d02f207a428587671dc212e467187111aa91bd62758d5708f235442438c4b009a11b46a9842d090a356c0ad871f0de913762758d5709ba01e406e850b227212d425c85730bca35523b3c1c31c76477238fc0c70192030c62e8c79138513ae2758d5d01f61c4c625471b9fda3432389c481091611d46a88d5b02b6354a388c1bb037e3434085902889d713ac6a880fb0e1f1204625470d8776352a275c0fb189613ac2dcc4751aa513ae07e8d4d05f203ec62580f7195200cc03c8d2d030213ac2a98cf70e1a13946aa84c11b5616e4288470d83d2037474844eb81f6312c696818101fa353417c805b01ee32a403c80dd018e35642ed84eb03da3b8489c81bb037e15cc1158d0c8e131bdc52a8f0b0ddd1c0e5e486e28e031af437b8946835b06b44f645f39bae1e2c736833907b62b7414e83b3032e38321f0c3e10be50fee1ed82ef05ce026c1fd46ed88b21f0442542d785b2072c3ab875b1bda1ed416b83588dc31b6497645f399e204746eb878b0f1a39b43d88aef1de51486636891a841f047c2f9820f0a411b1e1c58fa88d5b039c77046a1911a04b44cb42e585ca263234ed01714511a26399818f0cc31ccc2658ab10272113a327c589244519162788e58895312a45464635803249a2314c62908ea11b462346299a72121c62240739a1601ca30fc1050c3315d455e440f8c96109c67443c987921f421f4c30509d61eac1f442d785ae103a304c11f041e4722301c649241d16f60f181df021649120f0c05903c111a62de8469090631122fcc227001a093a1a5c6fb07da0d2c1d045f59ef61adc06045e7873e3ea22e7c0410bc20bba2e4c037105516fe1dc8fc08b7b34d423b8c428b63005c6f54597926a12b2261c5a50985164600783a28b1b))) (q (q (ReplayFast.packedGroup 6 0x146a9842d005e24fc2db4005800e176c01f803b1aaa138c0f6807f0302037403084731ab60a1c1468d411a9a03b40028ee11a9e0be47658d5c807f000c67181bb03862ac46544007807635546ac800709c213642728d531aae00fc6ae40498006338c29d803b1aaa060467b818f020629d40728ca8807f000c06e8713189600fc6a8847f1ab640f42a9801b031e01d201fc0490e65001e6ac80071aba1c4c625803f1aae00c402e8ca8807f001c6ae8713189600fc0528d4f03d6356401d8d5500fe000c06e808d1aa21ccc0c782030aa621946a98d4b05fa018423987351ab61c2c143828d1a8235fc6a6408d800e35743898c4b1ab200ec6aa84671aa602ec654855302b233da01fcd59000603bc07080ed1aae32a46a680810162080c0c78a74800f000c67180df195203840528d4f060a07ac6ac803b1aaa01fc0038c4b00b611d43988d5313fa1372003c0df1952000c67181c301c2001c6a880a51a9e0c140f58d590076355403f818101ba013403a818f0aa6354c03084730e5e3b846ad87230bae0a1c01f808c81bf001c6a88d5901ba2fcc0808c4b00ba355c2788e671562132c06f410181ba121c23a8d571aa6132c7f540df87b6178c2894007807635540018ce3030214ec2408c4b01be001c0308d5301ca32a405dc47f0176356a072c4bb1a3d037e01d8d5500fe02946a781eb060a1204625800319c6119c23f8d531ab602ec65480e109762eb439740bb9ab2000c53a85532579029605d8d510e1e000c67180bb1aa214ec6ac803b1aaa060406e80a51aba370459f8ca9010612ec68f81051a1902960018ce3017635440218d59040a037405284f116aa352c01d8d5505fe037c59c8083010234340ec881f1952205c25d881481bf00ec6aa8d4b0ca2354406e8d4d01be0a1c6a08fb90efe1f1c757800a81bf354423f8d5a8177356405280030176312c399818f0aa6354c06f84731ab5037e10280dd09e22d546a58287051a35046a68179044200ec6aa800319c603743288e551cde32a205dcd59040a037405284f116aa352c01d8d5500fe000c671818101ce11d43898d531aba154c17f918919ed02966ab84eb006232a46ab8d5900bb000c2368a751aa601262a9818e8063000c67181c3006100ee001803b195202ec02381010092354426481be809302940dd8101086a13d402e8d0d009235640f9800319c6041401d8ca903023b7c39c8749034215cc06f84ac814b00ec65480bb008e037407280a48203354c01d8ca908ce07a46a84049807632a402480e58992354406fc4c5014f11e46ab4049814e354401d8ca90092011c3874049814e354401d8ca901ba02940dd8d2d0006338c02e8d0d020a060476f873d03ce139c6ab80e504060122053c585007632a40018053085e252c2a284568113051457c405d80ba355c23c81291aa1017601d8ca9091a131402e81bb014d0176080858b01ba00ec6548089098a01740d38f431562023e0478c4a80bb037401d8ca9098a12346b1805d014f3d0c06f405d8202037401d8ca90112356426284ed010e12348b18d2d03da029c25780df0c9a0bc402391b9005e0b24157821d11ee352c154916100b9029e2178435014d040601d8ca9098a13b44ab85e5014f1c7c6a84089898a021c2c481ff0c9e08fc015801b0bfa1e6405381451ec500ee0018ce3030203740448d2d038600ec0188d5909da0404686858903fe36ac6b18d510a76041c67b81031a3e12d467c41078b1248140cf81b9079e3d1c74d41019a5a00ec6ac800319c6070c018810503ce012410180e50e7a18e40808d510ec236ac3a58a6281cb1d8c0a8403b891a037c0018ce30076060406e80e103da070c2ed8eff006212d40878d5108ce354c27a851481bf355405dcc4b03be312c083808f89023542036c4ef0b7100fe6a082d51a9a00fc6ad803114be11cc6a9403f8062000c671803b03020a342888c4b096a037c6b74031807e00c46ab8287090a356a018c0311ab612146ab403180da35040018ce3011e041468680831aae039401d818101ba0a346a682d50e5a34b439485df1dfa00c438580bb03da353c1908d59167e086a036cc4b0006338c10b8d5701ca00ec0c0806d0e321c8c7eb81ef1aa9023e10b8d570252023a0dfc42f20321792094c46d037e354a047c2171aae03940018ce3007606046aa84b9011e1c94395873d0f9604a42438c4b08da12142af8d531ab636f4146815b1a9a086e34c8d5c842f15bc6ab41ef81ba06fc15284a683d3132406e8f4d0006404c7c941bf885e000c0f4894b037e3e1410b8c4a83d310bc001829303d207bc263821a852710bc06e82930bca160c18c82a51aad0c662808003007e3e140268450852710bc00184c1098e00fc10dcf85042f013422a41ef989606fc0f484c1007d07a62f29045089d06fe06e84871aae36ac2608589235644620cfd099260606e20acc00319c647743a08723097a405201ac003006a338a080c00319c606f4082818102023b7c625810f1aa1054606e8d6309da000c671874d033e05446a68b6106160eaa0a8c00319c604140f3874d034215cc0c080ed043236ac6a880490bb635642a9871e80bb060418683191a9a01746a7410f885e013480d41018006338c0f3863d1aae01247648d590aa616e2024c1e70006338c0828cf70092312c4fe84810e9a) (ReplayFast.packedGroup 6 0x85405780d3033e1adc29283e70bca19747c3805902b6003c08183a2842b034c1248214854b197c65b8662842b034c29283e7015e067c00782c10745034e0578349068e1adc020852501a61e7c017821519b610b433182af054a169c79786e10b260c5c161c349068a07948b88798854b02bc1a383490082034c3cf802f042a10b416092810d6e336c32e87770542003c5d4810f05490b062928c7d03450a9615280750c510a966338d8880eb29d43098074842b02bc1a3804101a61e7c6dd40d3815e1adc95f80af068e36ec0578347069200bc1ae86b70a4a336c216865d25023e1436c886d0ab20dcc343840f084e192c33e817f1a6502be1608ba9042a0a8477885fd0bfe316402085250d7e45247c38eef1f0a1b641618169015e003c288886d021e061c21382a4815f01646af80d3054622cc13e851704fe0a0405742c383223bc2160cef102ce0642154c5fd0bfe010414c8055009e050c738865b09a6003c087832d030e109c28282a5893a34fa14cc02f04d322ec0a44215801a3bc42ff85fd042a0a6402082a5005e1e7c13e826918d2389c0a442a58a4a015c02a814323da06542c842998082149435f88b318e22ab40a1824a842b04cc0088214849722cc12a893d07ee052210ac029004600ac1cc8ca502d20d2400b80410a4a47b47c3810b1de208541c6819107ca1444299898d0506092a10ac3490a4a05a42ab921709f600ac35f8812832b3c9436c886c821f08543454011821e00440b4834923750046006810f00220534927802b0046005c01482c52466010437487ce821f00441a4800d029a15041b18c590956043c1448a7513d22932087c349001a053435f836302d2485c298802b0046005c01482c509f6098c1c182051b8e316414a8ddf149900461c7816909ee485c008819481bf172c46b800d21c6399408780de85270a8c040808501060b0c410887c847f0fbc1c592a284431bec198801e806303445e880310d1e2d2210ec2191f0e086e11f8221249e3b9c10d4219843a086211fc525047e456a12fc5f71d7214947058c590b4a397c31a916f18ba0d3a10dc21b230d08fe298802b002e12ca110c5251b663e1a10ec255029a118c8c885251d6d086e00b801b22fe05b210cc1db0299085e08987fa83f704243d9916e8397072c92741f380ca0a2c23241f18a1e476a0f7c00d02f107a640092a916a1079e31b89dd13aa190452c41df8cae1a520edc5250e6d073683181f10e11072e01480231cca16c2068c0cb01a21a3401841c3801a0e9a0d5c1ab134106f635281ad86021b2a0d5c66f1345069e2b685672591068e7c286d90da1068623480e6833f0f6c1bf41918bee128a0c7c5ff070d06062cd81da82f70e3c208417980922a520acc1fd0b7d0546297829882530a9c1814115968210ca087c59b0355041e093851f033a34048fe92ee820b1b641914103a54a3e12080c38b04c63822077c6db0db21032076d1a902f5039e69d8d3708d63122072c2d9039503863b4899281bf149c2c78a6521c62c3a06ec3c9006d02ee08a802b207a155205cc55b2442187482940af9b02121c62940a78c221c1a052c6e30d660efa047c1571cf502364cb8eb480db29d42de405d8b9642ba024ca8b00922a0c33a8adf14e1014e35f8ca516361494225819106c901262eb82da808b013c08581cd0291010e33780430ce219bc12f867c80872b7c415403f8d861de430b403ba5061c8201aca8f095100ce2ce81ac80633c1c850400781920c346084003800634b2002c3bb2329000e00280311952001c6a88053000600cc00286ff1aad00ce21689ea800f029c002c0051aa2120462584671aa63b3c0028d51007635540018ce30a76001c01a8d0d00fe138c0f680330902312c024803f0ae6426488284671aa613bc23f8d5b0376176c0c080dd03460a3428a8d4d22da03b4770892b11f60c74442403f8076355400380051aa2138c21480dd09d21f7423387c51aa612542778eae806b04140de85750c7240445ae4033800a023c0198cf7000e16b401d800319c600d40828d0d03f602340dc917d1e7d00d60198cf7006a353413f8d41017202bc0028d51000e07b401d8d550006338c0c080dd007e352c17e82ff0442353c6ae80451d96319c3b280830102175c9398218807f00cc67b80351a9a0bc40028d51010a00fc6ae83051a9e08043fc871e807f00ec6aa800709c6000c67180b118ce07ec2eb8d0d037a186201ac0dd05ee0bcc17c8d4f1a9635740428eca806702e4178803b1aaa00146a884290006338c021800709c607b403f81810206477477587410f8a00d46258159195200fc0198d4c807f011c10e803b1aaa09fc6a082211a960b7c7f782c1096a193424b4033800e00ec6aa82f705e60be46a78d4b1aba176c01940359b961c7401a4005800a33dc0018ce323ba1d0c3b1803f03020174057866d0bae00ec6aa81591952132c288405d800e001467b800319c6040c01d8d5509c607b403f81811c9203840738ca90d12312a002c03f000a312c02e8d0d010607ec036408d8106037417880db09e6357418282ff0e1a353a036c05b0076355400384e303da01fc0c080dd0bb601b429f86ac80bb312c0018ce30076355447f8006800b00fc01d8d55000e138c0018ce30bb6001430f8d0c800b1ccc02680070b5a00ec04181fb0222)) (q (ReplayFast.packedGroup 6 0x3160e18d33021e022c4bd40178126030407f80e71712003402580410a4a1afc00c8015002e0d3c35d8c59018a16941f3844d1cca0aa412540c581fe037c1d140938d7e039c0208dd3109e00c419780c5012641c2062c6bf0096039c06080cb01a2010437d91e70f9e12b47c18463001a374c4278031065e03fc5c480c50a220bac7a18da30825032e00680ec818b039c02086bf1ba6213c01886fb0f9e479c04f80d1018203fc5c4804b095a00bc7c18463018a3e0c197800d1b46032c177807501ee104a065c32f1ba60b8c06582831205030607380c10df6480422140c181ce0ad454d8b890096010429286bf018216943e78685061e0f4411490e1056e08d42918e6519961ba40828e868183039c15a804102023cbc0608f7b07861adc37340c181ce04044b080ff1536109c325804b1c06070c09786b70892030421785e51bb104be08080e70082169c7a985250d7e108435d4105856a42647bd83c3069a0ff40b641018d7e1494073814b045204042cc923b18723a82080c0e7056a0104292803b0db215142a18a0121ca1adc21780c080770ad42ae83a102a60ff4375822b007617d207fc0410dee1f3c797804b0201039e025804101ce1bdc3e780ff0b4e040683386f7001a381c324821c81ff01043e786ce81cf012c549819b00823bda06fc249001d034e2ea83ae8197144407f40c58056072c1cc40a79d1a0bba04fc02d00a902160b19099005e336c2fa801c80ab17fc02a4063810a0a9202ac2b30549012e025809f0a4a169c87086bf00aa08a405780c5048a3bc411b8d028097031406a809f15c6015405785250d7e3bc41148147048a432421c8063001a18bc26b854914ca034c13f804b14ea0a1c756826d0192032c07d927b213212dc0ef881f014e2812069c64b084e314c6bc846b1ae9018e03180d50d7e14940578055013e03145718245194a3bc40a3843905060a1421387e301cd018e062806301aa027c02a80af0a4a1afc77882450c5e14942a486d90d8d031604f824904c601540698101004603140f080df08c2174c84940df8d7e01540b48383013e149408580231f7a08a42d2809f015e037c1ff90b9013204c2062c0551de21afc04f85250452034c020810104c605a41c185a509ee041401180af0a9203140c9812f1d4224b40aa412f83fa010487981b4820b008c11141018082034c2d2805501aa316c29182a1001a09a206ac05501aa4a0429286bf1cea448206ad279250213ec35f843708c5027e08080d5013e380c0b380550082149435f8f87027a1e7c41e8151046631c2080c0d5013e4a040b38ee7249e1a6c2168c71005e01340c640d5813e059c2928f9f1dde113410a409f825e040429280d5013e2b8c93b9009001e065204fc09f025e015406a82a115c6149435f81050b4a169c7de800f13d6043c0268511093a34fc2458c46820b149406a8544813f04bc02a85250d7e3ef402080d515c602bc3cf809f1ce20b9c0d981051c6249da0d9c0551de2186c29286bf20120f9c5fa828b09ed027e020879f025e0154778861b0a4a1afc4be8ae301aa02bc0c98c5b013e0f9c0d0800509a204120d0c28b06f5027e0208ae3015e0bbc04d809f0209064e0b4811b000a0e0a09bc13707f21bba097cae30c9604bc29280d51ddd04be020805501aa0a8457180af0a4a1afc12a927714ca003c7788e95032604bc00d84391d3644bc03a883d03664ce4866810f0341095602a80af0d7e0ed4778412f81aa015405780410a4a1afc77883b524ee04bc21b8192825f015477880d5015e010429286bf24ee019403a801b0325035602a80af0082149435f879f025e035400c801b009e0bbc79d90e90c020b0473a846107060cb41fa40d580aa02bc29286bf1de209541618de701a90b0e12a812f008201d410a82c10586015477880af0c02149435f8dc7194a263452f8294858704bc02a8ef104aa17ec3d942c1825e33d212ac055025e1afc0a8421580821e7c02a85250ab2155c216919103c3149435f8ef10e8a1fd4008412f80821e7c02a85250d7e05a409780571ca6114c017823315ba00340a4412fa26e2b8c0578b81025e04142d28f4e825f05a40974195815e2cd20a4c0110291064e30081470032126a082c00f166901560578193067a0d141a38349020a239c2d291c100aa3994804802f029210d48b6419381a64a040828349068e0d1419e86b7015e14942d291c100aa40240178149087e384425082c2820b04141a3834903260204017844b01a5064e0828349068a0cf405785250326170c150874f119605241cd836483270d1c1a480af11ce14942d28523011d04161a38345015e01040f040558082149404f83e700aa3cea069c8e7015f149400680af068e0d240698195020a021c66d802f086a4a046424105815e1adc1a3834901a6065402085250d7e198c042802f020a150421686e30aaa1adc372865c820b02bc35b865d058249e4375810502ce0e3c12a8192820b0b0405786b70cc602140ca8347069200bc35f81051f5e034c701843f08be329432e800d042a003c288815d084e12744a782e4858306540578349001a034c2928c8484ab0a0c1c04215842a198c042802f1cca0954225916c842b021c167419581a6015c02a804f163606542d28cd309aa127c2e7419581a6015c0ca80d300aa050c2c840d39f1e) (ReplayFast.packedGroup 6 0x2c7488386f70d7a06ec00480b300f601f42e589571a2a054c67d85a90dc613140eb8d1909ce333205ad1070dee1af403d80791b360e2432d865920c6081492e8b550b0a025c6448c950a9a18c48348c9080df00ac37b80050d7a01bc1c4865914aa418c212925c80df00ac0869107000a1af405b80b500f201f4037858903fe161c0dc81e51f82070435d8c830216193432a80011966325c8ee87470fc21a0433980ab8cde224a037c07900fa42bc8ec81fd08060e44656402b8dee001435e802b00de046400286f700f601fc03e8d1707120c44742807f00f601f468b80050232379401481bb015600243758d2b1a0a348c4048a5d074a39f208cc00500561bdc006807b00fe01f483181191a2e34a41c482bf1bd2089c55a8d091a0a3474203887f114a08f44844119800a00ac086c6f70d7a01be0e981d50dc500ae37b86bd00fe01e403e8caf13820e2401590af20c6161c6f48952805701e403f807d195e27040a38fb4800b1af403f807900fa04340908005005601bc65789c1215e29548ec919d02b200a408c87a7058d01be883802b0242043435e806f163a14f485781590b2d01be01580050242427c52a402b800a0484086807b00f201f401581ff040a2704645909f20c500ae0908005021a1af403d807900fa14f4037912b244600ac49a80cb03ca322c646909f06e2418a037c6bd00fe01e403e8caf13821e647e0858700521aec03780ff001a1bdc0978ae50cae07344a289271f5e158c41d406f80f201fc03e8caf01b213fc27d8751198a33044a88f450c1e32ac661827919750016380810d00f201fc09e807d195e0ac415a89c1000a0ef40d282ad026201dc35e86f7226a418c6fc80db01fe1b348a0861d0a2204ac03787168263048408686bd0286441c8848597056a04c41dc8b1c826301dc41982b516622c7427c81308287043403c8143000201fc03e8caf056a01fc03c8c9d02fe209c335883e8287043435e807f00f201f409e8caf13820ef41dd82b5055a050c37b91411bf1050e09e814b021a27040e8807f00f201f465783bb034a0ac403b8a85138e050c6ef854e829704344e0807f00f201f465783bb2269051e1c88cba827b0484086910700ee12c441982b5163a04c60d28dde82430f6c35e86f719b904361ed86bd0dee337408686f7001a02840908f2f025f04c40978675122504be03d807f025e3d5a098c675122104be0978675114d04be3ec87a320ba19d44714121821a1bdc006807b00fe23b449b88b520ba1e8479787d71eae249a086c077021a0f6c04d8095022e028447341179ef60ad41a683c307fa0222089c00d1149043637b810c821f19d43378918821b07541ed8ee481a7475c00680d3010903b6647889e81a7034c7e840df81da224a069c6fd079e034c4d880df020b19cc080c67712b1037e03d807f110e21ec82e87a10fae3d5c21d888a81a70f3c06f83cf00f601f406989af0b461bf47c28ca503ae073c2f88dab138103b6339895881bf037c042c08510e5037e06f8123018a21ec33988f281cf199c47740df903a19cc42040d3910e2394841823d124d034603d80791ed6072409080e0818b3dfc82e40c1998e027e4ae866f12dd021633988b680eb0ad474e8aba804715ac01140558a56149c294809f033e00ba028c12d25a6158433a812d0cde2c5a022c3db0b3a0fec028831e804704b4967401d8d7e4baa00bc04b00821afc07380c10196005c2d38e03003a008c8cf804503c6067c05082df0a0e4a7443082a4808b008c02080171c06169c0738f530d7e012c06080cb001a14940a18133008a0a6449e82b31ce1008e02080171c06169c0738f530d7e012c06080cb001a1494268923b004604cc14c893d06820152011c5a703b9007602080170b4e039c7a986bf009603040658525003a008c268923b013e00bc09981dc8047039c00b8e030d7e012c06080cb001a01042928075004649da03ac1430266011405382988047007400b86bf00960304006819f1b45007602080170b4e039c7a986bf00960304065852508b23dd41148cca802f039c0118c59002e012c35f80c10196010400e88b30bee1a1c47b802f042e045c91d8085001a3d2c086807504be1792042d29d055e1a1c7a58041252a27dc803826f24463d545a44075805e1afc06f839880470104073801d11661afc02580c1019614946f0802301a203b40808c708047030407380170096041200ec04b0182039c35f809301fe2e2400680410a4a007403a8de1020202140628ef100460d3a062c187084e0312011c02301ce3bc451c811301a6401a082c6bf0196003429282190965021635f85250082039c00e80c100ea378408080170096032c07681fb010904061148246810b032c006834f010a064435d40ed802e1afc02580e70182032c29284b280eb007418d801701261afc02580e70182032c07f80410d0e4a743328c591e9617dc47b829d05ba0b7c0178217022e45bc03a80df9cca06fc1484075838601d40b9881f035625dc70a8974803b005c02580c101ce1afc04980cb01fe2e24020801d1de20344343929d0cca23dc16e82df005e0e6403a8217022e45bc0e181732012207c007898081a3012c5c480e701fe030435f80cb012600747788017001a01042928f9f1f0e152c0fd834e803b17dc2ff8187084e03141cc801d0f65)))) (q (q (q (ReplayFast.packedGroup 6 0xe406280d1117a0fb478686870cce2362068c0c5000a1b0c4a8803907d600e407380050d864a344a840c5a0ba1e843eb80c50cde1a8c052803900f601fc49b88690b5a15f2062d05d0f421f5c00286c50d460294060c07b00fe15ec46640a5814a0cec01c40a5800a00e40528037001a22d40028039014a00dc21d88ed128a03142b0811d1f1e249a052c35f0071011e01c88050f3a011c052409f8f3a1d5403d807920ba027a05ac8d521a222d2055d061116901be3e9879d00f601fc02e80ab20ba01ba055c7d30f3a239482e805c814b0014364895901ba23cc82e81ee80df3d5c474405d80f601fc02e4047900a1e7401c8005008e00dc03786670df600341e9807712aa22d482e88ed07da0d2c15a83a11f1a0754052409f9ed62142037c005006e19cc449405d91563d5c4574047807219bc402879d001a22d482e83c911d900e64868047001a048403788df00ba215401c88a5018a049c02588fc80df090c01c405d800a00e46b8804b120a158447e40398226243401c80478ce621fa01cc3511212001446086c50336243403d807f0116190436588050f3a1f4c023803312023d5c00b88fc805700344394005820a001444c81050156001604f80ff0056003401c8005018201ec03f807900ba22bc45288490f0e034c28f821311110176015809f0dee003401c86bd000a030403d807f00f201f402e806f029a02d448f92c911fa20b47ad8213041e047c30487531112332466c8cdf119223946fa851d22be0ad48988136816b02d44998563106102d603d807f00f237ea02ec02b013e1bdc01c86bd000a030403d807f10aa217c431885b1eae158c3ea87d9103237b43ae87a320ba21447b885ab072621348688239061e21ac333886e8057027c37b800d00721af4002807b00fe01742cf8f71119e16b405a87d90af222bc474802b018902d6006805d013e1bdc35e859f1ee200e400280c100f601e43ae87a3008e02d482e8c8f1092227c0e391df041a038205ac07b00f2214401581c880bb027c37b8039000a01ec03f807d00ba1d5c3ac87531bda1fb46fa8e6d016a3d5c2bc857b01a616b4353905d14aa239433d8adf0076194c49440b5813e003401c800510be22bc48f905d024e23a46ff83cd119a0e443dc405d801a00e4002807b00f202d402e885f115e3dac48f40b5800a030403d807910aa22947b588fc80bb0034002807b00f2017405a81c701a2083441640b5801a212442d8819016a048c42680c5160a214202ec7bd013d00ae08e802a808f229482e88de807300e404f80050182003421d8849114a1e1c7ad82130eb61ed47b3805c8073011c04f80c100f601e407780f50dee00e446f83cd23ce23f47b58127158900e60778039013e1bdc07a80470d7a01ec03f8f5b04261d5c3ad8ded0f6a37fc8f9840b023a0f7c8578f8f11ca3dc42c0857f1a0900e621d80f501de01ec03c810d0f221d6c7b580392591043621d8dff23e60c1c96440f5808e027c35e843b0dee04344f288d1079a03d47b8410d813e03fc04f86f7008e043445e88e50ac63ebc411410d813e1bdc35e83cd1ee2166c07a805f80be2312077c047013e001442886f7079a479c07740f5a1ea160486140ef800a10ec431885b0ac62064037c921013d011e04f800501820ea4023800d0dee2124062806f10b6048c40c83611f5e027a037c005008e00340778848808f011c037800d08761e1c077c307018901be023807b00f2003421d878721824b22023c04700f601f47ad87531cda0ec41ef806e81a70034455406f80ba027a023c005018201ec03c8855001a011a02fc67511a9011e452905d0f421d6c7b588fd00730c1c0e4402b8b3e476c5098c37156236ac2f585ef1381001604f80c101a600ac07a8e510dee0014499805f123e158c1d28830800b00ac37b800d000a00e4728870100be01bc37b80ef0ac60e9402340ef91a21e1c02f92c9016a0e9441b40b580f601fc7ab908921ed01be44386791221011e40e87010cf2209a01cc005005629340868047077600e432c9062807301fc03c8147021a00ac02383bb00720aec0378005079e1af403f81d50dc603bc1c8809d9ad634c42038d64808f01ec03f80b50072076408c86bd00560d1449a80f5000a293408682bd00ee00bc023809d0bca140c1c8807b187a34842388d24823300ac1e783c0807300ac07a8119072201ec03f80791a4632ec0d28038823300140158a4d021a0af41a286bd00ee01e449a865b0e7645bc017804f00ae0e4461a8481197104361e2802a81eb00ac0028a4d015a03ce07988810ce22262079c6730cf2246205ac3911a4501be002812a8057001435e807b00fa003437b802b220e01bc05a90af14aa47640fc80f31a3603d41eb8cfb1ff22c7403d807d16d22ad468c8d0f0bba2414447831d129103d620080b681e719641c440b780ee036c1b4807b00fa2c7468880f301ea0ddc1ba87f2816b01bc0159107000a1af403d807d016a02dc8318d13025e043408c412f80fa01ec6898b1d0caa2ad467d8d0f080e04ae43f86731219046600683d700f601f458e807702321744891809719f6036c1868d0f080e048648686671215046689891a91b8904361c88d10816f01bc002802b016a2c74883800d0d7a01dc10280b70b96442484a8dc5012e39cc8d440b78056001403786eb016a) (ReplayFast.packedGroup 6 0xad43788b31012a0f0c0ff8144800304140028001100a00240d686c312a2011c0158a330ad6223a015c0050002201400481ad0d8625440238a33000a00242b585651e1e03549644009806600bc00280090002201436286cb0c762544320802b008e2a6c44940338ce600be0028001100a00bc4a890c512b100be01580471536040444c402b805623cc002802b117a000440286c50d961904476402b800a00e40048001100a1b1436586330f2a479412880470d922df4213400981be017a000c00d0056011c0178243008e002411c802b005e000400286c9007e003c019805d0d962a6c213403f861e011a017c79d007201ec017803f01da228a01fc02f001208e4027802b0f3a1e34023800500ee417447288bd1bfe0474055812d011601548a4402f801208e4027802b0f3a00bc82e801711c900be02380af115500260008005005e1e34004803f00de005c015406f91564344464405d8fa6001435186c5018100fe0158243008d00be017879d0f1a00e403d803e8013002403f807b0fa63d5c29b802b0f1a011c037805d04864344466400980ea10ec000878d000a0024017c02f035901d621d802b0f1a011c1218008809f013c03f807b0fa63d5c015879d008e001400780dd0cea229c489905d0066238a027c5370056011c18780ad00dd00ae027802b0cea0382027c00d00021e740238005009e01d443988991126417432090c510f61b2c4a886c50bee43a443b40758ce622dc11e8958809f0414000878d000a21cc8688355037a21da01fc03f191e4174068403f9146434445e402f8f3a1e3403d807d0d4a0ecc1aa88a28013001401180b48003003400480010109002600b809e800300041a8879d015600043ce905d0cde23ca000c00100ea03ca000c075000a0d4404f878d008e01e403e800104724344004844d065217e406f892d060232c41428cac8013027c3c6800104720d6408e83550d5601d453280088003027c2d2804700ea1e34000844d1c3600bc25280098fa601ec03f8008805f16943c6844d1c361f4c03d807f19a6013c5328009814a19dc2bd888a8003027c0ab80770f1a027c00280bd0b4a01d43ce905d0fa61d543f480470c9a01ec03f8079018a1aa43558337007e0af459480091246037c2208301017e00bc00083530c16328c6438893126e19641dd86730afa329c1f48ca0805f169403b8047007e0af4491807b00fe02742648cd506a63422004c077008e02f401f82bd005e0cdc00480b300f601fc08e8133021604241ac80b71cba43b40518d0514ba30fc68e817701d1028e35f80a3008d02de03b8047057a00bc08586bf1382028e32d916e807f0cdc354807701a602dc0518b1d021600bc01f80de816f011c03b807b00fe01f468b866302162a92051c04700ee127c06f803f005e04cc08580a30fee0f1c06480b681bf039c00240d3866e1aa42d2800500ee034c06f84c9124600fc073c12d11a9037e03f807d1a860d4c67240d380f201f464f8353000100fe0028301008e01dc01482410bfe0d9c170825112a219ec01f40c580ea027c0238077018a2ca40c78005025a037a062c09f0f1a0d5c08e8eee813b01dc02382bd005e132404e8039000a01fc1dd81a9022240c40628301070609e46b48d85080e34f204ec03900f601fc69183bb035240c404e40c58072101400286c900ee04b40e188671c8a3d6c4a240bd8d720cd41ab811d0eee0f9c62e40758072027c40687b70f1a011c03b82b5017a0f441298047079a1f3c2d28039056a08e41ac8355023a0cd47bd8f61148e0f7c204831b19e220cc44b8549099201d205ec0470f1a027c00280bd0066003c11c90e306aa0cd47bd81af0cfd02f601c8005013e20343db878d008e02f411c8209001e1ae419a86b706ae0aac71740bd8f1a1f4c1aa86ab021e029603d807f0af624da04fc79d008e0314015809f1222034c47280bd014a249a069d05d01a5029604f80c5122200ac40687b7123e034c3e9878d00f601fc073823921520d5204fc0c5005620343db87d30eaa011c002807b00fe01e403e8f5701de03d404f8937001a01740378f6b056a04b442f83010142212c658828b1959027e11c809f001a029204fc047017a12943ce878d0fd200141a88355013e02ac09686a922da0c0409240f580fe01ec3e98f570f3a1d54023807912260034453905d1ed6238c019885881df01fc03d87d31eae1e74023800501de003c489803311c6417400688a681df01fc03d87d31eae02b449b80e7001a0172073c047000a00e41a8806f033204b2056c79d008e001403f8079094a02f400680ab014a027c09680a108b20c04661828b1975029600288b50cde0122015c0df014a037c33b8881005601fc03d87d31eae222c3ce8755008e01e482e8f6b10f602b442240c58cea0314070c679112503760238005001e24dc019800d01550316062800d11690316493807f00f61f4c7ab879d0eaa011c03c83511ed624dc055803310cd029633b8886808f011c33489670cde011e85f8954807300e411c80a48073011c002803912b200dc00688b700f601f484183c911e5029602380050072256401b800d116e1bec052807b07162ea46e690cb1132019c11e8d06808f001402380c50c8e1b2a062c00500721b143618951018a0344006928d15110346006889e818b001436189510d8a)) (q (ReplayFast.packedGroup 6 0x158c6018671071e2cb4560909114420e5435e86c1151a0f8456e8aeb056a2a4a033cc1705122e9403386bd0d7e01cc18d86c10cde2d5c0bc915116f62c4433a86770ac62cdc6018297071e2ef456380a121222892039c6bf003d01c635f814f005d019e5f8827d182d01966168ba518323b5c23e8c2080bb304c2388c0e808b1b7c3cf92d8808719bc01dc04300760172021c045003e2d343de804280bb069c4dd4045803e455c5a64043803e2d3435e85c11c8e2b7c90785e924b202e405d816c8077007c4908b4c806f05e44f3869d14cd007e00f809e80630ad41e7803705da20cc1968249006217d4043811680630ad41e7803705da0924419832d010600c201bc3cf0102025404d8117006306a40d28088805b011c02f401f9ae2007a013c2390145007e56f839715be007c0138243001e003404288050f1a15a411c800d1d020d646978ad2804f007c04288050f1a00340138adf001e08e45448e81067d009e582801f80221b2400f8141004e109c045800d0d9200b40bc867115be29ba016cbd304722b7c0074027811610ec00686f9003e296c5538aaf13de041c54b8adf0075007e008819a8037168c6d2401585722eea008c0110df60fcc94440118036293400886fb002a0fb401b801e802b004401685a900360054022829f0062025c0138220805b0e5c00dc01b002a00b41038010806f1bc427f86ee805b005c2e4402787aa1174931401b802208ec00884910036031c06b80a680370e5c00880450df6006c01386f30b8a007a013c49107e20fb4649835b0bda025c755401b8df60f540138491192617b42e286eb0442036a00acdcd0023011437d807b00220f4c00a83ed07421bec4ff8efa802b004400a9055006e024c3648e4711a5005603d86c9084e00441e980730df60034013801500361a5472784ff005a12d43e7832b0bce1a840a6804319d633846738ced01e217740f687c8805b1bec00883d3004e01ec00d869509fa0054039800f005a09fc3f7401b8022006c195802d802a00441e986fb083e1bac2b585e925a5006e34680110036005437d83d3004e0114016832701b6108c284809905060172016c84f25b9006e37d801107a60fcc82c40158df600441e9802709e6006c00a85c707e61bc2013c30d07b1006e279801100f61a545d4801b25ae206a00dc011002a2ea420d807b00e6036c64980fb089e2f840658230802b004436483d30df6178428887cf002a00dc4694011804e004401b801b1d661704632402780fa006e37d807300f6004401b86c9001a42dc469856b0a4a3a5c03f800f23da382c1b68273030a060c4eb401187de00445d5401587de1bec20f4011854e4154727807b001a319c008800f1c7201c413f846303e5004682a830d054e319c00a886907de393c03d8073002200b41a38463004e4c7c3f74011a0aa0a9c00a807b00e61b241e482bf0022019c35986b71c9e006c2319055061a319c1f786fb1bf2198c0328e5d009a03e42e687d080cb1a0c20a806480cf21a41f78e4f004e342a008d055061a0a9c633801510d20fbc727807b00e6011437d8067057e37e44b8813f046a31e4013931f02360044032402784060df200ac2a720aa0fbc039800d004a00540138081010e4374127800f0152319c26792df08a902a61c5829280f702a4343807b149902a603d80730df61bbc1f680aa80f701ec72388a10d0e0f4c03d86230df602a420f86eb19fe22a447340a9864e0cbc053407b80f63c3c05480ad108e14b2056c6fb006e0f4c3648eed11a502a605483ed00e602ae7148a4c81531bec3778687149a37f4787407b80e621a41f787a90aa608fa039c07300f60a9c787407b806e01ec03990b680f700dc0068073008a01ec00780ab050e0a1414080a90aee432c0db841907e605b41a1817316f102ae37d82851f5101ee13386230b4201ec06188f525ae33f46e98dce80f7099c37d80ab1c4901ce13388a1015a14b41cf90cb026a1bec52685350d0e10ac03d85390baa01ca056c2670a5a0e5a055c623026a143c64980a78b8e2f42022c5cb0089007e1ea801f083a0844685404586761bec05580ad015e031c0d880ab015a1dcc0578397018e20941ea8327012a029c02240af8ee620945e840ad8df602ac19d86f107e606c41cb86fb067602ac37883f30362003c11c843b10d200dc00685350d920f4c8f3856925a615841b781e917a502ae19d8a4d11ce1bec2cd8dd307961ac40c0858f0de2428467f832f1f761bb483b40a381460c4a052c3ad009328a4339804881473a0409d408581462e2400680a30096149403f856b0ae202149478e0302f610c2051c0a3013f1b2404f88d28147028c1cd81ad008623aa051c1ad014623ac0218e470b82429427e815e814706b436186c916de19bc5a7409f8cde08ba04ec52f086a49fa042c48f112101fe35f8229097e124c2a3407d873e04a203dc1350d0e3f9c94f40798d5e30aa000c001136d01de000878080eb2d94037c66f00ea2d7c0378b3d0ace1ef44e540758cde1bdc0378b3d0ac6381c4e5406f8cde39441d28b8916be15b44e5405f948a19dc5b2405d84c2003a027c66716c500161f680050a41011e337803f8ce6290a01cc00d0cde29ea019c03305a20b545fd403397c60b345f2402f80262f0a015c43b16e900262b38b4c800b0fb41ea86fb0696) (ReplayFast.packedGroup 6 0x13bc606847f182e0a1c0038c0117ce000423f8c1704f6000c10f816f00261abc35986df0d7a1afc3588e2700e22f342ab816104ca302c1028b550cbe0b9c5fe819b059629442238a40807b11b423c8c0f006a3032017c0010dba1b5c35e86bf25d6111401740218026000435e8020806700d400980070dba1af435f84271f2e30c46048c2d1842133434c818a804309ec03c401d851e0002009c01d00021b7436f86d70042062414780130e0611cc23f8bc7006a2f12010c073003a000400386dd0dbe1b5c35e86bf0d820a0c53a806d05de265c010808d177e2f0416a828f07c61c0a010c0010d7e1b040c4814c803b00840008033182e00f46098045003a303a022c46d182500f607d877c806700cc0108001006a303423d8ecf182500d600086bf2569008672d84f3000203ec0038c010d7a145401082870106192c5f38c0f04f6183400182f508ce01fa010c001182e0084606804d1fca00ce2398c0e804311fc60b401d82b611e4606400b803e2d5a000c01d0002002c00386bd00422e8c5c98033173a021c14a8b910c96183417a8b8b25c211b45cf40338016008423c8ba28043002c2ec800b090e2f7435f844f001600045fb801d0dba10b497090db24aa2ee45f7860d05e900760058007172e001c2438c068003002c00e86bd000200842138c2c804309e4609400180020b2435e8044800300d413c8021000e002c019801d0dbe1b5c000838b164a0b9c01e847d18320db46104001806a09e401080070066007435e8051164a3a9c1c78379000201cc0f3805b0d3e01645888be9080e2f5202dc007179605dc5eb40598d7a1a7c3028b848003001c005805b1812306c5e781f5000201946184051806a09e40108007001600cc075801d0dbe0b9c01e8c0917e22ffc60c80651f2e30c47ec8c28807b1af40398690806b001c010801d01260a6a010c03304de0082019c03304d62e62019c01d00c22e9403986bd000e2e5c0058ba30d3e2e144b686c1006a03c436f829b172200cc8a8823d05de0b9c7c88b2517423a9c1bc84d917362e3417b81f500ed007601e801d0016014402c86210c4e30b4618805d17e209ac60b405d8d320be435f847d1842113c97084b5141e2ef202cc00b00a2007460c827900b9014600e807a807b007400580071812301c5cb862108e2301200ec007003a2e5c0058489180d0076005803d003a1a5c34f8c2f0c4e002c23b8c24803b00f400586bf00a211dc2448c25183e398c313844f25c2016461784b5177200745f7403d80161afc5d1869f00a211bc5ce8b9f089e4b847318627096a2e2c02c8ba71722007617c8a0e8017002c3198087000e1abc35e8427052a01f40b78081096a11fc04a84c10996007432e862700ce00f477c409589162e72040c00b0c66021c00386bd052a109c35786d70d7e113c71984ef0c4e145407b801d0cba10d4912401d800e1b7c17786bd1aee146c00e407d80161af431285710016159c958401d803a0f8a01ec00708ee0a5c60282d517d900ce5c8860717390076003803317662ebc1658bb0801700f404380070dba1b5c35e807d0c96183400e8b97172202545ce8467173e13bc30e8621174e2e4c5ed809905ea1dac5c587c5010203dc5fc8515174212d40058b95062219142f540959722001c5cb86dd0dbe1afc22784cb096a0dac1778b8b012e105c286850f0e4a4b043b680db17b60c545c9401d810e025404d848117d63f9402b801c8137021c04a84ef17c2026204ac09b012901f65d28bf100fa026a03dcba500c309e45cc403d80f6021c04a8087000e1afc04d8b9717362e7c17b806108ce2e7422784c1099612d45d08b8b09c200f407182d51bba07ac5c7409b800e1b7c35e86bf090211d460e8c05089e132c25a82ef176e0b5414b816f130502565c8847517d901ee03d80950dae187437740998dbe14642888f55012f1afc04f8a4a812b2e9403ec6dd0dbe1b5c03e8fe500ae0226009870280f7024c5d2808900f5024e35e864a81131af46da864b0125021e0438089050a09ac35780591fca18b404986bd084d024e6138475174902260438285011201f45d2408988fe021c142807d1739021e0438c0d17321afc66b904e810f12045cc40838d7a057203fcc0d09962ed203ec48b00f712046104067977a2edc23b8b8a80a3120c23d8ba2808b01cc1ca400780f6001a00ec013177d001e03386d7008a4b642d9800704ea007407e807d1e5a1a4a00ec007051a0a2c60984871731001e022806725b216cc003833301f201fc00e8e5b00a230b42438ba480a31af435f8083010e01441ca40878d7a1afc00f8b8481071af43218647256d001e35780d9000d01fe2d992d90d5e03f4058918b0665011603380450dae0074066807f040a0804358855680ff18546ef404580fe007403386af051609c413e82891daa48a4316804508c2377c96387e502ca1afc4c68b09031901fe192832d0dae1bc45a482a3008a0a0460b401d803a05ac03386b30d62098c1748382803b019c35786b3003a033c06c830b06120684003407d8d5e02c42c6401d8d66019c13191210dba1b5c35f801d073a17ac2f880fd0a2a0dac597401d8d7a0072033c6bd0c96019a03dc6bf003e0cac35e839480cf1af4039825b0dba22b435e84270d7a1afc039831b0d82305c13e806700762e145468b75161a))) (q (q (ReplayFast.packedGroup 5 0x2c347af81c905a6008c528402b8bae00aa004c00913b501161ca89db002e0452020c6f9141200a4414403180622822010c0a1004208e474090830f161e3414e8df50f620bac709831b223500fe01f85d70ce6294402280410d0a1b52020ca21001a2a3400b8b4d024e010400a801d056a31b47b083c30d7205f2022ca21001a2a34586803f0ce6294400b8b4d024e175c03483df08161b543d886850f1a00546ff801d07f22b0201fcb750ce6294402080350da900ee3de8e470b82419c72886fd22ae17a401d80bb00d500f621d8014800300043e1403b800202e201cc001012100de0008aac806b00043dd40338002254a017c0010b2900b60008ecc805300046d3402580023262011c0011ba500765108069151a47245754003803e000c5c480228007007c5c480030ad62ada001c011003e000c70190b700372e2400f4015802a248400e40158002007437b806f041600540128a4300363cbc01d856316b1009600e867300e900760128c73003a0096012805f001a009453e85b516ca005401480850486201456d878d06720d5411c80210cea2c7a014c5b5004a2d94096822c804b19bc012800d002a29ec0148ad9008e00841124029802a00c401f40258b6a191c11c80390b6a2f4c3378aaf010a20143c68e8115b2090c01f40219b5a17ca00ac0150b6a00943de8020804b00a44e2802903ed005600f800d00420054045808506022014012800f047229b43c687e91c7a0d5408e86a9024a284a012c0150cde009401689411cc900b601489ca804b009400a808b0cee00a40168985038a2722016c021002a19a40098b6a802b00b400a802901aa2712014c5710b6a008401482a100421bf4006816f0c0621b410c40298ace01bc59d4015802a000c0458aae804300a4010807516da158459e805f16ca012c0454021805219bc2b5802116cd00a612c8b5e804315b449089c4803b19bc027401980021e0a00accc7002216d2009ce650bfe00a400c85a10df23a640f88171028a005406d400386d2022c36286c90006003400f80070b4a18fc365880d0f6e005c5c48f7d006d001e00f8017072d000e001863306d2066c720929516fa1a1c00f85f705464a747c1825d002e3bc42928e29069a0ef41db923b0dde179436c808e8007000c5e98239001e253408e8e0b003d000e1b4800d01162a1c3cb819b02820122000c0030026000435786bd003a001c0108426800f000c000800712621b7436f86d70111001e001801300021abc003801d0066008613b862a803b0074001400780261af401090d5084e309c2368c2c8007000c60784730042305a001c001007a304c07d802f006a) (ReplayFast.packedGroup 4 0x4a2c1ac400f800600440078019002a00341ee8035003b00542b589f8801f0214402878d002a003c00cc0190046008400e8a4c8047004c00f856b2169007600f85250032007c0018039003a0f6c63484c280430f6c01a401d803e000c01c80190986004c44a867312b5006600f800311ce0214402878d001a0e5c1ed801918d23204927819f006e0cd42b48357023a136a007c00d004e003a00dc00d0149006629385290d6a018c02a40138026005600b801e802719dc00d866f0499002686e818f1cc90016106811f01c90006000804500020034546800900820114000c3a300021be4002802914110016000843b002a1be451080130046001457540138002257c0098a92800b00641ca400180022e14333868517050006002800100622a4a000cb85000200fc4c84005802a00040068a8d15d600145108069003a2c0c08e8e0b16990016575801500022dd40068a8d161a06ec1ca8175000a2d3401081971c21001605081bb02ea04e465e4001872a00044af80051525008e006802b1519000601180010745008e0068a8d15d60f4c37d8015004628841d187cf0057041c5a6402387460bec549400993b6288408f80090b3e00ac0118aeb005e2c34106802d05ae2942016c3cd0059008e00a859f023e375c0ce91c90f161e441068e6d0eb6)) (q (ReplayFast.packedGroup 3 0x667058f870436003e00680190db221b400c85a5001d00667c2801d1e4a015c025852510da0e443699001071a006c96d801f149a04cc02b804b0a4a1c1455280190065007e86f8aa51499003e025800e803b012c0084017802e004200dc0570291006604e8024802b05e4001c66f0003000c000401380060e8a008c0030729003e00182568013000c0ba40078006370a002cb7b0007005400c801f001a004c0038003149a001444a805300390016007800700420054526801f0006004438a801b010a20143aa8013003219cc50f800500120e1200dc0150035008600a800d014a007c003800304720214402878d0b4a) (q (ReplayFast.packedGroup 2 0xc4e84005801e000400289bf0006069a002c00f008500064908000800700ec000c00f0026000433b8003001a00540058011000a00d437c803d0012041c0034005800a157c005400f802e003c0d183a5001e040c3248018801f003c49081db00361bdc949836c80372484006800f226e3c9410c86d923a5) (ReplayFast.packedGroup 0 0x50ace157c003866f0002000c4e640078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29172 : (runProg 6 (evenMask 217) (s29172,get4 s29172 0) p29172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h80 h84 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29172 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4989,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1598 127),(R Z6494 u28 28),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2556 u114 114)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4211,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5397 u114 114),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6901,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,(R Z2849 u63 63)⟩,⟨⟨Z387,Z4439,Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5632 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z7298 u80 80),Z2030,Z2030⟩,(R u126 Z3306 126)⟩,⟨⟨(R u44 Z564 44),Z4749,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1392 u123 123),(R (R Z5857 u114 114) u120 120),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2325,(R Z7761 u28 28),Z2325,Z2325⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3988,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z5045 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1657 u80 80),Z6622,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2649⟩,⟨⟨Z293,Z4256,Z293,Z293⟩,⟨Z1028,(R Z5458 u114 114),Z1028,Z1028⟩,⟨Z1902,Z6950,Z1902,Z1902⟩,(R Z2903 u64 64)⟩,⟨⟨Z453,Z4560,Z453,Z453⟩,⟨(R Z1205 u20 20),(R Z5732 u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2100 57),(R Z7355 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3372⟩,⟨⟨Z621,(R Z4820 u114 114),Z621,Z621⟩,⟨(R u84 Z1438 84),Z6006,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 Z2388 126),Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4039 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),Z5275,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,(R (R Z6783 u28 28) u80 80),Z1712,Z1712⟩,Z2677⟩,⟨⟨(R u7 Z317 7),Z4319,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1072,(R Z5497 u114 114),Z1072,Z1072⟩,⟨Z1951,Z7016,Z1951,Z1951⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z483,(R Z4640 u120 120),Z483,Z483⟩,⟨(R u121 Z1270 121),(R Z5768 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,(R Z7491 u28 28),Z2180,Z2180⟩,Z3424⟩,⟨⟨Z657,Z4866,Z657,Z657⟩,⟨(R Z1496 u125 125),Z6126,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u127 (R u107 Z2433 107) 127),Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R Z5337 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u107 Z1808 107),Z6884,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z336 7),Z4372,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1107,Z5568,Z1107,Z1107⟩,⟨(R u7 Z1990 7),(R Z7080 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3209 126)⟩,⟨⟨Z522,(R Z4699 u120 120),Z522,Z522⟩,⟨Z1337,Z5821,Z1337,Z1337⟩,⟨(R u44 Z2254 44),(R Z7643 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3470⟩,⟨⟨Z703,(R Z4901 u120 120),Z703,Z703⟩,⟨Z1554,(R Z6342 u80 80),Z1554,Z1554⟩,(R (R Z2478 u46 46) u64 64),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z761,Z5014,Z761,Z761⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6526,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u54 Z2579 54)⟩,⟨⟨Z247,Z4216,Z247,Z247⟩,⟨(R u84 Z1013 84),(R Z5404 u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u36 Z1837 36),Z6919,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2863⟩,⟨⟨(R u65 Z415 65),(R Z4447 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R Z5639 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2047 36),Z7314,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3325⟩,⟨⟨Z586,(R Z4778 u114 114),Z586,Z586⟩,⟨Z1423,(R Z5869 u120 120),Z1423,Z1423⟩,⟨Z2336,Z7801,Z2336,Z2336⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z5202 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z6666,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2660 u123 123)⟩,⟨⟨Z298,Z4272,Z298,Z298⟩,⟨Z1046,Z5468,Z1046,Z1046⟩,⟨Z1911,(R Z6961 u28 28),Z1911,Z1911⟩,(R u57 Z2946 57)⟩,⟨⟨Z462,Z4575,Z462,Z462⟩,⟨(R u84 Z1213 84),(R Z5739 u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2117 121),Z7364,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3378⟩,⟨⟨Z631,(R Z4832 u114 114),Z631,Z631⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,(R u126 Z2394 126),Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z5295 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1729,(R Z6791 u80 80),Z1729,Z1729⟩,(R u84 Z2701 84)⟩,⟨⟨(R u71 Z321 71),Z4331,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R Z5536 u114 114),Z1076,Z1076⟩,⟨Z1957,(R Z7053 u80 80),Z1957,Z1957⟩,Z3071⟩,⟨⟨Z487,(R Z4663 u120 120),Z487,Z487⟩,⟨(R u121 Z1277 121),(R Z5775 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,(R Z7522 u28 28),Z2187,Z2187⟩,Z3441⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4879,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),Z6162,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u107 Z2438 107),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4100 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),(R Z5349 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1821 36),Z6888,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R u7 Z340 7),Z4391,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),(R (R Z5574 u114 114) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1996 7),(R Z7135 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u107 Z535 107),(R Z4712 u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1341,(R Z5829 u120 120),Z1341,Z1341⟩,⟨(R u44 Z2258 44),Z7721,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3498⟩,⟨⟨(R u7 Z710 7),(R Z4949 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1579 u63 63),Z6366,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2502 u80 80) u108 108),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z773,Z5019,Z773,Z773⟩,⟨Z1633,(R Z6546 u28 28),Z1633,Z1633⟩,Z2620⟩,⟨⟨Z270,Z4228,Z270,Z270⟩,⟨(R u84 Z1017 84),Z5410,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1876,Z6925,Z1876,Z1876⟩,(R u127 Z2868 127)⟩,⟨⟨(R u65 Z424 65),Z4515,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R Z5650 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7333 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3335⟩,⟨⟨(R Z596 u108 108),Z4792,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1429 84),Z5974,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2345 u125 125),Z3569⟩⟩,⟨⟨⟨Z35,Z4019,Z35,Z35⟩,⟨(R u65 Z853 65),(R Z5232 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z6710,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2665 u123 123)⟩,⟨⟨(R u7 Z306 7),Z4284,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,Z5483,Z1054,Z1054⟩,⟨Z1921,Z6980,Z1921,Z1921⟩,(R u121 Z2952 121)⟩,⟨⟨Z472,Z4584,Z472,Z472⟩,⟨(R u84 Z1225 84),Z5745,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7447 u28 28) u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3385⟩,⟨⟨Z646,Z4852,Z646,Z646⟩,⟨(R (R Z1471 u30 30) u61 61),Z6054,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R (R Z2424 u43 43) u63 63),Z3615⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4067,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5301 u114 114),Z917,Z917⟩,⟨(R Z1760 u100 100),(R Z6843 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2735⟩,⟨⟨(R u71 Z326 71),Z4343,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,Z5544,Z1082,Z1082⟩,⟨(R Z1974 u118 118),(R Z7058 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨Z491,(R Z4675 u114 114),Z491,Z491⟩,⟨Z1288,Z5781,Z1288,Z1288⟩,⟨(R u107 Z2230 107),(R Z7589 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3449⟩,⟨⟨Z685,(R Z4886 u120 120),Z685,Z685⟩,⟨(R u126 Z1539 126),(R Z6234 u80 80),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u127 Z2443 127),Z3733⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4116,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1001 84),(R Z5370 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u36 Z1825 36),Z6892,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u7 Z344 7),Z4408,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R Z5584 u120 120),Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z7178 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z547,(R Z4724 u120 120),Z547,Z547⟩,⟨Z1368,(R Z5839 u114 114),Z1368,Z1368⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z7742 u28 28),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3505⟩,⟨⟨(R u7 Z719 7),(R Z4963 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1588 127),Z6394,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2506 u80 80) u108 108),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3975,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z5038,Z780,Z780⟩,⟨(R Z1653 u80 80),(R Z6566 u28 28),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2642⟩,⟨⟨Z289,(R Z4243 u120 120),Z289,Z289⟩,⟨(R u84 Z1021 84),(R Z5428 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1895,(R (R Z6936 u28 28) u80 80),Z1895,Z1895⟩,Z2888⟩,⟨⟨(R u65 Z431 65),(R Z4543 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5726 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7338,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3352⟩,⟨⟨Z602,Z4806,Z602,Z602⟩,⟨Z1433,(R Z5990 u28 28),Z1433,Z1433⟩,(R u126 Z2380 126),Z3579⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4024,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R Z5265 u120 120),Z864,Z864⟩,⟨(R u65 Z1701 65),(R Z6764 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u36 Z2669 36)⟩,⟨⟨(R u7 Z312 7),(R Z4304 u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1062,(R Z5491 u120 120),Z1062,Z1062⟩,⟨Z1928,(R Z6993 u28 28),Z1928,Z1928⟩,(R u121 Z2963 121)⟩,⟨⟨Z479,(R Z4628 u114 114),Z479,Z479⟩,⟨(R u57 Z1242 57),Z5761,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2140 44),(R Z7469 u80 80),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3412⟩,⟨⟨Z651,Z4861,Z651,Z651⟩,⟨Z1485,Z6082,Z1485,Z1485⟩,(R u107 Z2428 107),Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R Z5310 u120 120),Z943,Z943⟩,⟨(R (R Z1764 u100 100) u114 114),Z6861,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2761⟩,⟨⟨(R u71 Z332 71),Z4355,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1092 54),(R Z5560 u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1981 7),(R Z7070 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z515 u43 43),(R (R Z4683 u114 114) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5817 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7594 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3455⟩,⟨⟨(R Z699 u80 80),(R (R Z4891 u114 114) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1545 126),(R (R Z6310 u28 28) u80 80),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u44 Z2459 44),Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4196,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1005 84),Z5380,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6896,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u71 Z366 71),Z4416,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5611 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z7293 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u44 Z553 44),Z4744,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1375,(R Z5847 u120 120),Z1375,Z1375⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7752 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u7 Z725 7),Z4984,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1592 127),Z6442,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u121 Z2547 121),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R Z5006 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1600,Z6502,Z1600,Z1600⟩,(R u54 Z2567 54)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4212,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5400 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u36 Z1834 36),Z6905,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u1 Z389 1),Z4440,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5634,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2035 36),(R Z7300 u80 80),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3318⟩,⟨⟨Z574,Z4774,Z574,Z574⟩,⟨(R Z1393 u123 123),(R Z5858 u114 114),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2330,(R Z7768 u28 28),Z2330,Z2330⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3995,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z5051 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1658 u80 80),Z6626,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2651⟩,⟨⟨Z294,Z4259,Z294,Z294⟩,⟨Z1032,(R Z5461 u120 120),Z1032,Z1032⟩,⟨Z1903,Z6953,Z1903,Z1903⟩,(R u57 Z2940 57)⟩,⟨⟨Z456,Z4562,Z456,Z456⟩,⟨(R Z1207 u20 20),(R Z5735 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2102 57),(R Z7356 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3373⟩,⟨⟨Z625,(R Z4823 u120 120),Z625,Z625⟩,⟨Z1439,Z6010,Z1439,Z1439⟩,(R u126 Z2390 126),Z3596⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4044,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z891 84),(R Z5286 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1723 36),(R Z6785 u80 80),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u36 Z2678 36)⟩,⟨⟨(R u71 Z318 71),Z4320,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1073,(R Z5500 u120 120),Z1073,Z1073⟩,⟨Z1952,Z7025,Z1952,Z1952⟩,(R u57 Z3020 57)⟩,⟨⟨Z484,Z4644,Z484,Z484⟩,⟨(R u121 Z1271 121),(R Z5771 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u108 108),Z7506,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3425⟩,⟨⟨Z663,Z4876,Z663,Z663⟩,⟨(R Z1497 u125 125),(R Z6130 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u107 Z2434 107),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),Z5338,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1814 u100 100),Z6885,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z337 7),Z4379,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,(R Z5569 u120 120),Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z7097 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u107 Z523 107),(R Z4700 u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1338,(R Z5824 u114 114),Z1338,Z1338⟩,⟨(R u44 Z2255 44),(R Z7650 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3471⟩,⟨⟨(R Z704 u80 80),(R Z4934 u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1574,Z6354,Z1574,Z1574⟩,Z2482,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z769,(R Z5015 u114 114),Z769,Z769⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6534 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2584 u58 58)⟩,⟨⟨Z267,Z4223,Z267,Z267⟩,⟨(R u84 Z1014 84),(R (R Z5405 u114 114) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6920,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,Z2864⟩,⟨⟨(R u65 Z418 65),Z4455,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R (R Z5640 u114 114) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,Z7320,Z2054,Z2054⟩,Z3326⟩,⟨⟨(R Z593 u80 80),(R Z4781 u120 120),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u84 Z1425 84),Z5954,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2339,Z7810,Z2339,Z2339⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z5205 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z6678,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2661 u123 123)⟩,⟨⟨(R u7 Z302 7),Z4275,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,(R Z5470 u120 120),Z1049,Z1049⟩,⟨Z1914,Z6965,Z1914,Z1914⟩,(R u57 Z2947 57)⟩,⟨⟨Z467,(R Z4577 u120 120),Z467,Z467⟩,⟨(R u84 Z1219 84),(R (R Z5740 u114 114) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2119 121),Z7385,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3380⟩,⟨⟨Z632,Z4834,Z632,Z632⟩,⟨Z1461,Z6038,Z1461,Z1461⟩,Z2396,Z3612⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z5296,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1743,(R Z6808 u28 28),Z1743,Z1743⟩,(R (R (R Z2713 u100 100) u114 114) u120 120)⟩,⟨⟨(R u71 Z322 71),Z4332,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,Z5538,Z1077,Z1077⟩,⟨Z1963,Z7054,Z1963,Z1963⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z488,(R Z4664 u120 120),Z488,Z488⟩,⟨(R u121 Z1279 121),(R (R Z5776 u114 114) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u108 108),(R Z7568 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3443⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4880 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z6190,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u127 (R u107 Z2439 107) 127),Z3696⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,⟨(R u84 Z998 84),Z5350,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1822 36),Z6889,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u7 Z341 7),Z4396,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u118 118),(R Z5575 u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1997 7),Z7165,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u107 Z538 107),Z4716,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1358,(R Z5832 u120 120),Z1358,Z1358⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z7735 u28 28),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3500⟩,⟨⟨(R u7 Z713 7),Z4950,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,Z6370,Z1580,Z1580⟩,(R (R Z2503 u80 80) u108 108),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,Z5031,Z774,Z774⟩,⟨Z1637,(R Z6550 u28 28),Z1637,Z1637⟩,Z2623⟩,⟨⟨Z285,(R Z4231 u114 114),Z285,Z285⟩,⟨(R u84 Z1018 84),(R Z5412 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1879,Z6926,Z1879,Z1879⟩,(R u127 Z2869 127)⟩,⟨⟨(R u65 Z427 65),Z4523,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5710,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2078 u100 100),Z7334,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3339⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4793 u114 114),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1430,Z5978,Z1430,Z1430⟩,(R Z2346 u125 125),Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4020,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z5241 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z6713,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2666⟩,⟨⟨(R u7 Z308 7),Z4288,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1056,(R Z5485 u120 120),Z1056,Z1056⟩,⟨Z1923,Z6981,Z1923,Z1923⟩,(R u121 Z2953 121)⟩,⟨⟨Z473,Z4623,Z473,Z473⟩,⟨(R Z1232 u120 120),(R Z5747 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2126 121),(R (R Z7451 u28 28) u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨Z647,(R Z4853 u114 114),Z647,Z647⟩,⟨(R (R Z1472 u30 30) u61 61),Z6058,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R Z2425 u63 63),Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4068,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),Z5305,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6846 u28 28),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R Z2745 u61 61)⟩,⟨⟨(R u71 Z329 71),Z4344,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u54 Z1086 54),(R Z5545 u114 114),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1975 u118 118),Z7059,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z492,(R Z4676 u114 114),Z492,Z492⟩,⟨Z1296,(R Z5783 u120 120),Z1296,Z1296⟩,⟨(R u107 Z2233 107),(R Z7590 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3451⟩,⟨⟨Z686,Z4887,Z686,Z686⟩,⟨(R u126 Z1541 126),(R Z6254 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u127 (R u107 Z2444 107) 127),Z3735⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4191,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1002 84),Z5375,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6893,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u71 Z361 71),(R Z4411 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z5602 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z7182,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z548,Z4735,Z548,Z548⟩,⟨Z1370,(R (R Z5840 u114 114) u120 120),Z1370,Z1370⟩,⟨Z2295,(R Z7743 u28 28),Z2295,Z2295⟩,Z3506⟩,⟨⟨(R u7 Z720 7),Z4964,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1589 127),(R Z6410 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2507,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,Z5040,Z783,Z783⟩,⟨Z1654,Z6594,Z1654,Z1654⟩,Z2643⟩,⟨⟨Z290,(R Z4244 u120 120),Z290,Z290⟩,⟨(R u84 Z1022 84),Z5429,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1897,(R Z6937 u80 80),Z1897,Z1897⟩,(R u54 Z2891 54)⟩,⟨⟨Z436,(R Z4544 u120 120),Z436,Z436⟩,⟨Z1182,Z5727,Z1182,Z1182⟩,⟨(R (R Z2082 u100 100) u120 120),Z7340,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3353⟩,⟨⟨Z605,(R Z4810 u120 120),Z605,Z605⟩,⟨(R u84 Z1434 84),Z5994,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u126 Z2382 126),Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4027 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,Z5266,Z873,Z873⟩,⟨(R u65 Z1703 65),Z6767,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2671⟩,⟨⟨(R u7 Z314 7),Z4308,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1064,Z5492,Z1064,Z1064⟩,⟨Z1931,(R Z6995 u28 28),Z1931,Z1931⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z480,Z4630,Z480,Z480⟩,⟨(R u57 Z1248 57),(R Z5762 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2151 44),(R Z7472 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3413⟩,⟨⟨Z652,(R Z4862 u114 114),Z652,Z652⟩,⟨Z1487,Z6090,Z1487,Z1487⟩,Z2429,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4083,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R Z5321 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1791 u43 43),Z6864,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2764⟩,⟨⟨(R u71 Z333 71),(R Z4360 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u54 Z1095 54),(R Z5563 u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1984 7),(R (R Z7072 u28 28) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z517 u43 43),(R (R Z4684 u114 114) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1317,Z5818,Z1317,Z1317⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z7595 u28 28),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3456⟩,⟨⟨(R Z700 u80 80),(R Z4892 u114 114),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1546 126),(R Z6322 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u44 Z2461 44),Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4199,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1006 84),(R Z5391 u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u36 Z1830 36),Z6898,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2825⟩,⟨⟨(R u71 Z367 71),Z4429,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5614 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R Z7295 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u44 Z555 44),(R Z4745 u114 114),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1389 u123 123),(R Z5850 u120 120),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7753 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R u71 Z742 71),(R Z4985 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u127 Z1594 127),Z6450,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2548 121),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z5007,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z6506,Z1606,Z1606⟩,(R u54 Z2573 54)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4213,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1011 84),Z5401,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6917 u80 80),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u1 Z392 1),Z4443,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z5635 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2041 36),(R Z7301 u80 80),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3319⟩,⟨⟨Z575,Z4776,Z575,Z575⟩,⟨Z1421,(R (R Z5860 u114 114) u120 120),Z1421,Z1421⟩,⟨Z2332,Z7785,Z2332,Z2332⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3996,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R Z5054 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z6634,Z1659,Z1659⟩,Z2655⟩,⟨⟨Z295,Z4263,Z295,Z295⟩,⟨Z1038,Z5466,Z1038,Z1038⟩,⟨Z1905,Z6957,Z1905,Z1905⟩,(R u57 Z2941 57)⟩,⟨⟨Z457,Z4564,Z457,Z457⟩,⟨(R u84 Z1209 84),Z5736,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7357 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3375⟩,⟨⟨Z628,Z4824,Z628,Z628⟩,⟨(R u84 Z1440 84),Z6022,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u126 Z2391 126),Z3606⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z892 84),(R Z5289 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1724 36),(R Z6786 u80 80),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u36 Z2680 36)⟩,⟨⟨(R u71 Z319 71),Z4327,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1074,(R Z5503 u120 120),Z1074,Z1074⟩,⟨Z1954,Z7026,Z1954,Z1954⟩,(R u57 Z3022 57)⟩,⟨⟨Z485,(R Z4651 u114 114),Z485,Z485⟩,⟨(R u121 Z1274 121),Z5772,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u108 108),Z7510,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3427⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4877 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),Z6138,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u127 Z2435 127),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z5345,Z958,Z958⟩,⟨(R u36 Z1819 36),(R Z6886 u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z338 7),Z4383,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,Z5570,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z7112,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u107 Z526 107),Z4704,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1339,(R (R Z5825 u114 114) u120 120),Z1339,Z1339⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z7691 u28 28),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3472⟩,⟨⟨Z705,Z4942,Z705,Z705⟩,⟨(R Z1577 u63 63),Z6358,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2488,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z770,Z5017,Z770,Z770⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6538 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2613⟩,⟨⟨Z268,Z4224,Z268,Z268⟩,⟨(R u84 Z1015 84),(R Z5406 u114 114),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1871,(R Z6922 u28 28),Z1871,Z1871⟩,(R u127 Z2865 127)⟩,⟨⟨(R u65 Z421 65),(R Z4459 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R Z5641 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,(R Z7322 u28 28),Z2058,Z2058⟩,Z3328⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4782,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1427,Z5962,Z1427,Z1427⟩,⟨(R Z2342 u125 125),Z7825,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4011,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z5219 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2663 u123 123)⟩,⟨⟨(R u7 Z304 7),Z4276,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,Z5471,Z1051,Z1051⟩,⟨Z1919,(R Z6972 u28 28),Z1919,Z1919⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z469,(R Z4580 u120 120),Z469,Z469⟩,⟨(R u84 Z1220 84),(R Z5741 u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7413 u28 28) u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3382⟩,⟨⟨Z635,Z4836,Z635,Z635⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6042 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2401,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,(R Z5299 u114 114),Z907,Z907⟩,⟨Z1756,(R Z6840 u28 28),Z1756,Z1756⟩,Z2719⟩,⟨⟨(R u71 Z324 71),Z4339,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R Z5539 u120 120),Z1079,Z1079⟩,⟨(R Z1971 u118 118),Z7056,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R Z3118 u108 108) u123 123)⟩,⟨⟨Z489,Z4666,Z489,Z489⟩,⟨(R u121 Z1280 121),(R Z5777 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2226 107),(R Z7578 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3445⟩,⟨⟨Z683,(R Z4883 u114 114),Z683,Z683⟩,⟨(R u126 Z1535 126),(R Z6194 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u107 Z2440 107),Z3708⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4108,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z999 84),Z5365,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6890,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u7 Z342 7),(R Z4399 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u118 118),(R Z5581 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2007 71),Z7170,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z540,(R Z4721 u120 120),Z540,Z540⟩,⟨(R Z1363 u28 28),(R Z5835 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7739 u28 28),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3501⟩,⟨⟨(R u7 Z714 7),Z4959,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1583 127),Z6374,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2504 u80 80),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z777,(R Z5036 u114 114),Z777,Z777⟩,⟨Z1643,(R Z6558 u28 28),Z1643,Z1643⟩,Z2632⟩,⟨⟨Z287,(R Z4232 u114 114),Z287,Z287⟩,⟨(R u84 Z1019 84),(R Z5415 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1893,Z6931,Z1893,Z1893⟩,(R Z2874 u120 120)⟩,⟨⟨(R u65 Z428 65),(R Z4532 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z5711 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7335,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3341⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4796 u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u84 Z1431 84),Z5982,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2347 u125 125),Z3574⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4022,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z5244 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),(R Z6721 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2667⟩,⟨⟨(R u7 Z309 7),(R Z4291 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1058,Z5486,Z1058,Z1058⟩,⟨Z1924,Z6990,Z1924,Z1924⟩,(R u121 Z2961 121)⟩,⟨⟨Z476,Z4624,Z476,Z476⟩,⟨Z1235,Z5748,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R Z7461 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨Z649,(R Z4856 u120 120),Z649,Z649⟩,⟨Z1475,(R Z6062 u28 28),Z1475,Z1475⟩,(R (R Z2426 u43 43) u63 63),Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z5307 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6856,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2757⟩,⟨⟨(R u71 Z330 71),(R Z4347 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,(R Z5548 u120 120),Z1088,Z1088⟩,⟨(R Z1976 u118 118),Z7062,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R Z3123 u108 108)⟩,⟨⟨Z493,(R Z4679 u114 114),Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5784,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z7591 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3452⟩,⟨⟨Z687,(R Z4889 u114 114),Z687,Z687⟩,⟨(R u126 Z1542 126),(R Z6294 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u127 (R u107 Z2446 107) 127),Z3737⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4192,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1003 84),(R Z5376 u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6894,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u71 Z363 71),(R Z4412 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R Z5605 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R (R Z7192 u28 28) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u44 Z550 44),Z4736,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1372,(R Z5841 u114 114),Z1372,Z1372⟩,⟨Z2310,(R Z7746 u28 28),Z2310,Z2310⟩,Z3517⟩,⟨⟨(R u7 Z722 7),(R Z4976 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1590,Z6418,Z1590,Z1590⟩,(R u57 Z2509 57),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,(R Z5043 u114 114),Z811,Z811⟩,⟨(R Z1655 u80 80),Z6602,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2645⟩,⟨⟨Z291,Z4248,Z291,Z291⟩,⟨Z1023,Z5436,Z1023,Z1023⟩,⟨Z1899,(R Z6940 u80 80),Z1899,Z1899⟩,(R u54 Z2894 54)⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨Z1197,Z5728,Z1197,Z1197⟩,⟨Z2083,Z7347,Z2083,Z2083⟩,Z3355⟩,⟨⟨Z609,Z4811,Z609,Z609⟩,⟨(R u84 Z1435 84),Z5998,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2384 126),Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4028 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z882,(R Z5271 u114 114),Z882,Z882⟩,⟨(R u65 Z1704 65),(R Z6769 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u36 Z2672 36)⟩,⟨⟨(R u7 Z315 7),Z4315,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1067,(R Z5495 u114 114),Z1067,Z1067⟩,⟨(R u54 Z1934 54),(R Z6996 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z481,Z4632,Z481,Z481⟩,⟨(R u121 Z1265 121),(R Z5765 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7477 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3415⟩,⟨⟨Z653,Z4864,Z653,Z653⟩,⟨Z1490,Z6094,Z1490,Z1490⟩,(R u127 Z2430 127),Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4084,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R Z5324 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z1802 107),Z6867,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z334,Z4364,Z334,Z334⟩,⟨Z1103,Z5564,Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z7073 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z518 u43 43),(R Z4687 u114 114),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1322,Z5819,Z1322,Z1322⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7596 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3458⟩,⟨⟨(R Z701 u80 80),(R Z4895 u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1547,(R Z6330 u80 80),Z1547,Z1547⟩,Z2463,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4200,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5394 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u36 Z1831 36),Z6899,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2847 u63 63)⟩,⟨⟨(R u71 Z370 71),Z4431,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5615,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R Z7296 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3302 126)⟩,⟨⟨Z557,Z4747,Z557,Z557⟩,⟨(R Z1390 u123 123),(R (R Z5854 u114 114) u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2321 u61 61),(R Z7754 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3524⟩,⟨⟨(R u71 Z745 71),Z4987,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1595 127),(R Z6454 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u121 Z2550 121),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z754 u80 80),(R Z5009 u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1614,Z6514,Z1614,Z1614⟩,Z2576⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4215,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1012 84),(R Z5403 u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6918,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u127 Z2862 127)⟩,⟨⟨(R u1 Z398 1),Z4444,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5636,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2042 36),(R Z7310 u28 28),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3323⟩,⟨⟨Z580,Z4777,Z580,Z580⟩,⟨(R u84 Z1422 84),(R Z5866 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2334,Z7798,Z2334,Z2334⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4007,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z5197,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z6646,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2658⟩,⟨⟨Z296,Z4271,Z296,Z296⟩,⟨Z1044,(R Z5467 u114 114),Z1044,Z1044⟩,⟨Z1909,Z6958,Z1909,Z1909⟩,(R u57 Z2945 57)⟩,⟨⟨Z459,(R Z4567 u114 114),Z459,Z459⟩,⟨Z1210,(R Z5738 u114 114),Z1210,Z1210⟩,⟨(R u121 Z2115 121),(R Z7360 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3376⟩,⟨⟨Z629,Z4831,Z629,Z629⟩,⟨Z1443,Z6026,Z1443,Z1443⟩,(R u126 Z2393 126),Z3609⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R Z5292 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1726 36),(R Z6788 u80 80),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u36 Z2683 36)⟩,⟨⟨(R u71 Z320 71),Z4328,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1075,(R Z5506 u120 120),Z1075,Z1075⟩,⟨Z1955,(R Z7043 u28 28),Z1955,Z1955⟩,(R u57 Z3033 57)⟩,⟨⟨Z486,(R Z4652 u114 114),Z486,Z486⟩,⟨(R u121 Z1276 121),(R Z5774 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u108 108),Z7520,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3428⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4878,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z6142,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u127 Z2437 127),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4099 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R Z5346 u114 114),Z969,Z969⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6887,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R u7 Z339 7),Z4384,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u118 118),(R Z5573 u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1995 7),Z7126,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u107 Z529 107),(R Z4711 u120 120),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1340,(R Z5826 u114 114),Z1340,Z1340⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z7695 u28 28),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3489⟩,⟨⟨(R u7 Z707 7),(R Z4946 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u63 63),(R Z6362 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2501 u108 108),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,(R Z5018 u120 120),Z771,Z771⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6542 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2619⟩,⟨⟨Z269,Z4227,Z269,Z269⟩,⟨(R u84 Z1016 84),(R Z5409 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1873,Z6923,Z1873,Z1873⟩,(R u127 Z2866 127)⟩,⟨⟨(R u65 Z422 65),Z4464,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z5647 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2071,Z7332,Z2071,Z2071⟩,Z3333⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4789,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u84 Z1428 84),(R Z5970 u80 80),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2344 u125 125),Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4012,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z5224,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z6686,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2664 u123 123)⟩,⟨⟨(R u7 Z305 7),Z4283,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1053,(R Z5482 u114 114),Z1053,Z1053⟩,⟨Z1920,Z6976,Z1920,Z1920⟩,(R u121 Z2951 121)⟩,⟨⟨Z470,Z4582,Z470,Z470⟩,⟨Z1222,(R Z5744 u120 120),Z1222,Z1222⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z7444 u28 28) u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3384⟩,⟨⟨Z644,Z4849,Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),Z6046,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2423 u43 43),Z3614⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z915 u114 114),(R (R Z5300 u114 114) u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6841 u28 28),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u54 Z2726 54)⟩,⟨⟨(R u71 Z325 71),Z4340,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1080 54),Z5540,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1973 u118 118),Z7057,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R Z3119 u123 123)⟩,⟨⟨Z490,Z4668,Z490,Z490⟩,⟨Z1282,(R Z5780 u120 120),Z1282,Z1282⟩,⟨(R u107 Z2228 107),(R Z7588 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3446⟩,⟨⟨Z684,Z4885,Z684,Z684⟩,⟨(R u126 Z1536 126),Z6226,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u127 Z2441 127),Z3713⟩⟩,⟨⟨⟨Z178,(R Z4111 u120 120),Z178,Z178⟩,⟨(R u84 Z1000 84),(R Z5367 u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1824 36),(R Z6891 u28 28),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R u7 Z343 7),Z4407,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u118 118),Z5582,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2010 71),Z7176,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z546,(R Z4723 u120 120),Z546,Z546⟩,⟨(R Z1364 u28 28),(R Z5838 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2261 44),(R Z7741 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3503⟩,⟨⟨(R u7 Z716 7),(R Z4960 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1586 127),Z6382,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R Z2505 u80 80) u108 108),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,Z5037,Z779,Z779⟩,⟨Z1650,(R Z6562 u28 28),Z1650,Z1650⟩,Z2635⟩,⟨⟨Z288,Z4240,Z288,Z288⟩,⟨(R u84 Z1020 84),(R Z5425 u114 114),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1894,(R Z6934 u80 80),Z1894,Z1894⟩,Z2885⟩,⟨⟨(R u65 Z430 65),Z4540,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R Z5714 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),Z7337,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3351⟩,⟨⟨Z599,Z4797,Z599,Z599⟩,⟨Z1432,Z5986,Z1432,Z1432⟩,(R u126 Z2377 126),Z3575⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,(R Z5262 u114 114),Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2668⟩,⟨⟨(R u7 Z310 7),(R Z4303 u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1060,(R Z5488 u114 114),Z1060,Z1060⟩,⟨Z1925,(R Z6992 u28 28),Z1925,Z1925⟩,(R u121 Z2962 121)⟩,⟨⟨Z478,(R Z4627 u114 114),Z478,Z478⟩,⟨(R u57 Z1239 57),(R Z5750 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z7466 u80 80),Z2136,Z2136⟩,Z3390⟩,⟨⟨Z650,Z4857,Z650,Z650⟩,⟨Z1484,Z6074,Z1484,Z1484⟩,(R (R Z2427 u43 43) u63 63),Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),Z5308,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1763 u114 114),Z6858,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2758⟩,⟨⟨(R u71 Z331 71),(R Z4348 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u54 Z1089 54),Z5549,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1977,(R Z7068 u80 80),Z1977,Z1977⟩,(R u126 Z3200 126)⟩,⟨⟨Z514,(R Z4680 u114 114),Z514,Z514⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5786 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z7592 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3454⟩,⟨⟨Z695,(R Z4890 u114 114),Z695,Z695⟩,⟨(R u126 Z1544 126),(R Z6306 u80 80),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2454,Z3739⟩⟩,⟨⟨⟨Z194,Z4195,Z194,Z194⟩,⟨(R u84 Z1004 84),(R Z5379 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u36 Z1828 36),Z6895,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u71 Z364 71),Z4414,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1137 7),Z5610,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R Z7217 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z551,Z4738,Z551,Z551⟩,⟨Z1373,(R Z5844 u120 120),Z1373,Z1373⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7749 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R u7 Z723 7),Z4977,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1591,Z6430,Z1591,Z1591⟩,(R u121 Z2544 121),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z5044 u114 114) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1656 u80 80),Z6610,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2646⟩,⟨⟨Z292,Z4255,Z292,Z292⟩,⟨Z1025,(R Z5440 u120 120),Z1025,Z1025⟩,⟨Z1900,Z6947,Z1900,Z1900⟩,Z2897⟩,⟨⟨Z452,Z4559,Z452,Z452⟩,⟨(R Z1203 u20 20),(R Z5729 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2089 57),(R Z7353 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357⟩,⟨⟨Z620,Z4819,Z620,Z620⟩,⟨(R u84 Z1437 84),Z6002,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u126 Z2386 126),Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4035,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),(R Z5274 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1706,Z6773,Z1706,Z1706⟩,(R u36 Z2674 36)⟩,⟨⟨(R u7 Z316 7),Z4316,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1070,(R (R Z5496 u114 114) u120 120),Z1070,Z1070⟩,⟨Z1937,(R Z6999 u28 28),Z1937,Z1937⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z482,Z4636,Z482,Z482⟩,⟨(R u121 Z1268 121),Z5766,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,(R Z7481 u80 80),Z2171,Z2171⟩,Z3422⟩,⟨⟨Z654,(R Z4865 u120 120),Z654,Z654⟩,⟨(R Z1495 u125 125),Z6114,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u107 Z2432 107),Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R Z5334 u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u107 Z1805 107),Z6876,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z335 7),Z4371,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R Z5566 u114 114),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z7076 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z519 u43 43),(R Z4688 u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1336,(R Z5820 u120 120),Z1336,Z1336⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7641,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3469⟩,⟨⟨(R Z702 u80 80),(R Z4898 u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1553,(R Z6338 u80 80),Z1553,Z1553⟩,(R u44 Z2472 44),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),Z5395,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6900,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,Z2848⟩,⟨⟨(R Z386 u80 80),Z4432,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1145 7),Z5625,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R (R Z7297 u28 28) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u44 Z559 44),(R Z4748 u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1391 u123 123),(R Z5855 u114 114),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2323,(R Z7757 u28 28),Z2323,Z2323⟩,Z3525⟩,⟨⟨(R u71 Z746 71),(R Z4988 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1597 127),Z6486,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u121 Z2551 121),Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29172 ok29172)
