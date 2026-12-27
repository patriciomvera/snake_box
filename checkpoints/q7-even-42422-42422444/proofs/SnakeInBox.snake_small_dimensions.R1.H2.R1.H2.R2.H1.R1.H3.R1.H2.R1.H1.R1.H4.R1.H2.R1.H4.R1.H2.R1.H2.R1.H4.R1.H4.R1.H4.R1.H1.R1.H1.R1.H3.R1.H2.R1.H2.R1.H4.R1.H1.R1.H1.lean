import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s36280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17248821441) (lf 891813893100847152) (lf 90117)) (node (lf 14966595743) (lf 123154362925152) (lf 14966595743) (lf 14966595743)) (node (lf 846779546229620890) (lf 1116994970223149114) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224275482) (lf 7231754255613330292744) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1188989885118226438) (lf 3260711) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 10846928735012479320070) (lf 85769423781916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557105825) (lf 1008922871206674508) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321425) (lf 7453367386077380771848) (lf 15101321425) (lf 15101321425))) (node (node (lf 14027071633) (lf 3359063) (lf 14027071633) (lf 14027071633)) (node (lf 846771849111306380) (lf 9150620983040286703660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729796874311) (lf 1144037459110953056) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 7305604288900155785236) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12416458901) (lf 85768618082311) (lf 12416458901) (lf 12416458901)) (node (lf 9002857885867424759956) (lf 9150620987438333214772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159329751184) (lf 1103509462792863776) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859763) (lf 936849887898239002) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597573) (lf 3178761) (lf 936856486981271620) (lf 1597573)) (node (lf 123705863954589) (lf 774704904525938716) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356244511) (lf 1116998268757835840) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304989) (lf 828744803935240200) (lf 15101304989) (lf 15101304989))) (node (node (lf 95118293082253) (lf 3424565) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637733541) (lf 1008892085954936860) (lf 15637733541) (lf 15637733541)) (node (lf 13624713411) (lf 7517012044) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 5682263784414951669772) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013756563) (lf 3514795) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 837768494254080052) (lf 16040468655) (lf 16040468655)) (node (lf 14698537163) (lf 1103469878763061256) (lf 14698537163) (lf 14698537163)) (node (lf 925773) (lf 936849887495585812) (lf 925773) (lf 925773))) (node (node (lf 120407060603027) (lf 1035927978913873974) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 100062269636662) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 1103492970520854566) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 855785095008075808) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 7305793463174249873470) (lf 4630585349)) (node (lf 2885984291) (lf 9371756723147742019612) (lf 2885984291) (lf 2885984291)) (node (lf 106115691372703) (lf 9150593972437638709312) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424664186910) (lf 7674566185375712411656) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 1302673) (lf 3375425) (lf 1302673) (lf 1302673)) (node (lf 15637880969) (lf 819749696892747820) (lf 15637880969) (lf 15637880969)) (node (lf 55531042086981) (lf 9150593983432754987092) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 828747003226963980) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117108525670547) (lf 3391859) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 98963563282484) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449747535) (lf 1103490769752735756) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 8560289130689348747284) (lf 16040911055) (lf 16040911055))) (node (node (lf 1279039888305635340) (lf 117656804573256) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12416639157) (lf 100063075139638) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 1103512762401538096) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 828753601907441700) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 8560289158177139441734) (lf 13221798021)) (node (lf 55528894275619) (lf 864776895462899740) (lf 55528894275619) (lf 55528894275619)) (node (lf 9371806279240076607646) (lf 1008922871206674504) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140202699579599) (lf 7231916385199915925512) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 3288473613) (lf 3457353) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 94564711497772) (lf 1417261) (lf 1417261)) (node (lf 98531217785703672605851654) (lf 1035945568885309526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 936849886958714892) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10256777044239291965446) (lf 3383707) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12148170915) (lf 8265105214304626065460) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 134702523662358) (lf 16040845519) (lf 16040845519)) (node (lf 62129454063665) (lf 1071957876451164182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8117414155484147122316) (lf 7516815367) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2039993) (lf 102261292892218) (lf 2039993) (lf 2039993)) (node (lf 122609976533143) (lf 1103512763743715396) (lf 122609976533143) (lf 122609976533143)) (node (lf 141304358887647) (lf 891813892429758502) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 286727) (lf 3195139) (lf 1071957878195994672) (lf 286727)) (node (lf 12819095703) (lf 9060614244) (lf 12819095703) (lf 12819095703)) (node (lf 12685107373) (lf 9372062984415078187066) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 5682263782215928414216) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 221195) (lf 3195179) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 954848889621086236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933595545776) (lf 1144030862041055308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025113761) (lf 7453376393276635529224) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 7822239241346715402292) (lf 3288719399) (lf 3288719399)) (node (lf 44535120437257) (lf 9372063005305799114848) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 7674584206371291693076) (lf 16712016103) (lf 16712016103))) (node (node (lf 1319049) (lf 94567328743468) (lf 1319049) (lf 1319049)) (node (lf 30239992635415) (lf 7822257256844736544822) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034097808) (lf 1103486373316771876) (lf 15034097808) (lf 15034097808)) (node (lf 2007253) (lf 8560172040397571784730) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597575) (lf 3293449) (lf 909835988728627270) (lf 1597575)) (node (lf 12953329821) (lf 6715425576528734748700) (lf 12953329821) (lf 12953329821)) (node (lf 34638576148527) (lf 954868680830386240) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 8559964864919107715080) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 774698310208405636) (lf 3408183) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416508041) (lf 85769423978524) (lf 12416508041) (lf 12416508041)) (node (lf 14161600707) (lf 1117019159478976588) (lf 14161600707) (lf 14161600707)) (node (lf 6778806309) (lf 6272559594774731063308) (lf 6778806309) (lf 6778806309))) (node (node (lf 29139004465171) (lf 3178857) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 7822284277342989189172) (lf 12819226791) (lf 12819226791)) (node (lf 5436448843) (lf 1103478674856214536) (lf 5436448843) (lf 5436448843)) (node (lf 630829) (lf 7305766418486741418004) (lf 630829) (lf 630829))) (node (node (lf 120409073868947) (lf 102261292744711) (lf 120409073868947) (lf 120409073868947)) (node (lf 100617327796375) (lf 8265096208204882935862) (lf 100617327796375) (lf 100617327796375)) (node (lf 8043744303020015894674) (lf 1103512761730449446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 936849888300892192) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 2483200005) (lf 3162391) (lf 8560181067388035842110) (lf 2483200005)) (node (lf 6644097059) (lf 819740900799725596) (lf 6644097059) (lf 6644097059)) (node (lf 105015911309487) (lf 1144019866924908608) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195735) (lf 828752500516749320) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1433739) (lf 3522881) (lf 1433739) (lf 1433739)) (node (lf 1044936279761125512) (lf 837764096207568940) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 116561454579844) (lf 1117009263874310228) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805726957799) (lf 828752500785184780) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14295474325) (lf 3252619) (lf 14295474325) (lf 14295474325)) (node (lf 106114751766673) (lf 981883680853688372) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989319) (lf 1103473178103300116) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 7305604289999667413014) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88521223397517) (lf 126453166161992) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 1144014369366868022) (lf 136902151184567) (lf 136902151184567)) (node (lf 12618104422856248672278) (lf 134703731900490) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105589) (lf 891813892295540772) (lf 2105589) (lf 2105589)))) (node (node (node (lf 188423) (lf 3178785) (lf 188423) (lf 188423)) (node (lf 10773348927599370608644) (lf 864776897878818844) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 175926223028256) (lf 1144030862041055304) (lf 175926223028256) (lf 175926223028256)) (node (lf 9371954918371161194654) (lf 882806691161735176) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 5435957257) (lf 3244363) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 954857685714108460) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211393151171) (lf 1144031961552912470) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076843046387410583718) (lf 8560172032700990390284) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12282224791) (lf 3539327) (lf 12282224791) (lf 12282224791)) (node (lf 12282388627) (lf 981883681524891700) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 1103509462121775126) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 7674737329858134196246) (lf 974899) (lf 974899))) (node (node (lf 2214846487) (lf 1008922871206674439) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 1144016568389828666) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16711868629) (lf 1103512763877933126) (lf 16711868629) (lf 16711868629)) (node (lf 140204310257855) (lf 1044936279760633894) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 286739) (lf 3293443) (lf 8560181059691454447664) (lf 286739)) (node (lf 53330676293663) (lf 136348770959460) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953559197) (lf 105559827742784) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867162) (lf 6493920521460625080328) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1269899) (lf 3326251) (lf 1269899) (lf 1269899)) (node (lf 15503581351) (lf 9371900838335818137628) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 1008926169741606988) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101206689) (lf 7674755336560062316552) (lf 15101206689) (lf 15101206689))) (node (node (lf 1812127763) (lf 3211615) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 9150404814656219037748) (lf 4228243499) (lf 4228243499)) (node (lf 12101532526851584983048) (lf 136347495825508) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040681643) (lf 7674593213570546450452) (lf 16040681643) (lf 16040681643))) (node (node (lf 1269787) (lf 94567328940076) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578662) (lf 7822284278442500816950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107619411) (lf 1103503965503078436) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 828752502127362080) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335443) (lf 3244301) (lf 1071965575314260038) (lf 1335443)) (node (lf 123708011454621) (lf 810733699934355484) (lf 123708011454621) (lf 123708011454621)) (node (lf 96114251527134608856825886) (lf 963875880085143616) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690001999) (lf 7305604282303086018568) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 253963) (lf 3391803) (lf 253963) (lf 253963)) (node (lf 11879620745) (lf 1116978477548830748) (lf 11879620745) (lf 11879620745)) (node (lf 8338874188302428700867) (lf 963886875201421396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134550210374361710628) (lf 7231790286609372577804) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 46732801187861) (lf 3162479) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622125) (lf 9150449850652492824628) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996941) (lf 1103490769484300296) (lf 5167996941) (lf 5167996941)) (node (lf 69826438291535) (lf 8560172037099036901396) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 8043618171440365453450) (lf 1008911878707740736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135801968320663) (lf 9371900852629469298742) (lf 135801968320663) (lf 135801968320663)) (node (lf 186922681647124) (lf 134702523875376) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577781975) (lf 7305766425083811184672) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000343173) (lf 3293463) (lf 8560181070686570725444) (lf 10000343173)) (node (lf 15235063971) (lf 837755297698627612) (lf 15235063971) (lf 15235063971)) (node (lf 140200551866527) (lf 9372062987713613070400) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862871) (lf 7010510420318724866056) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1695879) (lf 3342661) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 864785693971841068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14228693124) (lf 1117009263874408532) (lf 14228693124) (lf 14228693124)) (node (lf 135805324288167) (lf 7674593209172499939340) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 117108525670533) (lf 3449251) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 98963563315252) (lf 3691421747) (lf 3691421747)) (node (lf 14027448519) (lf 1103489670777962516) (lf 14027448519) (lf 14027448519)) (node (lf 7584211025) (lf 828753600967917590) (lf 7584211025) (lf 7584211025))) (node (node (lf 103914386186381) (lf 116557292929100) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 8043645209526441345082) (lf 12953526453) (lf 12953526453)) (node (lf 14967038151) (lf 134706147819630) (lf 14967038151) (lf 14967038151)) (node (lf 2007229) (lf 8560145024297365651492) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1237127) (lf 3326241) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 954848888547246108) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421881) (lf 126450683117640) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 999900281473581064) (lf 1843297) (lf 1843297))) (node (node (lf 9731940489) (lf 3260753) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 963864884968865836) (lf 95119232770189) (lf 95119232770189)) (node (lf 963883583311200390) (lf 9150593986731289870426) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129454243941) (lf 8560226075896518934540) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805764245) (lf 9060319243) (lf 10805764245) (lf 10805764245)) (node (lf 169328347856932) (lf 1008905280094470196) (lf 169328347856932) (lf 169328347856932)) (node (lf 62128917192781) (lf 1103509462390210586) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023669) (lf 7010483408616565243930) (lf 2023669) (lf 2023669))) (node (node (lf 4228112411) (lf 116557293158484) (lf 4228112411) (lf 4228112411)) (node (lf 103916399583387) (lf 9150539925943575281722) (lf 103916399583387) (lf 103916399583387)) (node (lf 2040023) (lf 1103509466953613406) (lf 2040023) (lf 2040023)) (node (lf 1153061708849987774) (lf 8560226090190170095654) (lf 1153061708849987774) (lf 1153061708849987774))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 999903583229689918) (lf 1106053)) (node (lf 10625612834976808796176) (lf 126453166243942) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7084401006900703232156) (lf 1008911876090331200) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101305051) (lf 7305577260705321746440) (lf 15101305051) (lf 15101305051))) (node (node (lf 80999653353768227677749252) (lf 3260721) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 981870487385358364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5033746499) (lf 123152819290188) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 8781587002582412951560) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161191059) (lf 3342687) (lf 14161191059) (lf 14161191059)) (node (lf 7449600047) (lf 7822257255745224917044) (lf 7449600047) (lf 7449600047)) (node (lf 12175202411205714526218) (lf 1103458883646619656) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15973564586) (lf 7674638249566820237332) (lf 15973564586) (lf 15973564586))) (node (node (lf 85232590957989897410068490) (lf 98962757812231) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091763) (lf 954863182198407222) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698586323) (lf 134702523793446) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 828755800662294560) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1089541) (lf 3211535) (lf 1071971072872398928) (lf 1089541)) (node (lf 123708011454609) (lf 810733701544968220) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405487) (lf 9150566950839874437184) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701855) (lf 6493974564656153624584) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 647215) (lf 3162431) (lf 647215) (lf 647215)) (node (lf 15637717129) (lf 810742497637990444) (lf 15637717129) (lf 15637717129)) (node (lf 55530236715075) (lf 9150566961834990714964) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273252903) (lf 8191020978444014092300) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182981059645083369476) (lf 3342703) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11216124826914795126800) (lf 963869282075738164) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695823) (lf 1103509461182251016) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541343790) (lf 7674755343157132083220) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 18143888236557) (lf 9060319304) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076626847213796245654) (lf 1008906378800791606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295802005) (lf 1103492971191943216) (lf 14295802005) (lf 14295802005)) (node (lf 206716307161192) (lf 8560172043696106668064) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 11074117765) (lf 3244315) (lf 8560226106682844512324) (lf 11074117765)) (node (lf 12013887651) (lf 837755300114546716) (lf 12013887651) (lf 12013887651)) (node (lf 9371810785588751548590) (lf 6711509064) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202699612375) (lf 8560036922513145774088) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 7600842271574581133446) (lf 3260743) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11611234467) (lf 954857684640301100) (lf 11611234467) (lf 11611234467)) (node (lf 47834058006599) (lf 8486484176279750525014) (lf 47834058006599) (lf 47834058006599)) (node (lf 127008828350631) (lf 7305703363693911605260) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 8265096207105371308084) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 1103469879702585366) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 882806692101259286) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6936696433977169445004) (lf 9060515916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711622837) (lf 1116994970222919738) (lf 16711622837) (lf 16711622837)) (node (lf 14430036119) (lf 1103492972534120516) (lf 14430036119) (lf 14430036119)) (node (lf 69826438225983) (lf 828755801064947750) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1188959098322862084) (lf 3309861) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368103) (lf 1144000075715379228) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 126451354222664) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457250336) (lf 7305766411889671651336) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10805715081) (lf 3424597) (lf 10805715081) (lf 10805715081)) (node (lf 103915460010125) (lf 1035922479141126188) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466157489704943750) (lf 1117012562409291866) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 7305586274501646270484) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1319063) (lf 85770967253020) (lf 1319063) (lf 1319063)) (node (lf 101716973740181) (lf 98963563511860) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 134702523744288) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 828755800259641370) (lf 2023651) (lf 2023651))) (node (node (lf 6375858207) (lf 1144031961552699403) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 9150566947541339553850) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354475983060) (lf 5903588682303826657288) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249067233) (lf 936849888971980842) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 155653) (lf 1157564758855778496) (lf 936849889374634032) (lf 155653)) (node (lf 10671579287) (lf 1117015861950873696) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 1144016568390025274) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224209946) (lf 7305541231908302716936) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1122437) (lf 3309863) (lf 1122437) (lf 1122437)) (node (lf 10847144907794593103878) (lf 1116978477548535836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197695665) (lf 116554944118860) (lf 141300197695665) (lf 141300197695665)) (node (lf 17248821471) (lf 7674728314962298044424) (lf 17248821471) (lf 17248821471))) (node (node (lf 14027202705) (lf 3424599) (lf 14027202705) (lf 14027202705)) (node (lf 846773498580074636) (lf 1116987273641852972) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535120453641) (lf 1035951067114553440) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 828750302298767380) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1319061) (lf 85770967580700) (lf 1319061) (lf 1319061)) (node (lf 9002857884217955877012) (lf 1116991671688364084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027440272) (lf 1103473179177041956) (lf 14027440272) (lf 14027440272)) (node (lf 1728691) (lf 999900282681540634) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1138823) (lf 3211529) (lf 999906881764573252) (lf 1138823)) (node (lf 12953329823) (lf 774704905331245084) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956091) (lf 1144019866924712000) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832803997) (lf 7231799291609604079624) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3506485) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589991) (lf 9150593952646429409308) (lf 12416589991) (lf 12416589991)) (node (lf 14161584323) (lf 136347495727180) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 5903624713299868942348) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161240211) (lf 3539297) (lf 14161240211) (lf 14161240211)) (node (lf 11745452199) (lf 9150422829054728552500) (lf 11745452199) (lf 11745452199)) (node (lf 14698504387) (lf 1103472077786349576) (lf 14698504387) (lf 14698504387)) (node (lf 925741) (lf 999900282278887444) (lf 925741) (lf 925741))) (node (node (lf 120409073885339) (lf 100063074762763) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802102669479) (lf 1035927976699068470) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 1103496269055787046) (lf 14430134419) (lf 14430134419)) (node (lf 17114800375) (lf 882806692772347936) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 7674728344649111994430) (lf 1409392645)) (node (lf 6644080675) (lf 7084369465202851627036) (lf 6644080675) (lf 6644080675)) (node (lf 140200686117047) (lf 1035933474257403968) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658228184424664121374) (lf 8191075019440519381000) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1433745) (lf 3408193) (lf 1433745) (lf 1433745)) (node (lf 828759099600830600) (lf 819749697698054188) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926090784102505085681668) (lf 9371954912317672259668) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 7305604284502109274124) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 117110136283283) (lf 3424627) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460911) (lf 1144013269854912564) (lf 12953460911) (lf 12953460911)) (node (lf 5302214727) (lf 1103509461450686476) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 5903651740395191353366) (lf 16040911023) (lf 16040911023))) (node (node (lf 1279038238836817932) (lf 123154362794056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 136901614297269) (lf 1144014369366769718) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232641372183) (lf 134702926594110) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018089) (lf 828755800930730020) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 7231862348606289805445) (lf 3440925) (lf 8191291228506517274698) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 8043645193033766928412) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 116554944118856) (lf 1581121) (lf 1581121)) (node (lf 140202699579551) (lf 7305703361494888349704) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5435957261) (lf 3490121) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 94565516804140) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821732469624815622) (lf 117655261184086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394310) (lf 7305766414088694906892) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 84023517546408279781031942) (lf 3408255) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 963869283015376948) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125297862) (lf 1103489670912180246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488242360368) (lf 7305766419586253045782) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 8117414157133615890572) (lf 9060614220) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1531963) (lf 1035930175722324026) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 1103492972668338246) (lf 135804653068439) (lf 135804653068439)) (node (lf 141304358887615) (lf 909828290939273254) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 7305766433879904206896) (lf 155659)) (node (lf 14966579351) (lf 7517011979) (lf 14966579351) (lf 14966579351)) (node (lf 12685107357) (lf 105558217130048) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 5903624711100845686792) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 352267) (lf 3244331) (lf 352267) (lf 352267)) (node (lf 12282290339) (lf 8486457122796149047324) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933595545760) (lf 1008923970718318668) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101305041) (lf 7674737322161552801800) (lf 15101305041) (lf 15101305041))) (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 8264961099116549947444) (lf 4228259887) (lf 4228259887)) (node (lf 57729259970569) (lf 126451354222692) (lf 57729259970569) (lf 57729259970569)) (node (lf 16644907238) (lf 828753600833699860) (lf 16644907238) (lf 16644907238))) (node (node (lf 1515681) (lf 954857688062918700) (lf 1515681) (lf 1515681)) (node (lf 34638307581975) (lf 837769592960401462) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 1103489671851704356) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 7674737332057157451802) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1204363) (lf 3326217) (lf 936857586492899398) (lf 1204363)) (node (lf 15100813469) (lf 6862999529118679597084) (lf 15100813469) (lf 15100813469)) (node (lf 69823216705591) (lf 954868681635692608) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 5903651732698609958920) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 253969) (lf 3424567) (lf 253969) (lf 253969)) (node (lf 15637880999) (lf 1116978477548732444) (lf 15637880999) (lf 15637880999)) (node (lf 15235342531) (lf 1144040757645852748) (lf 15235342531) (lf 15235342531)) (node (lf 7047258149) (lf 6493920523659648335884) (lf 7047258149) (lf 7047258149))) (node (node (lf 46732801122323) (lf 3211625) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 8043645206227906461748) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 134702523547656) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7674701299961603538964) (lf 1957999) (lf 1957999))) (node (node (lf 6862900449933387776138) (lf 102262098051079) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015642742935) (lf 954863183272247350) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 1103496269324222506) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 999900283084193824) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630683653) (lf 3211543) (lf 8560226103384309628990) (lf 4630683653)) (node (lf 11208532131) (lf 9150404801462079504412) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309471) (lf 1035933474928508992) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 7231862342004387381256) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1695883) (lf 3547567) (lf 1695883) (lf 1695883)) (node (lf 1044936280432230536) (lf 864785691555921964) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13222035588) (lf 1144030862041186388) (lf 13222035588) (lf 13222035588)) (node (lf 131407277777095) (lf 7674584201973245181964) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12147925125) (lf 3375481) (lf 12147925125) (lf 12147925125)) (node (lf 12953460881) (lf 1008905279020564532) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 1103478675661520916) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 828750302432985110) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 103914654638235) (lf 9060614216) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515703) (lf 9372062982216054931510) (lf 1515703) (lf 1515703)) (node (lf 12618104422856248573974) (lf 134704134553680) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105565) (lf 936849888569327652) (lf 2105565) (lf 2105565)))) (node (node (node (lf 319495) (lf 3211553) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 9150449837458353291292) (lf 11611185315) (lf 11611185315)) (node (lf 1441187619047604256) (lf 117655261069384) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371954918371161129118) (lf 891813890416492552) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 3288604689) (lf 3342667) (lf 3288604689) (lf 3288604689)) (node (lf 3288703013) (lf 8486457131592242069548) (lf 3288703013) (lf 3288703013)) (node (lf 127007486173379) (lf 1008926170010091610) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266164902) (lf 7674737324360576057356) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14429708439) (lf 100064618266635) (lf 14429708439) (lf 14429708439)) (node (lf 12550824099) (lf 981883682330198068) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192783) (lf 1103473178505953306) (lf 62128917192783) (lf 62128917192783)) (node (lf 811091) (lf 8191246163922941165590) (lf 811091) (lf 811091))) (node (node (lf 4228128799) (lf 1008922871206674443) (lf 4228128799) (lf 4228128799)) (node (lf 1414162721943142426) (lf 8265096210403906191418) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1761493) (lf 1103509465611436106) (lf 1761493) (lf 1761493)) (node (lf 140203773386943) (lf 1071957877524906022) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 882809992917844030) (lf 548883)) (node (lf 53328528777233) (lf 139646433263623) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685058221) (lf 105560633049152) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253801626) (lf 828743704423596040) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1400971) (lf 3178801) (lf 1400971) (lf 1400971)) (node (lf 15503646887) (lf 963856088875843612) (lf 15503646887) (lf 15503646887)) (node (lf 1597507) (lf 119853479051340) (lf 1597507) (lf 1597507)) (node (lf 17248821409) (lf 8560199052099731406856) (lf 17248821409) (lf 17248821409))) (node (node (lf 5570224147) (lf 3244383) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 9371765743541136310324) (lf 7449468971) (lf 7449468971)) (node (lf 12101532530700077006856) (lf 139646433362020) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15235375275) (lf 828759098391920660) (lf 15235375275) (lf 15235375275))) (node (node (lf 50031738724379) (lf 94567060602924) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437512784544503578646) (lf 8265006136212335362102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839151171) (lf 1103509463061299236) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 7305649331493499338784) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597587) (lf 3260685) (lf 936859785516154954) (lf 1597587)) (node (lf 12953329809) (lf 7822230220953321111580) (lf 12953329809) (lf 12953329809)) (node (lf 96114251527134608588390430) (lf 963875880890449984) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701911) (lf 7674539163777948139528) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 385031) (lf 3440955) (lf 385031) (lf 385031)) (node (lf 15637815461) (lf 1144000075715706908) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 963886876006727764) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455))) (node (node (lf 46732801122309) (lf 3244399) (lf 46732801122309) (lf 46732801122309)) (node (lf 62126769446959) (lf 9371810779537410097204) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448837) (lf 1103492968507588616) (lf 5436448837) (lf 5436448837)) (node (lf 69826438291503) (lf 7674737328758622568468) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618172539877081226) (lf 105559827677191) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7010591510958326464662) (lf 963870382527004726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531270608053633044) (lf 1103486374122078256) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 8560145022098342395936) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074084997) (lf 3326231) (lf 7674755369545411149892) (lf 11074084997)) (node (lf 11476983971) (lf 7822257242551085383708) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833775) (lf 117653516157000) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862863) (lf 7231871349203642138632) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1433759) (lf 3162439) (lf 1433759) (lf 1433759)) (node (lf 10994466657705893576714) (lf 9150449846254446313516) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1630279) (lf 1144030862041284692) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 828755799320117260) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136283269) (lf 3473785) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959857203) (lf 1116991671688069172) (lf 3959857203) (lf 3959857203)) (node (lf 14966989007) (lf 1103490770289606676) (lf 14966989007) (lf 14966989007)) (node (lf 7584210993) (lf 7305658333195195957270) (lf 7584210993) (lf 7584210993))) (node (node (lf 88521223348365) (lf 123154362794060) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 8265006138411358617658) (lf 12953526453) (lf 12953526453)) (node (lf 16577716439) (lf 1103489673596534846) (lf 16577716439) (lf 16577716439)) (node (lf 1810621) (lf 7674728330355460833316) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 12148056197) (lf 1008892084880998428) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421857) (lf 7517012040) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332689952801) (lf 1044936277747367944) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10805715085) (lf 3342673) (lf 10805715085) (lf 10805715085)) (node (lf 103915460059277) (lf 1008900881242652716) (lf 103915460059277) (lf 103915460059277)) (node (lf 1035941177349128326) (lf 119854284439642) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 8781587004781436207116) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659209) (lf 116557292929035) (lf 10134659209) (lf 10134659209)) (node (lf 169328347856916) (lf 9150593965840568942644) (lf 169328347856916) (lf 169328347856916)) (node (lf 62128917192777) (lf 1103472079396962336) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007267) (lf 7305631313796454940698) (lf 2007267) (lf 2007267))) (node (node (lf 6375596059) (lf 1008923973335646294) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 9371900854828492554298) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843413) (lf 1103512766159634536) (lf 1843413) (lf 1843413)) (node (lf 1153061708313116862) (lf 828759099868315690) (lf 1153061708313116862) (lf 1153061708313116862))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1071961177267748926) (lf 1138821)) (node (lf 10625756950164884652048) (lf 136348770959472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1564735) (lf 105559827775552) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 7674512142180183867400) (lf 14832853205) (lf 14832853205))) (node (node (lf 81000833945388945089052676) (lf 3309873) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637157) (lf 981870488190664732) (lf 11879637157) (lf 11879637157)) (node (lf 5570617411) (lf 1117015860944044108) (lf 5570617411) (lf 5570617411)) (node (lf 6913024067) (lf 8560289124092278980616) (lf 6913024067) (lf 6913024067))) (node (node (lf 10403111059) (lf 3408225) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 8043618184630142189620) (lf 11879702699) (lf 11879702699)) (node (lf 12175256455500821782538) (lf 1103463281693196296) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15168258218) (lf 855785094202769428) (lf 15168258218) (lf 15168258218))) (node (node (lf 102815008792731) (lf 1116991672695062580) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107957927) (lf 1144014369366540342) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916739) (lf 1103486373450989606) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 7305676353091263610912) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 872488965) (lf 3244303) (lf 1044957171689521246) (lf 872488965)) (node (lf 8265006124671624773776) (lf 8486313007608072929308) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691405471) (lf 1008911876358930496) (lf 106115691405471) (lf 106115691405471)) (node (lf 52232909938767) (lf 828750301493461000) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81605370723245044590002182) (lf 3244351) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589961) (lf 810742498443296812) (lf 12416589961) (lf 12416589961)) (node (lf 46734412161093) (lf 9371927890719907987540) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808365639) (lf 8559955859918876213260) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10537312403) (lf 3457393) (lf 10537312403) (lf 10537312403)) (node (lf 91882494649641645491191824) (lf 981883680853655604) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5436465227) (lf 1103512759717183496) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332299202606) (lf 8191291198819703324692) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 15944730714125) (lf 116553870278663) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651826838) (lf 1008906379606097974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1103496269726875696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161192) (lf 7674737335355692335136) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 13221601413) (lf 3277083) (lf 8560289157077627813956) (lf 13221601413)) (node (lf 15235113123) (lf 9150422815860589019164) (lf 15235113123) (lf 15235113123)) (node (lf 9371810785588751548574) (lf 7516815432) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 122610245099679) (lf 7231889363602151653384) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1187857) (lf 3293511) (lf 1187857) (lf 1187857)) (node (lf 12550774955) (lf 963864884029259820) (lf 12550774955) (lf 12550774955)) (node (lf 56630687899719) (lf 981902374027870294) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 882806691430170636) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10256632915856606773254) (lf 3219847) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405347) (lf 954862083760619572) (lf 3691405347) (lf 3691405347)) (node (lf 16040714443) (lf 1103472078725873686) (lf 16040714443) (lf 16040714443)) (node (lf 7584161873) (lf 891813891356016662) (lf 7584161873) (lf 7584161873))) (node (node (lf 8117288054694580748428) (lf 6711509003) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622837) (lf 954865381221695546) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 1103496271069052996) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563640414) (lf 828759099599880230) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 9740205138888510980100) (lf 3162407) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 954848888547278876) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115691323553) (lf 1117019159478976584) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556703776) (lf 7674701293364533772296) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 11879456905) (lf 3473749) (lf 11879456905) (lf 11879456905)) (node (lf 846773498580123812) (lf 94565517000748) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535120453701) (lf 1144034160576168026) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755017) (lf 7674521155976508391444) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1237129) (lf 85771235721244) (lf 1237129) (lf 1237129)) (node (lf 99517816152213) (lf 1116991671688265780) (lf 99517816152213) (lf 99517816152213)) (node (lf 101553901350691461298487312) (lf 1103489671583268896) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 828759098794573850) (lf 2023635) (lf 2023635))) (node (node (lf 10805829787) (lf 123152013983751) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844221098) (lf 1008908578629353530) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1794139) (lf 6051162634893771505672) (lf 1794139) (lf 1794139)) (node (lf 17249067201) (lf 7674737340853250474026) (lf 17249067201) (lf 17249067201)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 999900284157935664) (lf 286725)) (node (lf 12819095707) (lf 126453166162020) (lf 12819095707) (lf 12819095707)) (node (lf 12953559227) (lf 1116994970223247418) (lf 12953559227) (lf 12953559227)) (node (lf 1558295504352788506) (lf 7674476113383164837896) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1187977) (lf 3326247) (lf 1187977) (lf 1187977)) (node (lf 10847144912192639614982) (lf 8043735265026314502172) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197630113) (lf 116555749425228) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321377) (lf 8191237149027105013768) (lf 15101321377) (lf 15101321377))) (node (node (lf 7674638256168252833928) (lf 3490135) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 6863008549512073887796) (lf 1433647) (lf 1433647)) (node (lf 57729259986953) (lf 9371981940512506298464) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 7305631310497920057364) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1220745) (lf 1116978478555529244) (lf 1220745) (lf 1220745)) (node (lf 9002857885867424645268) (lf 1144013269855240244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329751184) (lf 1103478676735262756) (lf 123159329751184) (lf 123159329751184)) (node (lf 1108019663920054450) (lf 8560145018799807512602) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 1204359) (lf 3227913) (lf 1044942878038360132) (lf 1204359)) (node (lf 123708011454623) (lf 9150359765465805717532) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356211759) (lf 8043735284817523802176) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008927827197329564) (lf 7305586267904576503816) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 6346382602072256233604) (lf 3522869) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879637129) (lf 9371954881531346681884) (lf 11879637129) (lf 11879637129)) (node (lf 15235326147) (lf 139646433263692) (lf 15235326147) (lf 15235326147)) (node (lf 1859779) (lf 6051198665889813790732) (lf 1859779) (lf 1859779))) (node (node (lf 7748434236364146507923) (lf 3391845) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226795) (lf 9371783757939645825076) (lf 12819226795) (lf 12819226795)) (node (lf 981897982089117834) (lf 1103473177297993736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 827469) (lf 1044936278552674324) (lf 827469) (lf 827469))) (node (node (lf 102815008776339) (lf 864793392365174842) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841255) (lf 100063074943030) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 1103503965637296166) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 891813892027105312) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 8560172060188781084734) (lf 2483134469)) (node (lf 2886000675) (lf 7822239228152575868956) (lf 2886000675) (lf 2886000675)) (node (lf 140200686117039) (lf 105560633278528) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658228184424395685918) (lf 8560009900915381501960) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1695889) (lf 3440961) (lf 1695889) (lf 1695889)) (node (lf 1044936280432230564) (lf 837764093791649836) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926681079912863791333380) (lf 1035944469373681748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643271) (lf 828750301761896460) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10537312389) (lf 3473779) (lf 10537312389) (lf 10537312389)) (node (lf 12953460909) (lf 954862082686812212) (lf 12953460909) (lf 12953460909)) (node (lf 6375989323) (lf 1103512759985618956) (lf 6375989323) (lf 6375989323)) (node (lf 17114718415) (lf 828747003898052630) (lf 17114718415) (lf 17114718415))) (node (node (lf 1279039888305586188) (lf 9060515912) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953526455) (lf 1035927977370370102) (lf 12953526455) (lf 12953526455)) (node (lf 65426780905495) (lf 134703329247300) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712016057) (lf 828759099465662500) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1105927) (lf 3490077) (lf 8560226109981379395658) (lf 1105927)) (node (lf 10773132750418740527108) (lf 8265006121918684200988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356162593) (lf 116555749425224) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918371161194702) (lf 7674638242969750470664) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 2214731785) (lf 3162443) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 1116987273641558060) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217821735768226848774) (lf 1144031961552814166) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 7674701295563557027852) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12282159251) (lf 3441023) (lf 12282159251) (lf 12282159251)) (node (lf 12550856883) (lf 963869283820683316) (lf 12550856883) (lf 12550856883)) (node (lf 1712209) (lf 1103490770423824406) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 7305793441184017317910) (lf 974947) (lf 974947))) (node (node (lf 1302559) (lf 7516815371) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 102262098198586) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 1103503967784779846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388959) (lf 936849888703545382) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 7674728336952530599984) (lf 286731)) (node (lf 14966841503) (lf 9329049700) (lf 14966841503) (lf 14966841503)) (node (lf 12953559221) (lf 981890277923422272) (lf 12953559221) (lf 12953559221)) (node (lf 122610245001371) (lf 6051198663690790535176) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 614411) (lf 3260715) (lf 614411) (lf 614411)) (node (lf 15503515811) (lf 954848890426392604) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595480224) (lf 117654455763020) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101304993) (lf 8191246156226359771144) (lf 15101304993) (lf 15101304993))) (node (node (lf 3422724115) (lf 3490139) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 819754094939258932) (lf 7449485359) (lf 7449485359)) (node (lf 57729796874249) (lf 1117019159478976612) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040878283) (lf 7231871355800711905300) (lf 16040878283) (lf 16040878283))) (node (node (lf 1515657) (lf 963864887317676076) (lf 1515657) (lf 1515657)) (node (lf 65424633159703) (lf 837769593765707830) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107603027) (lf 1103490771363348516) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 8560181047596826542106) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3178765) (lf 999907981276201030) (lf 1335435)) (node (lf 106113677893777) (lf 7084360458003596869660) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216705567) (lf 9150539929242110165056) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701915) (lf 828747002958528520) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 385041) (lf 3522871) (lf 385041) (lf 385041)) (node (lf 15637733513) (lf 1144000075715608604) (lf 15637733513) (lf 15637733513)) (node (lf 14161633475) (lf 136347495825484) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 828743704692031500) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 29139004465157) (lf 3228009) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040583343) (lf 864790091213045812) (lf 16040583343) (lf 16040583343)) (node (lf 5167996997) (lf 1103486371437723656) (lf 5167996997) (lf 5167996997)) (node (lf 69826572574823) (lf 7305793440084505690132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 8043492070650799079562) (lf 105562176553024) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505322663) (lf 954863184077553718) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 1103503965905731626) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783959) (lf 1044936279357980704) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630814725) (lf 3227927) (lf 7674737355146901635140) (lf 4630814725)) (node (lf 11476967587) (lf 9371765730346996776988) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866551) (lf 1116998268758130752) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862875) (lf 7674584199774221926408) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1302663) (lf 3195205) (lf 1302663) (lf 1302663)) (node (lf 1044936280432214152) (lf 8265006130714777223212) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 116561454579844) (lf 1035944470044786772) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407277777063) (lf 828753600296828940) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14295670933) (lf 3408249) (lf 14295670933) (lf 14295670933)) (node (lf 864788446912544912) (lf 98962758008884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449862223) (lf 134702523645972) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712428351662) (lf 7010483406417541988374) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 86322065875085) (lf 136348502523976) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 864793388137316410) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 134705074077790) (lf 14967038163) (lf 14967038163)) (node (lf 2105533) (lf 999900283352629284) (lf 2105533) (lf 2105533)))) (node (node (node (lf 581639) (lf 3244321) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 9371810766343270563868) (lf 12148056227) (lf 12148056227)) (node (lf 1441187619047604256) (lf 1144034160575987784) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9371954918370892693662) (lf 909828288926007304) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 5436088337) (lf 3178833) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 954857686519414828) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044291) (lf 8486511200076538052698) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 8560181039900245147660) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429905047) (lf 105562176487435) (lf 14429905047) (lf 14429905047)) (node (lf 12550824083) (lf 9371927873127721943092) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 1103478676064174106) (lf 53331750395977) (lf 53331750395977)) (node (lf 679987) (lf 8560181045397803286550) (lf 679987) (lf 679987))) (node (node (lf 6375612447) (lf 116554944118791) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559979) (lf 954865382295502906) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711950551) (lf 1103512764146368586) (lf 16711950551) (lf 16711950551)) (node (lf 1153061708850118878) (lf 7674728331454972461094) (lf 1153061708850118878) (lf 1153061708850118878))))) (node (node (node (node (lf 548899) (lf 3350935) (lf 891817192172601406) (lf 548899)) (node (lf 53330676293661) (lf 126452897808486) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058205) (lf 954868679756578880) (lf 12685058205) (lf 12685058205)) (node (lf 990912328639266970) (lf 7010429355525432049672) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1663115) (lf 3211569) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 963856089681149980) (lf 127005875298467) (lf 127005875298467)) (node (lf 4765294659) (lf 119854284357708) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005126304) (lf 8191291192222633558024) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10403094675) (lf 3277151) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 7084387492795500675124) (lf 4228243495) (lf 4228243495)) (node (lf 1663051) (lf 1117019159479058534) (lf 1663051) (lf 1663051)) (node (lf 15973761226) (lf 7231916391796985692180) (lf 15973761226) (lf 15973761226))) (node (node (lf 85231410240267290920763402) (lf 1116987274648551468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11437512780695877238806) (lf 864791190724673590) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107586627) (lf 1103512761596231716) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 828753601639006240) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597603) (lf 3326221) (lf 999913478834339920) (lf 1597603)) (node (lf 15100813457) (lf 8043591149838238384156) (lf 15100813457) (lf 15100813457)) (node (lf 96114251522628260181950494) (lf 8265123235300205346880) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690001951) (lf 8559982879317617229832) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 385055) (lf 3506491) (lf 385055) (lf 385055)) (node (lf 12416491657) (lf 9372062967922403770396) (lf 12416491657) (lf 12416491657)) (node (lf 42336097181763) (lf 8265123246295321624660) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029942616135) (lf 7453151215494289850380) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10182836931262867980292) (lf 3285391) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446957) (lf 98961147363380) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388872717) (lf 1103496267042521096) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584177088541540398) (lf 8191246162823429537812) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1286173) (lf 1116998268757737479) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925158) (lf 963870383332311094) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922681532436) (lf 1103489672657010736) (lf 186922681532436) (lf 186922681532436)) (node (lf 16577650871) (lf 7305793446681575456800) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221568645) (lf 3162395) (lf 8560199085085080240196) (lf 13221568645)) (node (lf 12013854883) (lf 8043618171436002656284) (lf 12013854883) (lf 12013854883)) (node (lf 140200551833759) (lf 119852807848008) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862815) (lf 7305658325498614562824) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1695903) (lf 3211591) (lf 1695903) (lf 1695903)) (node (lf 10994520702000933650442) (lf 94563100852268) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 47833655337027) (lf 9372062998708729348180) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 7305676342096147333132) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 1144013269854945332) (lf 3557187619) (lf 3557187619)) (node (lf 16040730831) (lf 1103496267847827476) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913489) (lf 7305703369191469744150) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506840682637) (lf 123154631229516) (lf 121506840682637) (lf 121506840682637)) (node (lf 136902151184565) (lf 864793389747929146) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967038103) (lf 1103509464806129726) (lf 14967038103) (lf 14967038103)) (node (lf 140753864720572) (lf 7674737337554715590692) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1630343) (lf 3195173) (lf 1630343) (lf 1630343)) (node (lf 99517413499013) (lf 85768618442780) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691389105) (lf 136347495727176) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818512) (lf 1071957875511640072) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11879456909) (lf 3375445) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 1008900882047959084) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575395639430) (lf 1117012562409193562) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 57731273498697) (lf 828744804740546580) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1237141) (lf 117656804573195) (lf 1237141) (lf 1237141)) (node (lf 1387137825643986964) (lf 9371954894725486215220) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53331750363153) (lf 1103473178908606496) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007251) (lf 828752501724708890) (lf 2007251) (lf 2007251))) (node (node (lf 4228112407) (lf 117656804786262) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 963872581550260282) (lf 105015911276699) (lf 105015911276699)) (node (lf 2040021) (lf 5460866824533992112136) (lf 2040021) (lf 2040021)) (node (lf 1148553160883421374) (lf 7305703380186586021930) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 891820490707484740) (lf 1204357)) (node (lf 10625756967207516225552) (lf 6641602571436743295004) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244535) (lf 1035933474257207360) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853149) (lf 8191020976244990836744) (lf 14832853149) (lf 14832853149))) (node (node (lf 81000834017446539126980612) (lf 3375413) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416508069) (lf 9371927859933582409756) (lf 12416508069) (lf 12416508069)) (node (lf 6644359235) (lf 1144037459110920268) (lf 6644359235) (lf 6644359235)) (node (lf 6913024035) (lf 8781695088973470040072) (lf 6913024035) (lf 6913024035))) (node (node (lf 12013723795) (lf 3440993) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 8264979113515059462196) (lf 11879702695) (lf 11879702695)) (node (lf 12175256455500754599946) (lf 1103464381204840456) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857051963562) (lf 882806691967041556) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 120407194837147) (lf 100064618414134) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 954863182198439990) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 1103489671985922086) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 828759099197227040) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 1071978769453793374) (lf 1409359877)) (node (lf 1335331) (lf 810733702350274588) (lf 1335331) (lf 1335331)) (node (lf 140200686117051) (lf 8486511185782886891584) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364451415) (lf 7231844327605877866504) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1187979) (lf 3309887) (lf 1187979) (lf 1187979)) (node (lf 15637881009) (lf 9150395803058917769260) (lf 15637881009) (lf 15637881009)) (node (lf 55530505183301) (lf 1008922871475208276) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365607) (lf 8781316788803793485836) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 12147925139) (lf 3482023) (lf 12147925139) (lf 12147925139)) (node (lf 11216124835161333678096) (lf 1008905279020531764) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465223) (lf 1103463281961631756) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538181550126) (lf 8560226080294565445652) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 18143888187405) (lf 116557292929096) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288719541) (lf 9150593966940080570422) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 1103503966308384816) (lf 1761367) (lf 1761367)) (node (lf 25233924214) (lf 8560181050895361425440) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 11074183301) (lf 3326235) (lf 8191291226307494019142) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 9371783744745506291740) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9371810785588751483038) (lf 136347495530568) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612367) (lf 7305676339897124077576) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1140957193) (lf 3342663) (lf 1140957193) (lf 1140957193)) (node (lf 12550758563) (lf 981879282807177260) (lf 12550758563) (lf 12550758563)) (node (lf 56630687883331) (lf 1008923970986836054) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805726941351) (lf 891813890684928012) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10256777031044682629126) (lf 3416479) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282405043) (lf 954862084565925940) (lf 12282405043) (lf 12282405043)) (node (lf 14966972615) (lf 1103473178237517846) (lf 14966972615) (lf 14966972615)) (node (lf 7584161841) (lf 936849887629803542) (lf 7584161841) (lf 7584161841))) (node (node (lf 8117414157133615939732) (lf 9328951372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581241) (lf 963872580610654266) (lf 1581241) (lf 1581241)) (node (lf 118211661586583) (lf 1103503967650562116) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640382) (lf 855785095410728998) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 9740205138888510980100) (lf 3211559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540137507) (lf 1008892084881031196) (lf 56628540137507) (lf 56628540137507)) (node (lf 141300197744801) (lf 136347495825480) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321437) (lf 8560145008904202862600) (lf 15101321437) (lf 15101321437))) (node (node (lf 14026940553) (lf 3490133) (lf 14026940553) (lf 14026940553)) (node (lf 792728653582860428) (lf 1116987273641754668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729259987013) (lf 1035951066443448416) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 8559964871516177481748) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1515671) (lf 963856091224653852) (lf 1515671) (lf 1515671)) (node (lf 103915996881045) (lf 1144013269855141940) (lf 103915996881045) (lf 103915996881045)) (node (lf 101553901350691461298454544) (lf 1103490771094913056) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 882806692369694746) (lf 2023603) (lf 2023603))) (node (node (lf 10805829783) (lf 123154362826848) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221082) (lf 9150593969139103825978) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909840411) (lf 6272523563778688778248) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 8560226092389193351210) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 1044936280431722544) (lf 548869)) (node (lf 14966579355) (lf 7517011975) (lf 14966579355) (lf 14966579355)) (node (lf 12685107381) (lf 1144016568390123578) (lf 12685107381) (lf 12685107381)) (node (lf 122610379350171) (lf 5534689829625983565832) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 106507) (lf 3162411) (lf 106507) (lf 106507)) (node (lf 10847144912193109417990) (lf 8265096193911231774748) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7121298999747529801888) (lf 1117009263874179148) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490641) (lf 8560172030501967134728) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 7084369478396991160372) (lf 3288719403) (lf 3288719403)) (node (lf 57729796874309) (lf 1144037459111051360) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 7674566191972782178324) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1515669) (lf 94563100622855) (lf 1515669) (lf 1515669)) (node (lf 1499191) (lf 9372062981116543303732) (lf 1499191) (lf 1499191)) (node (lf 123159329751184) (lf 134702523777060) (lf 123159329751184) (lf 123159329751184)) (node (lf 2040053) (lf 7674728324857902694426) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1335431) (lf 3260681) (lf 1071964475802632260) (lf 1335431)) (node (lf 10805813393) (lf 9371720694350722990108) (lf 10805813393) (lf 10805813393)) (node (lf 69823350956087) (lf 8265096213702441074752) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 7674521149379438624776) (lf 1826911) (lf 1826911))) (node (node (lf 702640716170477700) (lf 3359031) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 15637815463) (lf 1035913683048103964) (lf 15637815463) (lf 15637815463)) (node (lf 13624729795) (lf 126451354222668) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 6124985642184786214924) (lf 1859747) (lf 1859747))) (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 864790089602433076) (lf 16040452267) (lf 16040452267)) (node (lf 44535388921925) (lf 1103475376321282056) (lf 44535388921925) (lf 44535388921925)) (node (lf 827437) (lf 1071957876316946452) (lf 827437) (lf 827437))) (node (node (lf 120409073901723) (lf 102263641669690) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 8043735279319965663286) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 1103509463195516966) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 909828290536620064) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 4630618117) (lf 3227925) (lf 7674737351848366751806) (lf 4630618117)) (node (lf 3422871587) (lf 8264961085922410414108) (lf 3422871587) (lf 3422871587)) (node (lf 140200686117023) (lf 1116998268758032448) (lf 140200686117023) (lf 140200686117023)) (node (lf 105785658223678075989245982) (lf 6272631650169745866760) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1302667) (lf 3506497) (lf 1302667) (lf 1302667)) (node (lf 1044931881714614408) (lf 837764095402262572) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14228693186) (lf 116555749556308) (lf 14228693186) (lf 14228693186)) (node (lf 128108608643239) (lf 7305631306099873546252) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 12147990677) (lf 3506547) (lf 12147990677) (lf 12147990677)) (node (lf 11879686289) (lf 963869282075770932) (lf 11879686289) (lf 11879686289)) (node (lf 7449731147) (lf 1103464382010146836) (lf 7449731147) (lf 7449731147)) (node (lf 17114718383) (lf 7010456384819777716246) (lf 17114718383) (lf 17114718383))) (node (node (lf 88521223397525) (lf 126452897726536) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526455) (lf 9371981917422762115126) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672326) (lf 134703463465030) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445854497302812360888) (lf 882806693040783396) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 73735) (lf 3522845) (lf 8560289163674697580624) (lf 73735)) (node (lf 10773348923200854310916) (lf 864776897073512476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926223028272) (lf 1117009263874179144) (lf 175926223028272) (lf 175926223028272)) (node (lf 8265145767599913156766) (lf 855785093397463048) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 3288473609) (lf 3195211) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 1144008871808434220) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821735768159698950) (lf 1035945569556414550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8781695141208057757862) (lf 8560145011103226118156) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14429642899) (lf 3506559) (lf 14429642899) (lf 14429642899)) (node (lf 12282388643) (lf 8265123228703135580212) (lf 12282388643) (lf 12282388643)) (node (lf 53331750412361) (lf 1103496267982045206) (lf 53331750412361) (lf 53331750412361)) (node (lf 974931) (lf 7674728322658879438870) (lf 974931) (lf 974931))) (node (node (lf 2214846491) (lf 9329049676) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 1116994970222952506) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101255893) (lf 1103509465343000646) (lf 15101255893) (lf 15101255893)) (node (lf 140204310388927) (lf 999900283486847014) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 548875) (lf 3260675) (lf 7674737344151785357360) (lf 548875)) (node (lf 1318945) (lf 136348502524004) (lf 1318945) (lf 1318945)) (node (lf 12953559213) (lf 1008911876090298432) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 6124985639985762959368) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1155211) (lf 3309867) (lf 1155211) (lf 1155211)) (node (lf 12282355879) (lf 9150539909450900865052) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933327044768) (lf 117655261069388) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248821457) (lf 8560181037701221892104) (lf 17248821457) (lf 17248821457))) (node (node (lf 5570207763) (lf 3162463) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 819754095744565300) (lf 3154468903) (lf 3154468903)) (node (lf 12101532530700077023300) (lf 1144040757645852772) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040878251) (lf 7305658332095684329492) (lf 16040878251) (lf 16040878251))) (node (node (lf 828750302433935496) (lf 94567060504620) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437260579116744491030) (lf 9150422830154240180278) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5704933443) (lf 1103496268921569316) (lf 5704933443) (lf 5704933443)) (node (lf 8523817079) (lf 8560226083593100328986) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597579) (lf 3195149) (lf 1044943977549987910) (lf 1597579)) (node (lf 123705863938193) (lf 810733699665920028) (lf 123705863938193) (lf 123705863938193)) (node (lf 96111964126363120197550110) (lf 9371900858127027437632) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690034719) (lf 7231817306008113594376) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 647185) (lf 3359035) (lf 647185) (lf 647185)) (node (lf 12416589989) (lf 1035913683719208988) (lf 12416589989) (lf 12416589989)) (node (lf 15235375299) (lf 139646433361996) (lf 15235375299) (lf 15235375299)) (node (lf 6778560549) (lf 7010429357724455305228) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190509573) (lf 3309929) (lf 46731190509573) (lf 46731190509573)) (node (lf 1450033) (lf 864790092018352180) (lf 1450033) (lf 1450033)) (node (lf 42336231399437) (lf 1103489669972656136) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 7674728321559367811092) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043618172539944263818) (lf 105558217064455) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322647) (lf 9150539923744552026166) (lf 135802505322647) (lf 135802505322647)) (node (lf 186922681647172) (lf 1103509463463952426) (lf 186922681647172) (lf 186922681647172)) (node (lf 17114783927) (lf 1071957877122252832) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9463472261) (lf 3277079) (lf 8191246189211708604484) (lf 9463472261)) (node (lf 12013838499) (lf 7084387479601361141788) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866543) (lf 1144019866925006912) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195679) (lf 828753600028393480) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1433735) (lf 3227973) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 864785693166534700) (lf 1400875) (lf 1400875)) (node (lf 116561454579844) (lf 9150621005030519259220) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805324288199) (lf 7305658327697637818380) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 99516339626117) (lf 3424633) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 1035926877187440692) (lf 1466419) (lf 1466419)) (node (lf 14027448523) (lf 1103486372243030036) (lf 14027448523) (lf 14027448523)) (node (lf 7584211049) (lf 7305631311597431685142) (lf 7584211049) (lf 7584211049))) (node (node (lf 103914386186389) (lf 139647037456456) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622839) (lf 7822284280641524072506) (lf 16711622839) (lf 16711622839)) (node (lf 14430134471) (lf 134705745166440) (lf 14430134471) (lf 14430134471)) (node (lf 2007261) (lf 1071957877390688292) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1122439) (lf 3277089) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 85767007830044) (lf 12148121765) (lf 12148121765)) (node (lf 175926222913568) (lf 123152013983816) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371950412022486253726) (lf 936849886690279432) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 5436219409) (lf 3244369) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 9150539918246993887276) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023109831) (lf 1008926170815397978) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 8191291194421656813580) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551422750854) (lf 9060286475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6863008549520194945170) (lf 1008905279289163828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418185) (lf 134702523695130) (lf 62127843418185) (lf 62127843418185)) (node (lf 1666396739890462770) (lf 828750302701420570) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2080595991) (lf 116557293060180) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559963) (lf 954865383100809274) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843415) (lf 1103509466014089296) (lf 1843415) (lf 1843415)) (node (lf 1153061708850118846) (lf 7674737338654227218470) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 936853188446388286) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 126451354222603) (lf 53330676293649) (lf 53330676293649)) (node (lf 12684992669) (lf 963875879145537600) (lf 12684992669) (lf 12684992669)) (node (lf 999919527894007962) (lf 7231790284410349322248) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1155085) (lf 3244337) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 8265123215508996046876) (lf 127005875364007) (lf 127005875364007)) (node (lf 5033730115) (lf 123152013983820) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 8560226073697495678984) (lf 1859683) (lf 1859683))) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 837768491838160948) (lf 7449468967) (lf 7449468967)) (node (lf 99739700883462732043010058) (lf 1144040757645934694) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15973761194) (lf 7305703368091958116372) (lf 15973761194) (lf 15973761194))) (node (node (lf 85232590831888008332066826) (lf 98965106786356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11437512784544503480342) (lf 9150449851752004452406) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430150867) (lf 1103478676869480486) (lf 14430150867) (lf 14430150867)) (node (lf 8523800679) (lf 7305658338692754096160) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 1044949475108126800) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 8264952078723155656732) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405495) (lf 981890278594658368) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701903) (lf 6125039683181291503624) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 647199) (lf 3522875) (lf 647199) (lf 647199)) (node (lf 15637880997) (lf 810742496027377708) (lf 15637880997) (lf 15637880997)) (node (lf 46734143692867) (lf 981901274516242516) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616103) (lf 7674512144379207122956) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10182981046450943836164) (lf 3309935) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11215908654132681342992) (lf 954862082686779444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436448781) (lf 1103503963624030216) (lf 5436448781) (lf 5436448781)) (node (lf 13503521126143398363182) (lf 8560181044298291658772) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143888236565) (lf 1144019866924613643) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651925142) (lf 9371909859828724056118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 1103490772168654896) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 7674728328156437577760) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000375941) (lf 3195163) (lf 8191291225207982391364) (lf 10000375941)) (node (lf 15235080355) (lf 837755299309240348) (lf 15235080355) (lf 15235080355)) (node (lf 7084410014100092207262) (lf 123151745384520) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245099727) (lf 7674593206973476683784) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1695919) (lf 3227975) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 94564711465004) (lf 11745468587) (lf 11745468587)) (node (lf 56629748359235) (lf 981902373222563926) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526567) (lf 828759097855049740) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 8043735278220454035508) (lf 3557187603) (lf 3557187603)) (node (lf 13893198023) (lf 1103509461987557396) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913457) (lf 8560081966206000955414) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103914386137229) (lf 6711508999) (lf 103914386137229) (lf 103914386137229)) (node (lf 1515701) (lf 9150449853951027707962) (lf 1515701) (lf 1515701)) (node (lf 16577650887) (lf 1103490773510832196) (lf 16577650887) (lf 16577650887)) (node (lf 2089087) (lf 8560226089090658467876) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 810742502000967812) (lf 85769423749148) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115691389089) (lf 139646433263688) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556818464) (lf 7231979435594699227144) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 14026940557) (lf 3391829) (lf 14026940557) (lf 14026940557)) (node (lf 103915728511117) (lf 9371954890327439704108) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575865442438) (lf 1144034160576069722) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642343) (lf 7231799298206673846292) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805764233) (lf 123154362793995) (lf 10805764233) (lf 10805764233)) (node (lf 169328347742228) (lf 1035926877187637300) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553310987325458780586000) (lf 1103478676466827296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 828753601236353050) (lf 2007219) (lf 2007219))) (node (node (lf 6375596055) (lf 1117010364392734806) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 963872582355566650) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040033) (lf 5682227753418909384712) (lf 2040033) (lf 2040033)) (node (lf 17249067257) (lf 891813892698193962) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 909834889216999492) (lf 1335429)) (node (lf 10805829789) (lf 7895981168451274506268) (lf 10805829789) (lf 10805829789)) (node (lf 35738356244527) (lf 105560633081920) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 8559955857719852957704) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743109) (lf 3391797) (lf 95117487743109) (lf 95117487743109)) (node (lf 11208532105) (lf 1008892085149630492) (lf 11208532105) (lf 11208532105)) (node (lf 13356277955) (lf 126450683117644) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 5534689831825006821388) (lf 1892579) (lf 1892579))) (node (node (lf 14161207443) (lf 3490145) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 837768493448773684) (lf 12819243183) (lf 12819243183)) (node (lf 13893198019) (lf 1103466580228128776) (lf 13893198019) (lf 13893198019)) (node (lf 925797) (lf 891813891221798932) (lf 925797) (lf 925797))) (node (node (lf 102814874558611) (lf 1008906381149601846) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505339063) (lf 963870381587398710) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698602707) (lf 1103490771497566246) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 7305703374689027883040) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 1071984267011932264) (lf 2483101701)) (node (lf 2617548835) (lf 9150395794262824747036) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372719) (lf 1008911877164236864) (lf 106115691372719) (lf 106115691372719)) (node (lf 105784551419033653416149022) (lf 7305631303900850290696) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187975) (lf 3350935) (lf 1187975) (lf 1187975)) (node (lf 15637815433) (lf 819749695282135084) (lf 15637815433) (lf 15637815433)) (node (lf 55531042054213) (lf 1008922872280514644) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 7305586270103599759372) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 98962757976116) (lf 11879702701) (lf 11879702701)) (node (lf 6376005711) (lf 1103472078054785036) (lf 6376005711) (lf 6376005711)) (node (lf 17114718439) (lf 8781587009179482718228) (lf 17114718439) (lf 17114718439))) (node (node (lf 1279039888305635348) (lf 116553870278667) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12416639157) (lf 1035927976699265078) (lf 12416639157) (lf 12416639157)) (node (lf 52232641470535) (lf 1103509463866605616) (lf 52232641470535) (lf 52232641470535)) (node (lf 25233924200) (lf 8560226086891635212320) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 8560226107782356140102) (lf 13221666949)) (node (lf 1351717) (lf 864776895194464284) (lf 1351717) (lf 1351717)) (node (lf 9371810785588483047582) (lf 981901273039798344) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202699612319) (lf 7674611221371986198536) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 2214731789) (lf 3408201) (lf 2214731789) (lf 2214731789)) (node (lf 6862972516324592599178) (lf 1008900880974053420) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 98530627489893313900199942) (lf 1008923971792142422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 909828289194442764) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10256777044238822162438) (lf 3359103) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550840499) (lf 9371900851529957670964) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 1103478675795738646) (lf 16040714439) (lf 16040714439)) (node (lf 7583965233) (lf 999900282413105174) (lf 7583965233) (lf 7583965233))) (node (node (lf 8117414157133615939724) (lf 126450682920971) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711688377) (lf 1008908577555447866) (lf 16711688377) (lf 16711688377)) (node (lf 135804653068487) (lf 1103509465208782916) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720444884563509310) (lf 882806693175001126) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1188989884648439812) (lf 3227943) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 56628540203047) (lf 85768618475548) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557171377) (lf 139646433361992) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212113) (lf 7305793433487435923464) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 11879587985) (lf 3539285) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580123788) (lf 1144008871808630828) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 40136939708425) (lf 123152819322976) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227529) (lf 828747003763834900) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805747849) (lf 981870486713761799) (lf 10805747849) (lf 10805747849)) (node (lf 9002857885867424759972) (lf 1035926877858742324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15034097870) (lf 1103496268653133856) (lf 15034097870) (lf 15034097870)) (node (lf 1859795) (lf 891813891624452122) (lf 1859795) (lf 1859795))) (node (node (lf 12819112095) (lf 1035951068658057312) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 102262098395194) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275530) (lf 828739306377019400) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 17249018049) (lf 882806693846089776) (lf 17249018049) (lf 17249018049)))))))
set_option maxRecDepth 524288 in
private def p36280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152435c91f691db23b42bc51ff800e01ea420c841017510d63ec8434a3fb019c0ae51fb883a08628fcd19911dd47de282880d80ce20328fac837017544c6898833ca3e744e4141494192ba25043b751f18d22161a8f3c06723cd47be8cc88968103455c04051ed81ca47ae0338080a3d3061c0ee51e7807e01e28f2c0e50612451a8f1c06722b14786232833ca3bf19cc2be514780ce45cc48b8883050200440029146a2e7019c414885122e545868b08286a3bb459442c514d802e02ec8a68808911f245c44751db81ae161a467c949119d476612682fe91bb22fc46e515da2ba02ea8ebc8390175453e1f280bb229e06528eac03d00ce03940db807b108a04d28e9d1bf08dd47468cd8218a39f466441851cd8c5234028e5c31f08b90b4604582d0a393108c23348b192ba22c28e3c06701ca07a410c815b238b459443651c3926a22328e0c8f3117e20d28c5c08f01ea0bd48c551bf929e2312409c81311e546f648b8810a25f02ec897807a9037206c47e45898b1219da8ddc78f0f7546e64b1890992ba2422879c72b0dc922be87988ae929f25444a7483f907e02ea47bc95d11ed42d61a98372910f221c85a8336a36f0f2c1da48c188ce230445751b5a21e0dc28d9c7990c661f7a8d8c35306e146be1028460a35b2294465895720e946ae45288cb12ae1ef28d4c35908560fa24afc96112be444a422c84512b6208a8d3c55501b146962b0866a902b03c440a519586a646528d1c2d30176453444451a192b2221a8cfc2450d7e0a228cec94910fd466e4369199929220928c6c06b2319465e03480bb22c6058a8cac37121d20fa28c9c961115d464606a8460a31f443c3dd516d911245b419c518d807a01e2888d1110f7520be4ad882ea26744cc19c518b80b202928bdc08b00d609148bd82d310fa46264ad8888a2c3458443f5187846212428c2c06b22f5460e0f381b90176026c8aec83712b220b243dc0e105d20ce240ac08f009e0292409c0bb102a2102403c87b1106201c409882111b645728c0c83b0175203605d88371076201c406882111ae45768ae807ca2ff252446b517d91360ce28bdc245050545e624c85c309cd45de1e583b8a2eb04448af517380f2000c0ad433b867602ea8b8c099066e45be417916d92b622528b5c09522d3153c06c5167a2c602ea8afd15f017545964a4884ca2c721348b0c9491075457e41e90a902b50cee41f833b1137204c44d515d800e1382424c9591091456e034803f01ca456603c9157817644be8978820a2ab24d442d5143a28621ea8a9c1ef02b545464ac887a90af256c42b48d392b2234a8a7c857229b256c41c514b88f611728a4c869043506be04881ae909f213c49a8880a28f056c03c91459092450e4ac8820a28321ac89fc95b108944f64098882a27703b410c5139910602ec409883e836702440d95137848a0a020d9c11b036544d619b9133817644c6449912f92b220da49dc0c10186118240cc819127544b683e87b8a10302440d9445b8f1e420222cc45b01a61162895c0d508b922b62b987032191207640e88aca2530dcc874d0e9115d449e12a82570f0944962b98674a24716c4890c8fd0f7a206e40d8954a23f1e3c889881f903e257a88ec3e90eda180288dc16d077144663c886fb0f71445e0c981bea22b23f41a9881b11460dca889c78f0fbd437686e88aea2230dcc887c94d113f257444f510d929a1ef2883c78b220d205e4a78817118a119a480c901103f207c4a587bca217162c2d851098f3a136c2e3510786ba0e02882c20d08ba440e06b866ca203257c40f889d06e543fe3b68372a1fb1e3c3de50fb842a19da460c81f118143e633b858b123a23e42d850f78b1a180287ac79b0fbd43ce40f88c108d1229e4b088a6a1e31e1c1af83db070143be47b895d123543b610a8468914322842348817118943ae4af90e992c22272873c35106e543963c4835f029a0e024a1c9430edd23e64a888f8a1c71e8c3f750e1824604843c250df91ea241e4b08906a1bb25844a550db902e22ac1c950d98ede242c4a88942a1af171c86ac8f521a7258448050d190c6433e4a888a0a19b10443ea50cb864a0b7a864c7b9218f19d42c4c94f12a224722bfc57f018a1622862c7f70f8d430e3cd8427072143062c585aea17f007401984c8a17b10f41fe4687894e1a1a85dc78b07a210341bf50b9a17242ec37886fd195142ee65686f3194d42e66518ca10dee327a5f3cbe117ce1bf45f250b790f642d64ac8892a167102420050b18aba082c2f086669173256445c50af8ff642b620787d4a1572364854c935109d429e36286cf0f094296203835f06fd428e06580d1006d093e12782510f09428603a855709e1301658184091809427e2b080d8a13b0804333490f92b2243a569cad308122f5a84dc6892133154c2c3509781a608ea84ac0ff0699424e190874c8d0f02542ab85248cff1a1c33f87d4a11b0254250908ca1231544334c075093e13ca332c66901aa1992847c5510b0d42362a78524a11715442785089882e1f52843c25305bd24964ae8924a10b1e0c3bd83cb05260ee2841c6df20d942063dd907f8fba41f64a5907b92c2257a83cc7930f7941de09181aca0eb1e543de50738b36167401b50718f7a1da41b8506f86b210741f3506d84a60c8c14c506b8b2217fa834c4db0a1d) (ReplayFast.packedGroup 6 0x4af6348857ea5770e2c0849137109e056a240c48509021f5295cc55109e517fe2c685fea56f18a410d52b5847e479c8a18280a5670d741bf52b183720862957c0710412036223fc47f0fa919463d687f90ca21fc2956c03b0a1214d403d92aba39e026a954c47508ad45264249148a54f0bdc1a6529f88ba117c205929ea4b70c3c122808b00d6460441f919d111e496a952c04f014d49d606e9274a5470c4c8c052a180ae029a94fc36508014a7620b8300887710ec06c529b863e08349195299841a427a8fac24105a647d413352978e9a4a5634f871aa527125426f52918436026c947c82f10d54a3625284cca51700ec0dc8078a4fb158493e5289875e0e9c3c2528786121adc3ab8736a13f0cb484f52858d3e1ba2941c84f050d4a068fc8576a337466c10d527f8aba13c293ec7eb24cd49ee1a983e6a4f314d404d5277870e115a93ac03b243949ce1b8889f1186119a407c15d2152203a938c8b5121a17fa937c5d109e149b601a84caa4d7170c0b1526992424522476c92111d9499e196874ca4cb1a042c352638ee61c6a930c15d23ba065a929d25308ad497e38d86a704ed497624f84f8a4b70a0416a838724b30f8c22b5257a33201ea92ac55f0cd1494e19687eca4a31eb43f6524f865a49362af80d8a2db0c1c8b682d2a4971fac196845ea49321248a9524787c6118c22b523fa3fa20c291bc00523f948be0f381b7007a01e290cc0f70151484e24f84cc910f022c1718241110d483e8a2921c894b12942518784a41748748a291528fc70cb43f1845ea40f1fe43d686510fd948160738307007e0b8c12082d32403222c8fed199243947d643b888aa3e7247c33a517181c201141749170a3cb163425d85ae8777176427843b387661df41dd40bb83ee02ea443c307110d45c60439170a3c3021c91751df80d647ca8b0c06b22c1460e06f9182a3ab0234903519f86124802403c06d100d456e0f4915aa2f703a490951798a7e477a4b0c30b23c12576046921892b70c54907495980da467a4a8c54522f1252608591d4928f07a491f494580ea48da4a1c1e923f924f60f491e4927314f49024937810e482a49ac30f22f501fe033807e80f7019c03d419581120652140c06b05010276043809c85a7022c16941978112065a0ccc0890331138e03684e289c301b42704099810e026228cc08d0a31137e03684de89cf01b427344e580da1392142c06b05090a260358288850f01ac143416380d2058a0aec06902b9057e034815e82c301a40b0415b80d2056a28bc08d0a2d146e046851a8137021c04d42d581160b5228ec08d0a3924c64a889429207254448148ab92a222aa430c95d10c1202e4a4880a925b25244964877929221da423c949108d24864ac91f4900b256440248e592b224c2465c95911c9232646588c8916f232c45b48a591962292433c8cb10cd247e490891e921b248448649059242241247ec92111f9238e49088e290cb24844324927927a249a470c93d11c120464b08810917f22fc49c4919917e2462479c8bf11e5234645f88d0922f245c49b492f922e24ba43cc91710f1245649a891490df24d4437480992b62022466c95b119921d64ad88748edf251c3b7493f928a1dba408c93f0edd005e4088016901f203c00b480b9016005a404c809002d2016402801680f303940338078a48b0f940f88311085d44de0359136a2a7044403491529113079c44452218aa24882878c40721e1439620390e4a197024c86550c58f0e4312845c0752115474607e908ea137040484d4525812a1492054c08f01510e0e3c58382a10701cc841429980e60a6216fc09305bd421e049908689e701d4279416f80e205ba053c08f014d029604780a48b771e242dd43818f160e021c2c78b07090dfe3c5837e8f8f1e1c3e35077812241da0d6c091035906ae04881aa836302440d844f580ea13d227bc07509ed13c603a84f0a14b1e2c85250a1894e4282836c07320d946363fc87d4910f221c1694079a3a201e2444c089021606dc0ca484d8d4a00da412c8251292225c19b87230679076e073918c83b3076c3e981d8850701ac4458283111120e618580eb08ca0cda05dc88b111225244ad884d107202ec0ae44f980ea13e2921d165117502ee31d80baa48319ac33691c38b3e185242dd1c310b546f60808582a27345cc45ec9171179123e3e587d30911121e24787cd090d23ae45f88ea912b20b442ac95910a921fe89c8288850725244ad887710fe225413382830de20ce2441c017237a220a91fc10902b548f60488207246548ee01a84cea26302ec3ac9130a47301ac141483d907a02ea91bc103246b154406c5233820648c62a980d8a45f457404e522d8bde19ba915c34301b148a62328218a44f022c8cb522591a62082911c85711a9488603986d309ed487e001921d80ce01e290dc82123d547168e2821ca433126428e5161a2c202ea89bc30f226d485e0818836a3ff2354473c95b11cd20de049831b01b101f603380bb106e2564410807d000a47ca8b1c06723fd235e05d916302b920ee05d8837107625644a4882111ae47fe8ff84dea42b01cc18e80d8a42714242bb520f83e2022490752118716451a907c111241b0e2c8cb520b80760272904d1991115481e073854323ed480e29d80670932480a902c0672407140c270520181ce)) (q (ReplayFast.packedGroup 6 0xc3c14445dd823e17740b7544f83ea058a930c1ef022206dc930540da81a1cdaa25d3230f7d4fe60e79354a4e3105c0ef92e9022a42025fbc5ef0ff21e443c9878d19ce2fdc66d864d27f12fde3c8879319ce1e545da944b083611345fb944f0c4e1fac34f87690ece49c2a27c7f90f1a4fe2a26c22f287149c697687170a2a0b3c93883e6a8971e4c3c6879119ce1fe4a24c73f0fdd4dae202936aa88f10143ea54458f561fb2a21c7910f7151062cb943f8f6a1e12a1ec801215950ee0b687b5286d500e3b38769280550e63108694a6ef0f049bb53f78f5e110c9fb54378b3e183c26885e4a86b07fc9cb5433884e11a2a18c09501264a52a17d0271cea13fc818542d9c9e3f7c27f8fe0a8571e94a14c7ff0f8d509e4c4808f01260d1413782fca84b09bc1c25423811e024411481d8a57f4afc03d5421881a0dfa769c2e91da5507e04a80910c3a184a945c1e72515507624c914ca8373d6c71085031eb9506611b8490a82f41ec3ee53f18ede23f42d74989a7e22622a0ac72b0fb93bfe7818eff03723ab2a04c619281126464a6889f216926264c88988a82746ac1b949918e4a2642a03c411011e0244a0354118a8e503e39d940d922e20fa8d6d1ad2169502e4a6889f2361502604a80910c9a184aa03c6210462077aa02c58d0b614ff604a80910c364ff2a01c5b128030dcc9ffc8a511fd4ff62cc8614a7f7023c0498300a7f31cfc3f653f78ff61fc29fac6c30f094fae20993eaa7e7103c047809327d94fc6391872714194bee2a192faa7df1c8438f89dca7db0d1417f53eb84de0c029f4c093012a032c06493e0a7cf1e549f450dba1b625921c9d3e707254fa61c987bd27cf20744ab53e5811e0244310822b03bd4f8e047809102ea05e40ec53e1a52e1c62498c93112c94d7e207935ea7bf1f4c24853dda28a056a9edc05b0151096612c825b0f094f660458307107d4f5e2b087eb0e99486690c8417014d47fe2a1849909ce47fc28e53d58d0a19b29e9c06b047e20129e8c54709321afc27353cf8222235a9e6c08d0a8a24829e5c31503f246029e4c0e101d637e29e3c14b07094f1607a82ef01514f0e10293c187ee06aa9dfc7970fb94ef607f93bb83fe03629dcc0ff276f080406c53b58abe13da9d9c5510b054ec618d82ed049a0b7a9d7cfa5200240540ff831f08f6115a838c4691186231444f894f20e131e638086fd18f14cce37b86fb0de631ca4afc95f129527662cf933293734eb44dc84bf13b14eb626084bb13894eae29585271d61206640c8952a7534c8c83a53a7a44a137a8dcd1b90c014e9608080f31d6d0e5e29e8503244a13921c7c38f0ed20e5a9d1c75925a54e8601d852b01354e7e2fe8516912322fc448539d8dbe0a623fec7fd0fa94e6e0f7811103294e6618f8456a72f024c19280d8a72b04240888ea0a72720244115391807a487246bc06911ad4e3e0f7819523ba0572904d20905a14e36172938b848a0b429c4c061006d4e1e3fc87eca70b1a843d98784a7070c1c12082e305a54e062a586b509c145be04e916f06714dfe3ac833ca6fb080c08d816ea6f717449bcc55d09ed13462ab84d0a2cf07a48b38160a6ef0d7420a8380a6eb08141fb832508ad4dce1fb90caa6e3179c264536f81ea02a29b6d0cf11894dae21b836507f54da62c18694a6cf0c7c23053658ac2424a1edc3db07014d8e31991b30cee4d8648f8966a6bf0d14248535d84de0dfa9adc14d07a60e029acc61f0fa94d5e2cf8610a6ab04540d553538ac21d329a8c0f70b09134625384f2898f131c01084d0a69f016c9a6c4a109914d2e3168676a69316642dd534787a60e129a2c16d0f6a17929a1c7b5076d4d061a8842707254cfe3da816d076d4cf616d90b2a677189c30853398462122a99bc61d26654cd647b8633123619d2999c1a30c214cc6192845ca65f246c48e88f7129e16c43b387bca65b0dcc995c7690f794ca62cc860ea64f1dec307532588121f52991d1bf08d108be117822101b14c864a79074a63f04c40e14a17883611a24efc9df0e42285a98ec7730e294c6e16d8716a6330b6c1fd531786a60faa98ac34509114c4e3f483fca6230224043930f842a0702986c94f0f794c2e2c68604a35f0c941fb91aea6131eb43fa530780d6236c8bf913d260b46040069238a60702342a38920a603023c07980d8a5ff127c278493f924e24fa97ec05b014d4bee24c850525c94be62ae81fb0bb641dc305822f0ccd4bde100810124614bd603485c312a242ac0b152f3808601a406f92f1128e212441652f1837a0262217c30b08ca10ba977c04101ce142c03d52ed8d3e1c52975c30b08ca20fc45e842ea5d318840f152e7808213fc972c4e1244b489403d52e38c3206b400e80a6a5c3195c96fc59f0c1d4b76101811b035541de3059076a5b7031434f9266a5b31d5435a8736a51f0264947821aa5af11940f58078a40b07d41c5815a8b1f4814187824500ce022c01e81db02122084411880522a2468489f9137230a0b543cf838907161a6c8ca83e9027222cc2c78930a5ab06ac0d781230c1d4b4e17192d1848245b2967c03f00f52136353884ca5974b2c8bc52cd8daa1b6c3c252cb8e4215da964c6230fa94b1e18f834ca58b1ebc3f652c3895612a43c2514f81160c448a752c1882a0dfa95fd14324710996132887910a1) (q (ReplayFast.packedGroup 6 0x274425e89ee93ff27fc4bcc6eb049225e427f8509096601d470a86811c39385603a8e1492f31bac1248075005200644bc8681030e17cc26694a520413c668d590b49e0f3ea42818fa49df73ed42818fb69c3b061c81649798be638ac0c390228dd71bac4bc8a009c2b061c7b949ff849201d403781871cd525be4a6889f21cd09263758075049225bc79989ff13a7274c2b78a0093ff092403a896f1e6652a44f9c029003227ca4b7c07504923cd434094808493034405f82490a0614144b78f3d24ca3d024b7c2490a0625bca408f3b0a063c8478383dd057a3bec78c496f849213fc2818029003225bc3408f2f13e717cc266496f9e7621fe06880bf0b0512768a28942849301bc12485ef00520064a408e1b2952126e2f584cc871b1afc18b918122fe139c009849d0936465c1c683890b8b1ee4408894a849301bc70982490316382a124c06f1c3a00a400c82490d0217cc4b78e1a849301c40378e0703d201cc7078e1d1a361bac06880cd00ea019426e897713e619b43338a030bf2136c2e085c509b216644ff87ab2902386c28080ed0f72253434f87850dda0d3c3f589411c2a092418a838b10fd1bae06880bf00de19c44e386eb1e7e161c70d4f3f8ce23cfa862c4fd1d05393615b8e4c9e7f1bac06880bf0b0e3cfa471c8e312a93cfe03789c71e57061c7374f118112460a507c8e710f9265618a92108dd71bac0c38a0e8dd7271c06880bf132a1bac28285871e793c2644f83768dd7271c06880bf00ea3c22373c6eb0ef21b9a4cac9c701a202fc03a89951e13161c7994995941e271ca4089951e0f0adc78449958dde43540398f11007e3cec26e83091df63c1c86283d113293c1e23180e705c20cdc8fe88969df701cc788830901ce08fc0388efb019a062c78381e9127a479c908838710423cac8a8924b24721afc79f50d5857a3c6280cc03b22b1283e4e380d1017e283c2c38f20941f283c80c50c5a18e1efa80cc4dd0bf216e403a89c729023dce8158ec389fe4082507c9c7005200642f58a0f09fe520426690209c5700a400c84cc9bf3003c2734a1583ae0292507c075290240aa504ca091ee606ec7634a09837a06dc76149fd9092056a4f8c78f0fb5278e1c5831522cd272e038806f031d271e2b6857313c5271611f9478932728243938992938716243df49c18846444a4dec40b08b9266e0f793ce932b26544cd8263141d26464c887be935b26b46fc81bb1c5526b60de81b71bed1376a4184dd0f8a529c2fa807500de00a400c89ad1cd61334a5249ad80de00a400c850309f652b24d3d4a51cd5267600a800525c913761f0948309ba527c06880cd132e17c433644dd89ba034406780cd07c2265ca48845f139e26744d684270be219b480c49978f464312454c40b291113761ef85f50ffe520c26e87c70f4a5264a4f89c7292a01cca518fe68d77010403d84c5119a208a26ec7090d76272c26e85f1024e22a435dd4830d7625e638f89fc8d7715cc38f89c489bb1374a41802900321aec4b7c4cd295122a64f88a1513ea162c88490d522151aee26e807100de270c4de85f1031e270410790f889bb1c243e094ab007a1aec0378071031e08a410785f1290603a403a8065115240b47af8503021225bc4de807b138225e44e3882109ba04c4402899704fa52144ce48a981d21ffc06880cd00ea00a400c866d28fe1334a5289c7275a22a43f589a6a75b26f44bc8131132e10341c282b30911269e01e807500e201bc03290311ec250bc813810912de01ec4ce8495104209f440248a980520064266947f01d21ffc03a807100ca1cac2a086bf062e438c7ad901d083610f428493af12de26f44e0899d0eb24eb40ac88ec8d7701bc038818f045217c401e948301d20344066807500e601947a88fe11fce14f4281866d12de26f403d89c112f251fc8cc858b0b8a04c44ce899702b210341ed90f123020d3c3c089a708523f741c887eb11521bb47f589410d76271aa55c06f00520064a5589bd099a26e473454ab80de00a400c94ab295b133473454aba90601d403784fb1cd552a603a94a90a06142479654a980ea01bc70c84fb1c2d529e4e2871f1395529628185092039528e35c903aa9431ea41e49428a93f01d4037949f20c21434746549f8a06140474d549da3ce208413f8920a90b1ea41e19484a5cf1254973549ba3de0ce2a4cc0d1019a1e9c3d1866ca92f0a244278162a92b01d481654938fbe47ce8f98966a923033c066807300e20ecc3d483b928520d9422e548f884e43d4a46c467291723244b454898c3a068c0ee5487913e0dca422c137108a48722e4c5c921aa16baa42c07300e20d741dc54838bea0f8406880bf005200642c384cd00de39bc03a902b204213fc4dc89bca903034405f8586a8ff01cc03884430765458e41388d90a06458aa3ec7110e261b8a217c1eb085d51ee8a28160a8f30c248ef4807900e48e2a3bc77f0f060972a31c40907f9225607181f3037617f493c889528c551d611f9473862e48e2a38c57724af495c477546f919e23a2a36d0a309e551ae2af84f2a8d31a7c38e54678e821a7c371546589421492a31c10b0376065aa30c7af0fdd517e405888b05a551763059080a8b717f40cc54598116022472f83f71c6510d60fc83190869515e0f7811102c5515603481f7107d514e3068686a8a3) (ReplayFast.packedGroup 6 0x1c403a81ed1ed6359433f94809a83034405f8d410b0d380e01e91fc9a830df40c080e5007a380c6a047638d161d8a701d1fd10d93506338837d03020394066807500e601c4012821b036a06f44e98ecf14123afc0d58d4107de0fc477192bb1da9350606681b5004a01d40c089d3141206b430c81bd00ea35043b149d3836a25de05f8019014d0df603a806f0302033c05f8d311cd60df40c58e3f12ee3824745868b13a6037c0758e031cc61d8c23f92a693a71a2c338806f00ea34c44e987629c1319c4037807500e238940f4810902ba45944368853123234c406680bf004a03b410d89d3036a06f40db8e031c6206b497185fb0faa1a0c746853f0c7d25de037807500e238940c08e6b06fa062c71f81e9021205748b2886d29023a2c07689c7043606d40de8e0301da01bc03a80711c4a07a4084815d10a2226c85480731caa02fc0328019014a0b847058e5d1c120bbc2b985691cc625dc184883c9c1703b4037807500e238940f4810902ba4594436884b231201cc72a80cd004a022c187824511ae0b442b383e3043606ac0db8e309c1302fc00c80a505c201cc03a806f1caa0bbc731830901d60ce2702c1bd1c09381e04582451011381606f809a9403033401281cb07de06aa44ac0290032187c264437d80de01d443f8e8b06fa39ac0c080d1019a02fc0148025003217cc0c58e05140219f430c86211d1a06b42648525014e38c473f8e891c06012c44a4e05830201bc03a8e6b06fa21fc0c58e8b1c7e03b40388e2503d219c408480731caa0194703821b10da45944a39205070e3812703c06f00ea060405f8019036a06f40538e029c0b3cf473c4a01830201bc03a8e6b06fa19c471f887f1d1603b44e98d310fa9274e037807500e238940f4810900e6395406780cd00ca274c10d886d10d6459442b8947240a0e1c73c847108ae0f8c1f788891c61274e03a806f037a380c06680bf00ea01bc0128019036a06dc70a80a491c706f4948437d81a202fc2c3806f00ea3a2c735818b1c7e0df433989d286fb01d403785bd0302049c06880cd1d1a13744e386670bf2280c2cc861b0f2616ec2598a010e061ee447185108303034405f81810b0e0df24c6c6b9061203ac98384e7001e0054a3c437d86fa4eb403a806f131a39ac73484fb1cdd26369d6837d1319380603a806f1c7a390427d8e3e9aa701d40378d531cfe3a2c2838e8e9aa70e3474384fb1d2d27fe27d8e569317381427d8e008493398427d8e6483030df49d6807500de09244ff898b1c7e060470c498b80de262c70b81811c79262e037898b0d22061c705498b89f601bc4c581811c8127fe124837d275a01d40378e6b1cd238ec27d86911cdd09261be93ad00ea01bc1248e6b1cd213ec43f8e6e84930df403a806f0492061c70c47638d1e1f52124d3ad06fa0924345898c8dd701c40378e2309f6389a1c6c501218909269d6837d0ec609241c686eb0faa1a3c4c6c187131701bca548e1a8ec701bc0c38d1a8dd701c403787630dd6061c703476380de13f44c546eb80de1bac15b87628dd7170c313820f0fa61f3434a854903da02fc00c898d24321baa4c6c06f0ec7061c70f46eb8dd60af403781871c211bae03780eb06121bac3b1898b830e385a3b1c0cd00de00943b184170812104c78081ab1bea382404393ce8ec726342f3898b097e263a375c06f0dd6101c2058f011c1a0ba46fa438d86fa01cc0378e4f030e383a1bec07500e60e341be8fe1030e3c3a1bec7630082142c1c68249019a01d477b8f0d0ce21a2c348868f1e0a03940f68d531e3e371c3ea8ef91e020df4852841327f227fc4fa8f7f03723b72780c025003217cc0aa4ef981ca3be26a9c0751aa6061c79b4ef9836a27d26a9c0e50d1e1a2c33880cf019a01d403881871aa63be490f87d51e2a3cb415e8f17127a27d49088f29070e06d422b84071e013cb66a9847f08e23c5c4fb8f289e0301d405f8019014a3acc0388ef9243e039420c89f5242206e479483ef1e013c5603a80711df2487c6a980e5019e0334a1e8409057a3c5c49e9211070e115c7944f0580ea3c140c38fa49e1b520477bc7630a120e3403a902b030e3cca4fbc38b127927d68cd921c92eb208490e481985d202723b1c075275a0e3480e81871e590e36282850309fe09249d680d1017e01d477b8f0d1ee6161c0398fdf0b8607dc2a480650d223e8c2f785f701ca27d44ba8f3b13ee0e343df88190ec53c3612493ad09fe140c2828ef700e6061c7868f311e5e17bc15e8f3b1e2950be15e900c9e5f520479753bf8c7e24644294ef780e23d640c38ef68907239c28c447f890611fa409c8130af54eb6014801909954b9611f8280a43f01cc03a8f0f06120af478b518590361efa8c1c72d084e4efa8b3c0cd004a420487cc40b0359435647f88a506ed3cfe42989190c893cf606780cd10021fe422f4f3b8a9201940fb85c312ea3cd607383091242235c410921e9e5709148ef4e47861e461270ec1f52421257e4af91ba9c2b38c46fdc40903552856174913293ff02fc00c8a1493df467491c46eb819e01bc01382e105be1bac6fd82e31bf925e63ca918f21cd1bae17282e91c8d0926375824900de25e44f78681030e39c24f7c2490dd625e44ff89ef030e17cc27d806f1c5639a24f7c24912f201bc79549d183460d941fe49b99372)))) (q (q (ReplayFast.packedGroup 6 0xf4084807300ca225443c8ff109aa3f5a44ac0e50a06034406680731da23b2c8f38821109245442368943240a3bbc2de84db1dca19b4a3a87eb1de521e63e280e5007a04240de921d1042208c424913f128604dc2de88458b5617e21c4d21d037a021c0f480e5007a042403288211046209c4bb8849227e21bc1848315128e04d410c838924e5135604384d489af13fc03a93ad1df5135611f84d723ce13549c944d7847e021c06e91e7104221248a893d302ba135c05a923887df140c27f818b01a20334014802507de186444a86210cfa06b42928fb720ae3e1c82985c30bfa49821f7c5f30ce213fc281850503160fbc4228879057a416243cc5030a0a02fc0398019057a3fc47df8879036a06f4778934f014a0abc83282ef1fae02342a18e091ff921e60f480e5007a27d2422c0290032133480643ef87ba039c33885050a0600f40c5810900e64874410884908da21147f88fbf1bde419c90281e9127a27d434187d520960e1c0db83ef1f1d21162f9818b056e039c01e921d10424544424810900e638ac28184ff1fda3edc7e98309128608fc26d92388d2711bc33d891f118d1376037869309ba39bc08684fb275a39a213dc043010e04240f48e0501be20c441691651016248413d815a8d27034405f858300ea043428193ad1ee51a3643c82668cff126428c44dd8cfe272a236c1f706fb170c0ae410d81a202fc03a837d021a382c23694a509b911b61be80751c16043406880bf08da40bc28684dda3e240aa236c18100ea382c1be810d007a19fc81580e912ea382c1be818100e201d47ad8109021a19fc81580e908da1a1481681f70a7e137420d86930d1a371c10780bf0032212442a815b070e21149d783e30faa280420584091efe02949cd81bb1db9211603a80731fc201bc0328027065e0c244b5446d86fa382c03a8181021a01c47ad867f205603a408480731fc201bc032802708da40b40fb853f09ba2114800830903b620844b5c9210116021c0448ff71dba3dfc16182f126e52116705837d030201c403a8f5b021200f4086867f205603a4236902d03ee14fc26e80cd017e11ec11d81b51c5616ac42244dd80e201d47ad80731fc201941d99015062a0e2c4b5915e88db382c03a810d00e23d6c33f902b0dde01cc7f0862709ba271c5018e1708da106c1c583b3133d11b603a9001041e405423d89b108da46fc3df4e1786fa060403880751c163d6c01e810d0cfe40ac31389c709ba280c074810900e63f8410780d1019a01bc197830903b6208441188290586212489f889b04be38ac90285ab0bd6405409c93d520e21fac9bf90309c1b02fc0148019014e13240da8e0c9c2b0ba404c4e1183ee056a707c30901ce3872705c18b0219282619a846e8cff034405f91f08b1f163c284850b20bd163e826850d20a112d62858dd6821b0df40c08075021a3e942c78f9f096a282417b867f00ea35f406880bf0a1a3eec701c7630b01282605f8019015119fe15e8fbc896b01d40388f4f021201cc7cb803d00ca00a400c8ec7010e037433f8a091062026c1578f9323ce08fc4118809227e12d409b8fb51bf716ac2644a0980ea3b1c06e8e028cff01d476380dd00e23d3c0398f97007a06d4504867f1f62274e0fa89948cff009406681ab07c601d49e18f9b0cfe0b9c1578f928cff01cc03a8f97048a0c3c06e920105a1163e0c0807500e204347a7810900e63e5c7d2837d019a00940ed83091042468442492051f62163c0da867f1d8e28249e181ab1f360f8c9c6467f83020df408680751f4a274c2c7c07500e23d3c08480731f2e076c4108823227e00f409b85ab1c563ed428584bb096e3ef415b8f9312e24f4a086c18106fa00f403a807300e219fc2c78dfb1c1602d40f481eb1eb63d4c7b48f550a1214344e381db1eca3db441088230f8a454489f8e2b0b5604dc008810d05024f9c2f98a029c170df40c080e5007a01d403980711c1e40ac7f78f69201e042470581da9c1f0df40c080e5007a271c4fa4e0d8b5604da6fdc58f06fa03940c0803d00ea01c470689c71c1e37ec7ad4e0f9c1a271c1be850d0b1e0604072803d1bf601d403882bd1ed938362c7867f06fa060403a902b00e201d47b481e90212039401e921d1c1727d441088230ce2212489f8943026e16f42d583e10bf125de0f4810901ca00f403288211046209c4248921227e21bc4a18137043616f42d586710c6213742fc458f8cfe0df40c080e5019a02fc03a807300e2009400c81b5037a06dc2c78fef1ed23bac7c581e9014a06ac17083e312ee462c1778fd51ff6479c11f830f241125de01280cd03560f8c03880751ed201cc7f7900f1c1a076c9088821208e46849e1938b1ff5163e0c081bd036a01d405f80710032163c0538ebe8b1f06d40c081bd00ea02fc03980190b1e029c767458f83d206040da802506fa143470581b7037a039403a89771dba3bb415e8ed91c1a484477193c30b1e3b52706c075004a0c2418a830f20164f0c7fa4e0b836a01d405f8019014e2822704c30f22b537ee0f489f49acb108c4af49018f2624042e343ef819e03341f784569397060409389ca9a8303944fa41d1819a02fc012801903a237ec052467f81a2033c06680bf00ea01c46a081e903ce07ac0f68f5b1e923d8c7b5867f22ce11c41f7845d0c9a161a33fcd4103d2) (ReplayFast.packedGroup 6 0x3c5e558813119a13c560fd80d89e1f0f1c1d94f0d826243542da4f05842a06fa780c7a30fe13bee31988ac9df307ec11d4ef7a1fe16c2779c0e928e13bc631092709ddf01842654eeb81be4a3a772c1f1229d21fe075887e87e3037c1f84ee381d2458a76cc06b27950e5e07483969dab07dc97a4ed18a964b62767c1f5257527ce2b289f2935b023c4d64819808a2062703c06b1c0d0e36282838c9d9707cca2d4ec78f12510263cc6f318f13afe07192789d33040c9d94e89863e4ef2741c20127a93996088938e9cc7010c9784e6181c64ab272fc0ed22f12586075896092bb150c4ae4959862625624a8c06d12a1385630d8e1492e714ec4b9492b840e24aa0c0c207030138160218e049cbb10349ad4e5b86564e7272bc42721e93936106924a9c8703dc90c49d98c3a27624a3c069128d24de06e89369c7b101485e4e098ff638224d8c207136138e60a393769c6f081c83b4e318fee438a715c323210d389e35f88069c4b068c30887830801388e044808b262d38762b08e1b864e036270cc55d0ba24bfa40dc81b20f1385e11894389c2b068c4c24e0d86ca0ed2705c709132d38262219460907720ec000800f274d26764ce82849c071e043744e0181ce201a6fec783077137de8a2807a9aa700f496b4d0d85c620e2403c99d100d31ee2b0820d0fd619aa638c24528a1318e32c935694071fe43f84a0180ba05524ffc7b50f6613d24fac6ff0df21c0c68649f38a06163a4e5cb3f18c604c453a49c78de21bfc37e8c7a937331d49998c709363048ca2e49ad80de03c484f499f847e0c54140498b81e24a924c2c5990c21260e351803692fb1e3c89687da92ef127c8454973892e149c28b497188c2117c202840092db1b2ca35496b88ba4b1422b492b8ab2183433549298412117a477c24b0531207e16d82fa8dd708a420887fb0915171629e875b0d721aac11f8705125624a4496887511a6454447784e12472001c05682670e5215e2086d1dd0331029602d80a481a31a6437985c480cb1afca394019903e019408680d1017e00a400c858109961baa471c82d112b232c28c487f837a385240fc87f103d21e6184915890ef20c443b8266903f043403289f30dd701c437584ff0a063d9a33ec7750ee2179226ec1c9014d135e2c685ae89ab23dc48d867a88ff207c3ed43f18086238a17bc87d2471076e40b87be83a31a042fd866680cb006403280290995060630681ac80cb076c26e8181021a0bdc03281d129010fbe2f285f883a3062c0e883ef02121a042f989b903d201cc0378e531cc23a1418480eb0b86152446b43ef821202fc039806f0032348471b8e3906120fbca4086811c8607dc2a485c311ae48649e443ef81a202fc701427b8ce21602124c1e901d6235a0e8c1d101a202fc037858112e217cc3b18973097634ba0e8c089010e022c06780cd00de009401381d11bee37f41f882df082e06aa0e8c0bf00324862032c1db021a01bc26b8065010e02244c581d11c6613ec7174065821a076c1f7806f05ee092418484dd0316380407581e91aa60604084806509aa11fc33e84dd0316076c700806f05ee043412480eb03d214f44e3827b043919f603780651d0612540258809047e393223fc84b08fe475a26bc10d03b60fbc03782f704920c2426e818b1c0203ac0f481810212019433e84d7138e087426a83dd12d9135e1f783090316380407581e902120334037802509ae48141c5885122ca22f4436842f04320f8c0da81b7035638ca26bc06f1d06012c24a8d53031638041f78e7b07ba07a4084806f00ca25b426a821d043219c443c84d71cbe381c8eb467d80de076c17b810d0492354c26e818b1c02118c232827b0a7a152469a8e7b1d2a135c1c4c6830cfa1f5213dc06f03b60bdc086824909ba062c700846508c609ec4c583ef061203ac0f48181019a02fc032802500320e2427d89c71cee225410d81b5036e029471782e103564f0c1f18e5b048a0b4444793d8912b07a4084806f00ca21b426a9165011602244a38e5b1c5e21161c393748713062c700846507de0c240758d530f8a07a4084806f00ca3a0c73d84950096211426a91d71c0e397c43c821b0ce20e2243cc06f004a06d40db93c31c65211623180cf019a01bca2c83cb08ad0e2608488d7124216f4421838884f704340ed83ef00de0bdc124830909ba062c70080eb03d2354c0c0810900ca021c02181bd09aa086c10c8671138e118c2328e831cf6125426b892104f6210c25d813689af01bc69a80d1019e03342a585491d323a549eb924b0fd61b2436183990cda17343c244d590da21a48b2892108ff13640ae42f783b61374086818105ee0af46a943ef80e601bc4ff8e5285ef01bc15e83ef057a062c06880bf0b0e1a2c340868f0bde17dc17b43ef9a7213f469742f7819e033405f806f004a11fc3ea834d082e0bdc20481ab135a26144be89830b861c0c74d41db90fe076a1c4c845026d076e0868181007a13740c583ef09ae03941c481db243a140c27f807310f23fb20edc0e509fe140c01e806503b6135490e942f10f300f40848823227e383226ac5050a0613fc9d6905883b707a4072810903b60c244109199109245444a184db09b24c121c4c5030a0a13541c482b71de10e26282850300e60e2415b8ff08713097c072803d0711135607285050a06)) (q (ReplayFast.packedGroup 6 0x6845a0543f8b3e50faa15d4df285549069208612aa430c6c1908716aa3f0c6c16f54918182524275fc0471d7d54761af8380aa3708148405519894200daa8bc10902b912b62568524914322841b854c78182531aa8ad3d50c294d063cd9340aa27170c4cd4bcb981210745e554af884611a27b2cf6508ca52ba783cf071c7554460ce861087271e3c1c990fca9df1ecca72878497af53bc5eb550f863a1b92a86c03d00f5542e1dc9509823e1e12a83c0c301821172a82c5010a1a39aa7a9c7b51ea504fe09f8036aa030d841b18036a9cb0d9ca8040cf80e6033ca7255038b3e53a2a80c369006d53fe71485c31d1d3d5e7ab85c3202141fe3c7907e88ff1e3c23f4f3580d63cd25ebcbd708562e5aa7ec56d0cf553ee332866d29f3067410f81dca213164431e910883c3078c0f0821f2101446e3da911aa9ef05b41d954f5828e0e129a2d3450bf153ce21183e6907701b441d54f1979e10ac5c854ef884e108c5c754ed8c3a067430a4c7f98fe15b465754eb9156259208bc11702321e127e9c2271fa553a630e860ea9cf502c8dd54e580e2033422e83b29de308bc06c80a11de12d062d3861088772d442b68b40887310e421d54e38c4250f2a70c41701420d2417f54df8f621b92a6ec78f0f2a2f22a6dc6f30dfa2dfaa6cc1a30c29535e3ac8812a9ab030c060845ea9a70a2c1dc54d1893e13d2a67c6f51a292f1e5e387b8a99b53041bf54cb884e119aa62c4c1298915ee8e0857aa9930f5424554c7818a19baa62c4bf18b92b9e3928ae6a9871ec43c289838d42260aa3fc6a328fd3fee8d98ffb12c953061368273006d52fe19683290dcd51ce3da9472a97b14ec8a654bb919620b2a5cc6610fd952de0778759061a44ca886c79522194ffe9ff85b2a96b130425f8c5aa373106c8dc54b3907a245431f51b98f32164431e91b90fbd322e31e8c8aa96306440ee535b87be4d6a66dc62d0c66336aa57c673202d52b625f84d6a9571564333524d80ea4932a54c6ef2911528e3148676a93f4b0c27c5499818a19b283fd07f0f7952563d587eea92303542c254178836505c47a5335a66a4302a2cd459291b016c0f0548987c2265aa42c3e10f8d47a60c591e8a90712ec86054818b3e4e32a3fc28d0dd151ce1e5911aa8e31804a2ec6270fe144863ca9120a8b712ec890d12109ad431e86387bca8b307740f080f3015148ee00f923aa8a308a4243544386a21e541c8544199e21634660542f8d7e51e29eac5590cd9008e048802327a950ae27886e6978f1e3c3ca8791178d50062b8857316694fe62ac855b22c54f5e0ff81dc967b2cf43818b70a7ab0ff41ff809327954f3e048809307fd4f2e1b5836d006d4f26048808f03c138f671e939ca77b05242dd53af896200da9d6c70f0f09450609b914104354e763fd843d0fe145d6034917493e318cc8f989f0a49705249255393a91a1f729c7c63d13e14e3637486e52717157c278537f9faa109ca46497d8c6625f29bbc7090f8d4d6e384942aa60b0d9422683fca2c71fdc8b1500da01a0dda802c62d20094bd621391b2a5e30a9437352e38f661a8c3c252d98ada19d2763c3651d8d3cf610a8f3ca58b18f466e52bb8f020fea956c5890f7932ae3c7879119554a9e3d88784a54b0f2c706528f81d6271293cc61b0b32018402e85ba902f205c3dd5273a18e46ea938c3650805492e11481e2a43f12fc2d7510d86a225048864e0d852638327b5c2151ed548663b887730dc548462e18eb8a41350042da47db8c661f6a900c7a907920ed2493c4db0df6249a8fec1a708a218443bd87f0924f1ef44a989270d8147761a8879f10213d8e48f890511fa1e642c586331ec5474e1b2919b8f660ee27c5c58b1f16439a871c7b321c541de83b9074a247102c0d19122a2f3083c2375167879a1f1a8b1c7a30fd9453e1a883709c4b18742058e24a25b064498751238c221dd43ea4e0d8f663832887c1311f25442e19782faa1ff1bcca2150e385261ba27c9d4031f253dae2138f6a88d7219c4648215081242cc1fd819108364c3c2358097065e0bfa86ac0f7014d431609894031e1142f6166898b060538f63be8e3ca13f11343d787f0a10f43fc2d9507786a246d24dbc4650fb226da838c7ad0f09414685a837306a22e2a826c7b10dd93cb62078f2c9e133c243de500f8ea6119a806d10f0f7d29de37e870114ed402e06a845ea00b18cc66b4ffd91663fee3c7930c9fef10749d44f018fee3c024e6c01913993fd610a8ff1884e4ea27f7c3251fdb081422e47fd8f0e1ff22d0c5a1006d3f5e8e987bc9fab1e6c21387dc9fa7087c06c4fb7889a3eda7dfc7fb0fd93ede3d787f49f6b108c8dd90dd24f53ec685a910f23753e7e3d586ec9e531bdc7b48f2912c93e7687587dc9f371cb437b845a9f2f06dc2344f938f7a3bde4a6889f11ee3bda7c5d3ff0b613dce08085869edb46d43df4f6b9142439a7b4c7970e5a1f6a7b3c2cb05da0b227b2d0031f3a19cc8024f099e1225327b1c5af0b8e13ec33a4f55806e0db47a9c5a30f093d3e316895e9e934db423748ed81de23b279ec46f237e1eea791c58b1e453cee3b887d49e670d241814f3192aa255c48f88c90cf61d7c2374f2f8262442a796c34506051356098821509aa442a791c1310f26448a4b7c96f20e93c6e78d8f270fb23c8a794c94f2375) (q (ReplayFast.packedGroup 6 0xdcab2dc4232ae652bab2cc1ed00f1595e152818eacab1dcc3b887870e160a9c37656479a72591c6f7565385de2052b28c55b24cd473e8e78936ac5f140c284962eac9f140c6c6564d8f0e0a4c385564b8dda1c2a59ccb650ae62ce2b24c2370bf158beb178de6ac8f140c6f354dba9b62ddc37b8b78ac8b04240fb815cac87183484e564181d2039c6dd563fa42a1b92123c23f048e0dc2142c23f0509463e3ca918f229d58f607b95caac0f581c5bd563b8e1634e2b1cccb12c6f1c7c659563599a61c7c66556338e3e3332b18c2db26d558be6ef80612c2158b618b83091b8158ae11f9629861248e2630cc61026229cab13c2b71a555896b109623992e1c8467f56218e4a1c7c64c561f8d324772b0ec0ff0605586e074955eac331c7c3908c8cac2f1ddc3e880c91fe6115ab0ac7952645584e02a9212ac231e24909560f8e462bf2667ccc919a21bc4667560d82622de2b05c6f70dfa3312b04ccc70de63332b03c71f170558160988a94a26303bc89856038d3e1c5ab00c3df262957fe34f873f0e2d442e20e906f08ce0b3c88552c98f12105c96455fd8ba24282afdc117006d57e63fd840f08864c52afbc44d1c1949b639f86e2803f007c93655f581ce479aaf9c73f1c114ee62b093b8a2cf1ea48b355f18f5a198c3f843fd840e0ff2af7c7ab0e7e1b92256c59f095944963f8862722493246310861d19210d561aa8372abdb0c1c41e517188ca0c2c8b851efa3de479aaf5c6fd154d43263c98629219102660de804301be02643948e04a28304240f49140abcb186431081aca8df125c28c946f098955060279540a1af43042c590d6abb710ac1ac83e69d8b5794aed8ec4abd3045408c8610abcf188c2dd43bf877e4acaaf2c1bd1d89578e18a8286a8ff1ec4a3f8931006d389e2a58e26abc3037403d55df8aa213da460d06f083a2302a45c7fb2a9a1fc2a19d48b28655776942874c9d8b3b140db8ec0abb706ec7b74877808a0ba443b8818913321bc44c55d980760262aebc11102b957560888196aba710440ef55d184b20b7aae7c5590c1a51927a0cf410b863cdaae6c259219547be8f78336ab97153c2c14f4783d63d1a56bc7230e3e2b5aae4c0c101aa160aadfc01d2b7d571e1ac83e8ab8b0eac1d08486ab87215c4355131861a44c217bc30f05ed57067558ea5110e3aa2adfc033099556f601a803306de12928e2c1e9238a056aaddc08b060e0b8c89a48d18d6608fc91c483591a220d2adcc557094e13e2adbd30709c256d600795b3802a477a703c7230e6d1cf62a6873c872b01a4035839485ef381c17b55b1a2ca202c2c99516ab5f18643268610ab5b186c63155ab829a0e12a4dc0e7293601ea40dc81b218156a63559076ab4f24c4a72911aab4b14ec2bc55a380c209daad0cae315aa1bfc570559faa0200dc09e838092631a8427686e88fbf24c43ef493f8f5a1fb432c85590a491b0649f86c08883088c2208486ab2f1034acb559d8a46183aacdc32508c15666550872114f951461e39450877b0ef48835597877a4acaacac0612a3153ee3e687cb029217aca7d55938d7e1adc8174e018612380286dc79b21b643d28b4c1fb012204048b4559183f606aa8a5c1ff229544be033912eab1f1b4c334523181fa01bc1069230ab1b024c19180d8ab17150c24c84deab13042c0f3819684b70b7c12d871488fb046c0c0447388fa11cc3ea526b83ee49aaac3c0fd2b0b1a0484c5573aae6230a4c2c61b13095176a2e867691bf23dc46f55838ff610443c492c8ab03106ca2e557f81ce01ea2c4c58920f155f634f931aaaf722c446194aeaaf3522ca5753138efa1dec0d1933708164c4aabbc41d2add55d61e583b2aae722c4ab755718262439aab7c35307d1171e2c585c6aadb06448d4505989fe4162a53c019294d55ae09885b4aad33f84ab3c5c31fcd55963c08779077120461a98810aac7170c9d3552d86b210741c8531988124c62441c23f1106267a43fc04310fd3b8e29e8ee2a9eb1054a7a54d98c3a536270bc8011c2d26b610689ac903f102440f481981c22062731c0df1cc5547630c952c968318745a04407880e5472a4ec06b29390a0e184828293c701ac4f15411811a50428afc06922bd4bae0f592ea817701a405d556183d2545aaafc509008201eaaaec881104e48740029238a74f3b8c28190a91286004c00193a6933702244cd4f499e9242d21a0c34906820362aa5c7f90c32552aaadc6a109e14d76209935caab31eac3a587eeaaaf097c16782fcaaab04c485a555388261f52264c05f0991554608091a6a1a3434485a554f84725532991d3230f754d663fc9358a7730c849dc554d888e111406c554b8c9a1a52799c0a11e65552638b8e2b0dd9551e04880950c2905960b283b8aa8b1dec3be81248047102c0488093018e032494f8022aa871ecc149938caa8303c405455358c3a54d2a9fc7810ef20eda12ec28b04b954f61dc83b7051e1172a9dc6dd0f0954e6208823125d154de0c38185059554d6a74861525c2081c06c55338f661ba2a98c62302924f225e5cbcb18a154be0ff81d89f3b108c7ce91b0aa5b19249ab552b85c6119aa94c2e324f53fce048809308013f0e3e681e29da73fcc7698fc2aa330254a8c5527882a051c11381e287fb08341fe552588460fa2a91d4e5287d52063bd94809683) (ReplayFast.packedGroup 6 0x3a8475783ab26f9178607f8ea302063adc06d80c5007e019c04586df0da63af475d83130a1a456c49096dd1d3e07b42f086b304be20844149151125e450c75386df0da63af475d850d0eaa1c1497f966aa287090418792388bb7450c03d425781f637d401f80ff1d46040c75b80db018607a4b898ea704ae14ec29e85db1d6a3acc14c95b9070e16f4a3d921c84af036c07d8df502063adc07f8ea32e263a9c0f4803f011603140618d3d259e3acc12b8299070e48748ad8821062221247578161074a0eb42de949ea59f03fc75180fb1bea07a4045806702063adc06d8503274e170c9678eb91042466449096fd06263abcb8ad27d1d79095e06d80fb1bea040c75b80ff1d465c4c753825504ae00d40628d3d0bae13e22edcd3d0a7614f429f8eb51d663ae42ed95b8ae27022c0f4830f256a456c4ca83870a7e15047568eaf1d723af4923c4751c990b4618382e323de491c16856e18b7a170cb70417783ee07b474f8ea302ee5bac6fa5711865234f401881212e221e147a987b105315c4601883290dae5b3c14c45e18bc23ae2b34c20d0fd61c44b34866eae1f0fdc4d882532e1e396c836945325d95c3e2ae8d3d074a0eb43c286d90ba2527a954d2a91d595c36756829d1d495aeeb5d8ea491b7236446d90a9227a0574b85c01124715c26359874cae0f01bc07d80d8ae0b140c3408eb6ae070f8cb80c1b503555bfe0f5830b12415bf6045831123015bee05780b70a7a14ec29f85411d663ad475c8ebd012a56e49dc96b71d55485e184830f1d56485c75453898aaa1fac340866c894b12949c456f980e634f48f3921d1d4a00e41258041006e129475856f79d5a0e8474f56f583d25bb2b79c3ab1d4d5bc628096efad4e3aeab76c17b1d3d5baeb6c8eab01de00fc03d882111a65abc75e85610ab63ae475a958b0b865ba60bc8e9eadcf0b8c75456e581f24e946fa96d9007e5b72b71c03f25f55b860b78e9ea4234a6490852318a9248c475c56df80220a02b6ec0e900f55b6e15d8eacadb3140cb6bc1891be95b56171833891230c4c16988910e6d5b4ea4f8eb2ada307ec75156cf873a3ab2b66d0a11d650bb6062832505da0d32795c08b1e555b2e75496c9a6ea3a82b54c0611a7a07940f681eb03d2079c75c8eaf1d3e3a842a986810baa01c4048811b0cda199c9be87e90c160e9c12796a8ad8f0a1c8b09151000225d2b5ed6c32d795b160c68eacad8703bc18b85031c4d24d61718934a463150c29e8eb51d6e025491856c18eae1adc184940d001a48e444288bf0e6d5036184806b28195afe48b8736ad7b37d4b5dc2b51d595ae675b86b306124afc4e48077065e01f429e85410a7e3acc75e8eb900ea5adc751810525323abc4fb8e9f0bc2428295fc001001a4afab5bc6b30402157403a86df0d963a9c75d830913921d0c97b80d91d6e03e46fa850d2d665ad6afe8eb4ad67023429d807c9da31fac7414e07a3d637d2499d6ab1d3d24b63ac830d01de3b4419c86b50a7a24b44998e06925b1d6418680ef1da20ce435a8501125a1c9c3824ed1861a3b4444956af9d560c3407785031c4e3a9cb5796b1853a3ab2b57ceab2d5e3aec281830d01de3a9401f807b10423b464728ed0ad5f0c3407785031c4e3a9cb56c2ab1d595aae0be8eacad070cb43f59682ad53129401b56a785823ab2b52c9c90eaa1d5c75b8eab063e25129fac6bf092a152c27343ed87da105c86546c98d924fd2b51c4170142078ab50c72516a92b9e3938ae69dff3b1477f569f9852108c5f6569d9786312420e8c02ad375a6c5ca842b17a95a6e21384231715175e2eb85cf0f09176e2ed85df224d5a6647782cc97972f5c5e55697a0ea2f0ab4ac0e5043142ce20490b2985b30b4535813116612b963928ae4ad2710643ea55118c3a5442ad2cec51e053ce6ad28f390a5e3adaad2c5350a4e3ad292bc0e924ae5692b48c0eb25a55a3e6f98de70d7e369ab46c05b2d171e249a6568980be0552ad2c5272b494ade18b807ca38307bc854915510de057495b81969bd3470435b86b91bd147066d486b51b3d15e68e08578ad0f016cb0856858026137a859d0b3040a0feab41c7810e1e25c2b40c78507e61c6ab3fc25f103d59f627f8fb8a48319ac92080d8acf704840d54bb197622fcc20e8c2ea3f706e477548338e4e1c9456a4195822220c4416883322ca2154437915323f60652b3cc50309f63a1a953c215222d28662cb92a6940b04c40e249c9a862272450c8a0d0dee281250cca191391437683a90dd20dd4fae047809327d559de310918ca7df4fbc4f3529d811e024c94e4a198de61bf450c5433a866395ab3ac77f0e35490606580c7012a0244920567382ea441aa34c095012651a2b38c77d0f021b8a2c7c6ef0a0a163aa0ec54328393fce1b28ff2acdf024c0488365216559b606480bd0699380e3be8e02acd73a943568eb0acd319b430c86149ca713f4729566790ba23ac28e53ed812a024c38d53e18372086a98ac08f0126262420793eca4db103c98a5223880a0ffa50dc95124463b2a508c7ab0d3e49b24e4d431139228441f093e0942328443788a1aa7c3024c04a80cb01921bbc4cb93e0939328144e486ff1431599601a803306dd598e13794f4acc31024177831f0802081406c565f85b6102440f965d860203d405352518cb249421abc3570252))))) (q (q (q (ReplayFast.packedGroup 6 0xc5403e425781d203b412b49158d6624546fa81891d4607f475995c91d6e033475380d509e613dc268849f095216f475a808d275605ac74f89e31d5e08141068ea10c2e3ae42fe8c54922b1acc0fe8eb303ca035489c84f309a2127c75a8eb1011a245289cc0cd1d4e0c5413f8eaf22725d124adc08b011a18ec7544915808244ba0fec0cd1d4e256c74f82091d5e0c54ae48eb703fa3a8c07696db1bea140c29e88070d7e3af4ae48eb712b63a7c0fe8ea301da14f41018ea1011207940668ea700d60824757831504163ae433996db1bea140c41e891501aa034c359874d0fae190c2fd85fd1d6a44bca3280411d615b6e4ad96eca74f13ec949495bab923adc29e80cd1d4e07944ad8ea301da4e9c2e18eb9041a081c7578ea1272a0c541c5808922bd4e9eae48eb712b63a8c076853d2dde3abc1028ea11336033475383091d56572475b895b1d4614f407693a72db55bbeae48eb712b63a8c29e80ed274e37d40668ea7062a0a2435c96ee92b7572475b853d019a3a9c0c481fb040207fc6fa8ea11d723abc07485c312b55b6eb6d8df4adaf1524b6b8eb2ad4f5a9c6fa56d78a9a151475e8eb5094e25b2b68d1f11d4544e68a291ea91df033475381e50416083474f8839932a3aba31dc7111d6910962688eb4819b5cd4066837d81d6039c12bd6d71d450336b9981e51d5a0aa4155829d1bea3aec752806711de5d044148eb91136095c757830b279a3ad40668e9f03fa3a8c2328d0d25de3aa43888ebc819b3ab415482571d5e0c2c6fa88ef1052226c1558ebb2e823ae48cc80672da20a74752973310aa212406688391d7a3a8c0fd8425272a0cdc23682e31d66420c7544257ae662124b6881e5041208141be8e9f272a3acc066815d1d7a095c72d442583ca07f40fd81ff22723a7c75093951d5e109420e815d0112066431d918086fb07941048205041a3a7c9ca837d1d715cce41088ef2e614bbe186973291df23bc75d82a705423aacafa8ea491df5cd4b6880d501a6039c97791eb23ce3ac42828ea51d6623bc36f92ff1d7a17640668e9eada35ac475296d12e6944e60fe81fb22715b46b8d8df5007e0e1c073921d10422124ba28ead05560e8475d8e9f241620e4b688ea0ae8b08241029139a2723a7aba1d6cf1d5d5d06105820d04023a7c41c8ea2ae7f0aac753573b8c3e16eab5ac54b0a9a151c75996b51d715ca62e184e4819b5ca40ff80cd1d455cc6b8d8df4ae535c6cb9480891d4207ecb988ea2ae5337d475783192e623a8c0fd82011d423ae42a6973b007e3a9414d972901ce3aaab9dc2011d72153418c806903ca45640739735ae6e3aaab98c8392b835ab475d40cdae36083475c854d040a3a8404481e501aa37d407280cd2e6120e6b9b8838a273454c7504839ae763af46fa80e51d5e079406a80d31d560c2c232973d070e44e48b987d7117a226c217883907c60b84715874d1d521b7c1f28eb32b823a84b9a82071d715cf66fa8eaf08ca0c2c07296b11d4a00fc8f782e31d52420c8368eb30d661c4497d8eb4ae7737d40728eaf2e6e3aac3ab8961112e5ac48cc9739a3ce3a92b9bc2a31d5944e60728465227210cab9ac0e503ca14142e1854910760c2c14d8eaaae671d5c19e572981120794b9491e2ae63544cb988eb2819b035406080cd06260c641868ea91d5e3aaca1a82090546063ab98c0891336478c2de8041250f4bfc758524fa3be25d6490800512e9484603a89c901b24e5c1828329063e3aa47538eab048a493c91c8885117e4a1a2bec3170a7215742a885570e763ae475b8eb50a1a03a4b5986390af90e5e074912e84af094c754824b1d4a00b401382570dbe0e5c9088eb284af094c754824b1d4a16f401a802d004e13e475985c31d72158494c87eb041a095c7419389020913e62af84f8ae5f0c4c75e83071d560e5c12b572b8a0a02e4056830500e6272424c972b0d6641b414c88ef1d5200c47528307007e3aac03d882111a6137c2de972d1d3e170c12b92991d715cb6104816eae5702b497d9729807e5c32b93c30b06323aac75e81030aaa48524cec5050d722672b92c15b03d2062c751572387963ab2b90c53b092e1462b8fc2a71d555c7615282ad1d5624b475d571b85523ab2b8cc2bd1d594a0e9418160ae2f142cb89c4f3093e3ac2b7ac32d12da157c01780d8a49f272435c86b71d66493c75e43bb9d7a1d642a080ef0d660c1406b85bd07763a7c03481f505123a9c1918ea927b2245c39d87d92cd7174475c428983ea01a41c594972302465c8ce80110511525e005800d292d42de3ac80ef060a0ca41928ea71d525af47528e47216e5b521ddc4ed07755426045824528f1527e182831d063e3a9c75782450716515e144884f28ad23b63ac88ec8e0b07a40f585e19d3e0eac757439781161b7c759806d0d9a3aec06d80c50182030c05e83971bea03f407c97071d6e3a8c755853d0ec20c1c17196f522650e5e36f8eb30d9a3aec06d803f0a0a01ec41091a1072e4e0c755439782063adc1cb853d0a823acc36f8ebc872f03fc75181031d6e036c06280c11092234c01f86b3011634f42f08eb30a060e5c49c96dd0b7a004c413886f0e0a02d418883131d5e3af436b86dd259e3a7c2e1815b1d720e1c3f58e4d0cda118ca3dc67104394b3e1d5816f023a5422382c06722b6248474f81e703d6) (ReplayFast.packedGroup 6 0x3aa4b558e9f25060e2c75790e1070e3af4b608ebb238a50344f7808908c65b228e2d4970d9e1b1475e9283070e00cc00e8025005600c403e8d3d0eb23adc8458f5508c2481c2bf49ef86fa503419e800d13de225a870c31f064a3aac754837d1e551b6e94196ab1d3e5c9cb8d807d292e23bcb558e9f03123a8c0f49509238a3adc12b86b31a7a3ab415d82b505823aac7528ebb138a5b040448ebd1d421b6c36a90e0aa131acc18f8291064a3aac7538ea906fa5422b93ceaf07165c6eb8d8ea691df23bc05780b70a72525c35996ab1d3e0ebc083803309e216f40ae90a92aba3a9c36f96b51d795c560ae85bd09e15c06b558e9f004a00ac03e9700a92f00cca4b84f2ae0f42a4413807eae034a6c0818eaf242a0e2c75356f18eb25c52b76c04124ae514c75a56e387ee3aa2b5dc3af20da3aa4045912ea92f5aac74f83af020e14e42ae85570aa23ae475a8eb703ee023412b88d7006616f427a5283a506157475c96ab1d3e14e40fb85511d6e095c08383af0aae3ad4046915ea5075aac74f83af006601f427884f30b7a1acca4b8eb72d7637d40c491c51d4607a414892831d4d5aeeb5d8eab006613c42d185bd09e65aac74f81070ba23ae40fb816321520df435996ab1d3e0ebc69e955d1d4e217436f81211d7a3a842a6899aad77525c75b803309e60094015807d020637dc41b9602a92f00cc278966b04ae00cc27986b309e2168c2de96ab1d3e0ebc0838d3d03ee14fc8cb8089292e3a84753812110b9563eac78ebaacd301ec0028280accf213c63855b3ae6e3a9aab1c55d0aae3ae42fe8eb490b321648ce82452a770e2c140550b86fa1afc4e296baa8575b647138df49d970f8c76553ad804a00ac03e80db04ae03642aa8eb6a42f05e47514f53ab66139a406c54b2e3a37d4b578503054e203435a8eba90bb1b64370878489f30a8475243af806234f418283af10ba3af47a9829909f23a7c08e811f0a3913e60158305004a01f442e8ebd00620ebc7a982990e82036439f84f91d6602d40839217010a48d603e846d02ba3ae42de866d0d0a1a04b9b8104a42f00ac182802500fa217475e8031075e3d4c14c874101b21b3475d86b309f23acc05c80ad0066007442990a911ba209c8a1850109c212542658eb0a2873adc07e8df50a0a47aa7a9c3af2e6e3aac185974293c73acc14c829b0d66278c1538ea51bea5b8c75d44f9875e34f47a98eb509f2217475e44f9806600c472d86df0e1a0da427c485d90ba0eba7a9c3af22865d0c1b483af006634f418c83111d7a3aa436f870f09f33d4c27c51c5804a00ac07e9234a28714541d7830500620a6472d92ec90bb0c34b9a46d79d963ad22f1c1632156562a2bec5032de237d228ec6d72a750ebe753830f1d520c54757857d07ee00cc0158025003a4f2c1d783171d7a00c403e8d3d0e1e147475c863f0b463d542f181248c7f1facb3485a70cdd1476753830f1d520c5c75e87111d6a0c54757857d07ee3a841f183091d5600ac1d780251d123a8c2ee8eb7017202d408386730bfa3b2c42e88eb1232147428d863f09324eac893c5bd25fe3aca2becea706123aac03e802b060a0ebcb838df5062a3abc0128e891d4603642ee8eb7061e3aa418b8ebd017202b401980311a7a432c387834908ae4cc41b48f530fd615f439f8eb9023e13e474f95631d650ebe0128ea70bba3adc1878ea906123aac18a8eaf062e3af40568305020e01f469e85611d72449c8a18461229611741c383691d46118c23a870f0ce6542c1d791c51d3d450e18b8ebd0ab63ad42af8eb30932158475c830f1d520c5475780b9020e0f8c1fb8ea10bfa599c7655127862e1d1475e45dd862e3af403e8555242d15f63f393ac84b31adc18b9239110a23cc45f857c804f1a8c359872b006a00c403e8d3d04ae009c74f816f0bba13bc3d88259049e449ca158ea91d4a3a9c15f8df52dde450a013c6b3004e0a347534027804e095c11e802d00fa0c5cb76808b011a3aa475a831b049a155c75297071bea5bce91c96efa2a220848f356ed862e150412b823d23bd009e016802703ee07a40fa8eb91d463abc2ae8e88a8af0c5c2e186bf28ad5b6e034806b2de63a7aaddc5410a96151c75b8eb31d6a02544a244338fae3a8c0f4838701b602f4755807d00ee0414756839d1d5e5c9c23284331176466414e9738a8cb07a40838003272a5c0403c52f183ea01a412b88210016248418a830b2e6a3a9a95bc6b30dbe24e47595281807e469e14d8ea4a273150418c91809bef0c848d349e3857e4bc20fec4652b75033689e8c7080fb23bc03e95c91d6e095c0fe8eb3019a3a9c06a85090a1a3ac475d866925fe386435986cb0b7a176475c8ebd1d3e5b5c18b828913363abc1028ea080fb572475b807d0a763ad429f8eb903fa57f4759407d80fa23beb628df480fb572475b8257019a3a9c03e80890002002c7508203040a3a7c7578df7240901f64f18ea32b923adc12b807d1d7623bc75c91eb105623cc62ac75b1cbd01f64f18ea32b923adc12b81fd1d66033475380d518aa3af436586691d6201f418a830f1d5e3aa410687111d72557c79c867325012456479857680fb572475b8257122a033475381e500f93156ae48eb704ae24540668ea703ca4ada4f1d5c91d6e095c48a80cd1d4e07940c481fb03fe37d47508eaf0112)) (q (ReplayFast.packedGroup 6 0x37d242cc6bf08e120361be86d7ad563a7c0fb82ed1d66170c1d784710d7e3af44ad863fad563a7c1d781f705da3acc2e1863b820e235a238d3072b6a139a0e8c2ed1d665aac74f8069075e02240f7880d1d4e18fc755847106fa1acc0e88eb90b86152442088dd1ea5074636b8eaf005618fc7558859004a01f41be863b01b2074475e880d1d4e5aac0c882ed1d663a7c019801d0fd623bc2a1853d24623ad49d28df51d4624f41c38ed491df074475e86d71d5e1fac015863f1d562164012807d06fa18ec06c96ab1d3e07bc044819100d20ebc0838033003a475c42b88ef070e11841f193cb033204942fd85a3298d23be044880d1d4e5aac74f81ef0c7e3aac1be84710d660ebc8b046d78c7e3aac4068ea72d563a7c1c588ee8c7f074475e880d1d4e5aac74f81ef01120bb475983af020e0094015807d06424eb431d80d902063adc29e8ead2a26457c75c83870716491c757463b83a23af4b558e9f03de02241768eb300d20ebc29c855b0ac215544208eb51d723adc46e863a88e3074475e96ab1d3e07bc04482ed1d6601a41d78eab06fa438442088dd08e2156c2b085551d6a3ae475b863b8932170c2be84de88e33aac1be96ab1d3e07bc1d7808900d243844208919101a3a9c4ba8ead07163abc1c3885903a23af40c8954500660074012802b00fa34f42388eb90c7625c41768eb32d563a7c2e181ef00661f5c32385fb0bfa149475a463b85da3accb558e9f1a7a01f40c8954503a23af4755885912ea0e1c4068ea707163abc75684711d72170c1be81ef075e022403490e1108224648eb8857020e18fc3eb86470bfa18ea31fc07d08c21c441f186d688e300ac0128033003a00c43f58e4d2d06118423893cb1eaa18fc20050e1ad563a7c4068ea712ea0e2c75783871d5621640e88ebd03220bb47598033003a0094015807d0a92150c75c8eb50fd63b56388897188c24f2c4b849759d5621644068ea705da3accb558e9f004a00ac03e88ef1d5e25d429c853d246203649d28df5127a3a8a4baceab11de3abc1be81d11d7a5aac74f81ef01120bb475983af020e465c2e18959a4fa3ae2477c85906fa203475391c505da3accb558e9f004a00ac03e85390a7a036475b80fd274a37d44fb8ea290b30df40e88ebd101a3a9cb558e9f03de0bb475983af020e01f419683271d5e3aa41c583e510b247140cc85490a7a17ec75c8eb70e8e1a048d241d1901a3a9cb558e9f03de0bb475983af0d7e152c47781d11d560df476a838b21c23aba0e8c8ef01ae0bb4759880d1d4e1afcb558e9f03de041c03e831b063e3aa47578245293e0f941c594570b7a256476a8eb910fa095c42b8eb703a20662477c2ed1d66203475386bf2d563a7c0838025005601f4477897501b6095c1be883d01b23adc755838b0aa6153c7578ead1d723ad423a9259143525d61768eb30a96203475396ab1d3e07bc0448069075e20fc89e91431d56542c03289751be9450eb558e9f101a3a9c75682ed1d66152c0f783af011201a441f913d0d7e0abca3a8ea49dab0bb4759854b2d563a7c0f783af0112203475386bf22c123be1768eb30a96203475386bf2d563a7c0f78089075e0e1c8b0883d85da3accb558e9f020e0094015807d01b6095c06c8eb70aa6153c75c8ed51d6920361768eb32d563a7c0838025005600c403e880d107a036c12b837d1d6e3aac18e92151bee48cc14c854f1d7a3ae41c382a71d6a3aec35a8ed4907b064440688ef2d563a7c0f7808905da3acc1d7883d1d7a3ab415582a91d7637d435a91f693df154c3408666907b0224b558e9f03de0ebc0348191101a23bc41e90a9020e00c41958299070e056a477c2ed1d665aac74f8025005600c403e85390a96152429e8ebd1d723adc195955124660a6406c836901fa04946fa85a70b4610cca63480d83225aac176880d2d5a23ba406c80d1d6e06444f7832924de5aac74f81ef01120bb47598069075e041c012802b00fa1b342aa8ebb01b2450c07e8821109224842a492350fd63ae2406c2932e6e3aac0c889ef065249bc35996ab1d3e07bc04482ed1d6601a41d7853d101a20fc4208ebd113623743668ebb0a021d84b94833d1d72118c726526f85da5aac1be93ad1d560a9c47749ef93de57028e2d6ab1d3e02240f78107075e457a4f7c19105da3accb558e9f004a00ac03e86ef11de0cac9d689ef0a7214f406c8eb7274a450c08180fd1d462084755884922a60e1cb9e49efad560bb40c886ef11de0cac9d686b32d563a7c0f7808905da3acc1d78ead055247dc6fa48efaa8a59c4371877f02490bb6b558e9f00d20ebc69e9283292e1acc47782ed1d4e1b7c3698ebd1d761b6c750808903de27bc41f889b122e471475797371d561d5c97784270e754716b558e9f00d223bc69e949705da3a9c36d8ea103de0ebc04489ef107e245c3698ebb0dbe3af4359807d2d4a1cda4f7d49705da3a9c1488025005601f406d825701b2154475b46db8242048c42e42edad563a7c01982ed03ee3ae42ae926e85db00cc0158025003a5aac74f928307163abc1d794970d6623bc870838700fa3ab436d8eab08ea115c9e589451d6e095c7958ea926ea3a8409280890b46477c11f8ea505da13c236dd6ab1d3e1b6c6fa94970d660ebc083803306fa27bc2af955d21525c524f7c3af06fa23bca4b86b31e56) (q (ReplayFast.packedGroup 6 0x94015847103d23a8c0c492f71bea5b0c75b40cd82b2147475382ed1d665aac74f83af0c76033436b8ebd0d7e0a24757831f064a3aac75490b71c8e3adc44288dd27a24fd475a908d1d61033606b81590a3a3a9c21a8eb905da3accb558e9f020e02ac12b837d1d6e3aacb8083210636058c75e8ea910a21afc06646d782b2147475396ab1d3e0ebc083832d064e3abc75481f50716489a31dc1590a3a3a9c21a8eb903a23a84b558e9f075e041c3068eb5011a18ec36b8ebd065a3abc0fa920c8daf074475084351d72183475a85fb02b2147475382ed1d661afc8ff463b81ae056421a8eb92d563a7c08380ab04ae0df475b8eab2e02058c42588e70dad056628e8ea7086a3ae41768eb300fa16f40ac825706fa18fc75b8eab01ae1a04b8083210636199c75e8ea90d7e31c450786d682b30bb475996ab1d3e16f428e8ea7086a3ae40e88ea1020e0094015863b03d207d40ac8ea31d5e062434289751bea25c475e8eb50d7e126438992f71d6e24e446c90a92e4a3ab2389c6850186035c741909d088a068477c463b8a3a3a9c1768eb312ba3abc31d831f064a0cb47558ea91d7a022c122942e8c7716f431d895b0e263af231dd6ab1d3e1474753863b070e257475782ed1d6601a41d79181233223bc28e8ea703a23a84b558e9f00d20ebc0188f2b23be3aa411f83f726e64dd475293b105c2118c89a8eaa91df1ae426d91eb101b5a9c75d463b92ba3abc2de84351d7218ec4068ebd12b615843f5970911dd25761768eb32d563a7c2de851d1d4e01a41d7838b101a3af44ad91812332467447786b909b63aec4cf966911d63a92477c3af0a3a458475348eb857237d2406c63b0a3a3a9c1768eb3075e1afc8b0871385da3acc28e8ea70d7e1cac21a8eb903a23a84012802b00fa022c04689df1d523ad42ac860d01b2531c3898f9e8c77147475384351d72074475082ed1d6601f406b863b011602347548eb5064e183475e866f0e261afc7cf89de8c77147475396ab1d3e01a41d79181233a18ec75e8327226e3aa231dc2ed1d660ebc35f82868a3b10d475c851d06463aa404583af063a3aac1be96ab1d3e01a41948eaf03ea210447586d7124221a406b810700fa18ec751846511ae07d42de947b0ccd1b5e0e88ea105da3acc2fd860d12ba3ad231dc51d06463aa404583af063a3aac1be96ab1d3e01a41948eaf03ea210447580d7086a3ae40e88ea105da3acc31d85bd0d0a25c484e8eb50bf6257231dc51d063a3aac1be96ab1d3e0ca475781f506463aa4045863a8a3b10d475c81d11d42048c09096ab1d3e0ebc0838025005600c403e8d3d0c7e203436b8ebd0a3a256c2b0829901b20e1c8cb81e903ea3a8c75787eb2e22531c33681a90472117236bc6d711de37d41768eb32e6e5aba406c6d7086a3ae431f81d11d42048c09096ab1d3e0ebc08380311a7a20346fa81891d4607a44778ebd0a3a256c14c838722bd23be176971d1d6520361768eb32d563a7c2de86d7086a3ae431f81d11d420ebc083803111de20340f481f51d463abc34289711d6a25d475e89e30cca06a48a596ae93c710d475c81d11d42048c09080311a7a1fa43c289e32e460a624f1cebd05da3acc36b84351d7218fc01886c71d765b3c49689e31d5525d62b08ed092e31564b2148ef886a3ae40e88ea10066023475a88db8ab220ee3068524901b01a48af884123c60e1c46e800705321acc49c46d7886a3ae431f81d11d425aac74f83af00660094015807d1d6e4bdc2a98ea301b207a407e8df50dae16f434086670c1a3ad404691e3008200fc7588eef1d491b5e21a8eb903a23a841768eb32d563a7c1d7810711ae20ec04684ff1d6a3ac4306908c8c7f0094015807d01b6095c06c85531d6d10d621a8ea70c7e0df4b9a463f83a23a8431386d7101a0e1c01884351d4e0ca414c8d3d0246048428e883d1d52022c31f463b875e18ea41ed375235e1feca22480d886a3a9c36b83292d563a7c0fb82ed1d66170c0e88ea1024604841d78107006234f4935885311ba20348cb808b011a003c7548eb509ce1acc14c8713075a1e12406c2ed1d660df49d6883d1d56236c75e46d7886a3a9c1768eb3004a00ac03e880d0dae036c12b837d1d6e3aac6fb831d1d7a20f446dc6b5054e3aea36bceaf0dae0bb475981072d563a7c406926b10a623748b284351d4e07dc2e181d11d42048403483af0062465cb7e800f1d52139c19186b312b60a6475e83b726861ebc3ec89f88daf20341768eb3020e5aac74f926b10a6237421a8ea703ee170c1d782a30dae3aac26f837d001e465a406c4351d4e5aac74f81f705da3acc2e183af070e5cdc7558ead06fa0aa414e86d71bea3a9401f807b10565aec89788dd0d6637e236bc2ab05523aec2828df4886b10d4751880d1d560bb475989711d7a1afcb558e9f075e3ab436b80e511dd1b5e0fb85c308e110d64068eab05da3acc4b88ebd0d7e236cb558e9f00fa10d436b883d070e0e2c9548eae91b70bb475996ab1d3e041c18d831f1d523abc1c5966724d510d64b88ebd101a3aac1768eb32d563a7c08383e311b60c7c757838b086a490c93548db85da3acc4b88ebd0d7e5aac74f81f70b86074475083af004a1b5c12b8eb722d23ad446d895092e3203475596ab1d3e07dc1768eb30b860ebc0838321275a256c46b48ef8576) (ReplayFast.packedGroup 6 0x176a12bcead004e095c03a80730dde1b9cb628df51d6614140388e9f248e3ae42a4831b2e51095eb628df500e63a9c03883ed1d3e274c75740278e263af44e486ef2d8a37d403e87e5004e3a9c3738259106e03647548289063e022c7238eaf233a454441091eb2d8a37d42858eb11c325ad476c8eb8804f1f943898ebd13925b146fa807d242a009c759829b1d4a0fb427240278a720c744e4802500fa25142ae855709d63adc75c8eb504ae00e48518295004d095e04696c51bea0c744e4807d128a3adc286875504ae019c69e96dd24ae20ac8cc8eb111e6397c75184c70b6e21740bc8e9f03ee44bc89c83131d5e3aa423d83a507e6115a3f2c7e52b651396b628df50a0a00fc29c802500fa4bec03d8eb5104215644698eb909ca5ca4b7b96e08fcb1c4c75e89c92d8a37d403e831704b220dc06c8ea90512391c8a888210fca3acc2a5880c8fcb5b146fa97172d8a37d403d80412e25096618b89c92d8a37d403e80d70a721f944068eb3128a15742ab8eb71d723ad43aa850d2d6609640f981f9048a3a847578ea907ee4ec411f8ea4901b141440347e5ad8a0fb46fa471393925b146fa807d021a0c8475b80d904ae14342af855b1d661c1675a920311ba20acb628e068da30c348c043a1874206aa2beceb31d4e15f475286d11d7a5b0c496880c8afb0c2403682570a72009403e96bd1d7a156c2b08eb51d72023424c857d0dae56dc41f892123021ae489e882122fe3aec26f96e1070e59a447546d783da07dcb748ea28da30c24197855b1d6a158475c857d011a095c29c96c51bea00fcb75912f0d8f07b47514177865e3af42ad8eb50ac23ae4046806d04ae14e412582531d4a3aa41838177107e223c9c145e19d561d841be85e10496094c75292d31d5117862ab8eb50aba3ae42af8ebd06fa009414c842f2e620ec628683b0885f07dc0fc85e08763019c046830d0a7223b489793ab0072127c85143a187c610ba12ac705041e0e1c755837d004a01f4b678eaf08ca0ec412a8ead07420e8c1cd8e9f2df251949ee43b19d5e3aa40488ea124e20f944d283cb090d0956382838706fa00941f18365085e22ec45e919922e65be41d88e9e80cb09541d48298802b45444698065002a4e02335c56506120df403386b32d664afc75a89212d72150428ecebb0d963af2273c03f061a0df4713807b1d4e208403991a100fa0c349c18e271d525634753449d9d7610cc7558ead09ce0aac75382b701fa37d4752803f061211e4751837d0f8a147431d8eb3093a01ec41091a102fa4e0c74f8ea922b618fe388808d1d6918ee365870a893b0c241be863b09b605f474f915b23ce002c24e463b847e0c241be96f28a3b5b5c75c80af02fa3a7a273cead1d765cfc75d84331d563ab416082b71bea3a9401f830908f23a8c2aa80250b0e19c43408eb92dae07b40be8e9f13ee456c6a08eaf011602240da8ea909c34f0c7504479820215548f84435893e25b2219d7191d750fb607283af9d460eae0c58eac8637141446c88dd215220ac236800300fd0a266fa80e51d46095c75b80db01ae47c20e8d1a10512074475442898a8e5c7c1298093011a0094197837d05120a8483683ab2db63a7c49081ef1d420bb69e1937307da0c0a144c32900e6234c046807d1a7a1acc36986c70da23acc036849909ce248427085bd259e3a7c4a881e91d723a8cb6c92f71d6d0746b8f938309f1058e0f693cc8247119410e410d820637da057cea31bea02bc05b80b9024601cc0868ea71d563ab40b18eaf248e0e1c8a34163815e02dc0398159932a3a9a091c12300fa0564190923282470094016801b005e02544e48eb51d76150c75986cb28d9043606680af016e009403e807300ea3a9c759893d13ee150c00c83871d5e3ad48f58e4d0fd6209c231812308c221bc9ca8ea107c60874338810c82b33a8c6fa8eab019a14e403e80d902b23a9c0b18eaf051210cc34083871d4611946fa80cd016e14e403e8d3d0cda19ac0e885bd1d42058442888bd248a3aa4387943f07363ab2144ceaf08ca37d405780b92e7a5ac475d8ea50d9a47bc83696e683a314e44958eb50a863acc36f874c82c73a8c6fa81591d4e14e43f5868102c624ac75a85431d661b7c933416380fa1fac06693951d4204341f196cf08c1056606680af016e02e403e893d13ee3ab41c38eaf0fd63934230846308f20f8c0ac93951d420434338821d24fa21bc359955c821b1fac05b85390cda31ec2de85fb021a250a0acc7eb004a34f41fa81231d6a150c759815918f6181ca234159aa7249f471b92cc824724aca9c8180819b0cac1968ea713ee3aba012cd3d05da3acc0e88ea10242048c012854b0a92150c29e8ebd1d723ad475b870d0f0a1f94340892a804b074475096ab1d3e0ebc0838025005601f421a8eb902b203340b18ebd12b6158406c82891d6e4e9491e8ea304923aaa144c0cd086a3ae40b18ebd12b618fc0ac96ab1d3e0ebc08382891d4607a446b4289819a10d475c863f05da3acc0c496d91bea0a2446e882b23d50a261768eb32db2058c75e84351d7205642b081d11d4200ccac5883b1d69058e06684351d7200940e88ea102c63aac91e8eb705da3acc28e8ea70d7e18fc0ac96ab1d3e0ebc23881e91d460624a15416385da3acc28e8ea70d7e10d475c80cd0c7e0564b558e9f075e)))) (q (q (ReplayFast.packedGroup 6 0x459404080712c363ac2040d6ab1d3e07d400380db2d8a37d4033802500fa3adc9d281031d463aac8a9846525d63a84b81969480e35aac74f81f52d8a37d4033800701b6248441080c5017e02f40128d3d0aca5cdc0828ead07360e8c00a8ea5007e5b948978eb30a1a563a00ac24b09490046b558e9f1d5e07d400380db2d8a26546fa4007800e3acc00880150aba1b5c75c4015800e3acc00a81771d4e00440cc8e9f03ea3abc038807d03de3a84048807503ee3ae494c8ebd24223aec0408eb70eb24e5c754830906fa0a24414889b2daa3ab415b8ea4833306640408eb700e2001c759801502ee3a9c18496c51bea009403e816f070e0a24410915105020a1c00286b32b72497475a82591d610a260cc80811d6e001c75996c51bea586c94341998022001c75981991d3e07dcb354199800e1764759401181023adc03880071d6600540bb8ea706125b146fa837d00223ac40208509225e4afc04686b3084900461448ea90126020475b8071000e3acc03a801502ee3a9c18496c51bea0df4033807d093e00448c0808d1d6a155c9cb80d91d5e0c9c0cc83bb214106660038eb3011a3ad42ab866880230a24754809301023adc0038eb300ea005403e801109e64e5c06c84f11d5e0c9c1dd4011a33a5b146fa8067002a0df403881771d4e0c240038eb30aae3ad404691d710ae157475c93cd1126020475b855f1d7a1d6419e846301ae0a24754807d052a3abc16a87d708be4cc41c383e307ee0a0475080112ac6066216ac01502ee3a9c184837d2d8a37d40338071000e3acc2ab8eb5011a210445f80811d6e157c75e87590e710a5600a81771d4e0c241be96c51bea019c0038eb30aae3ad42ae8eb9279a224c0408eb70abe3af43ac8961075d0a260408eb700e2001c759801502ee3a9c18496c51bea0df4033807d0116091479593d923021acc44789172332586c758849f28d613cc75e80d70eb244c416a873908c6108c92d8eae819b07a47514081800e4ecc7594071ad563a7c29c80071d6601d400a96c51bea01f4b5a8ebd00e23ae429f85451d6e3ad48b580cd2da101c6b5a8ebd2d563a7c05b80071d6600541be96c51c32174475880711d6e02bcb5b93b480e35b146fa8041016e001c759801502ee3a9c29d85092dba3ad4410866b2b71001e00380b72d560a22003c02500fa001c038838701023a7c0b785d502f21b1c75c4081800e07a41d7407182ee3a9c0408eb700e25b146fa80150612001c1be880709fe3ac495a8ea52d523a8c0bc8e9f03ee426c75c400782ee3a9c0408eb700e2005418496c51bea0df4012807d0512001c2de816f070e5b1a038c6bf0529001e14480710636150c2a48eb5000e3ae218dc0811d6e00540bb8ea706120df42388859052b1ae424e8ebc800f020475b85532d8a37d403e916b000e5c142c0400781023adc00a81771d4e0c24b628df506fa389c75e849d064e1ae47548e47110a454446e882109c6001cabf428981023adc00a81771d4e0c24b628df506fa3a7c75682890d660a5475e849d101a152475c818b015d0a5600a81771d4e3a7c0408eb706120df42a588590b86561475c4289802a05dc75383092d8a37d41be806705123af435f854b13be493a144ce9f01023adc00a81771d4e5b146fa849d0aaa1ae428289df1c02467c75c80af0d121602040c4d3002a05dc75383092d8a37d41be807d2d8615f4281853d1d7a201c35982891d52024c19380d900e23a7c14a863f01010a560fa831b1d5d0a260bb8ea72d8a37d400a83090a7a0df428188070d665b0c75e84d30afa0a24757832d052a0c6c74f92af01223a840f39216863707dc4ac429582ee3a9c045853d2d8a37d4281801506120df4040c06701010a260bb8ea7011614f4b628df50a060054184837d00ce02040fa893283a346849c1417782ee0c8c754832b1d7a00541be96ad1d761d5cb5892d31d4905de039807d02ee3adc8b58eb505120744759428982ee3adc039807d0aa2036401789c91d761b4c95c41d182ee3adc039807d03a23ae42a980d91392127475e8ebb0aa60054b628df50b0e5c1427384f883a305dc75b80152d8a37d40e885051d76127475e86d7061a0df4b628df500ce4c0c41082a12e7107462a1808d02ee3adc039801506fa5b146fa82891d76127475e830d03a244bc01f84f883a35b146fa81f91d5e074490d4289802a5b146fa807d139203642aa8ebd0d6a0c3436b91d482ef01cc00a832f2d8a37d403e96ad1d76272428680d9052a1784759892d1d7a05dc2b0855b05323ae475a8387085e5bdc2e185e32b16000c46e882b05110a56b628df51d7600541be802500fa0c6c75986df0aba155c2778ebd1d723ad4149828d02de0a541d8431b8d665b146fa850d002a0df44968ebd0ab61c1214ac1f71d3d005600a8eaa8513140cb6e4015802a10ca12cc5650a123ce424b8257adba2254410402780ea036401784f2802b56cc00a89c900fa1adc35c8ebd1d660c849264015ad8a37d4013807100e601d474f83ed1d4e3acc282825704b226841c58eaf1d5a0abc752823f007e01ec41088d322a2005491c8ebd0172491cb948eb884b3009cb628df500ea3acc28280731d4e0fb41c382591d4a0abc7564257ad8a37d401380751d6614140398ea700e20fb43778e0304ae0e1c3d983b9055e3a9412cc285007e) (q (ReplayFast.packedGroup 6 0x208497889fc801f0fdc9e1937321021874b51400d9d5a000c18a8eaf062e3af400380bf0bba3adc1848eab2d8a37d41d58ea301b6003475291e7105623cc15e8ebb0a1a003c9238c551d71003e00183091d560af475d96ab1d3e5b146fa800701b6003475291e71042454442483151d5e02e405a80c51a7a0e1c1cf839902c20a144ce85bd0d665b4a006c00306120abc755400b80060c2c75783071d520c3475e83091d4e5b3c8414003800e02fc00580111d66000c9d296fb0a7e59aa001c00b2d8a00540038105001a3ad475180111d665aac74f8df500e23a9c00188211092454485084d10b7a1accb858942801b5aac74f96c50a8e151400640039d4601c475396ab1d3e5b146fa8015000e041400580111d66036c90e800f00063ac484889770d6616f4aae90a9128501c6b8696c51bea00547558071000e036c061807d23ce208441491a1113602bc7548d0d01623aba057c8291136208447280151d5601c400580111d66001c06d906d21061acc3698ebd1d761d5c977896108c63abca6a87d70e690056038800b016e5aac74f800701b6030cb628df500fa040cadd8eb71d7a14fc00a8eb91d4e3ab4923883880e3002c05b96ab1d3e001c06d96c51bea0e1c03891471d4d01c61c380111d6602dcb558e9f000e036cb628df52d623a9400a8eb7274a040c75191e702ee45cc12a8821272a226c42481610b7a488475d80711d7a020636f93b480e3001c00a8eb702063aac9d28ea300223acc3ab854d12c23ae4b878eae802b0044759853f0a823ae475e86df26f50046b558e9f000e5b1429e854b0a923adc9d2800d9d7a02bc75c400bad563a7c04080cd0102096441088d323425aac74f81f71d7207bc750800d00e23a9c00580111d5600940ac83a5075a056c75980151d4a4e0c754825305d9005600393a5017e02f4b628df5004a34f400a8eb10a12125426f85bd2d5e25d475e415b800e5aac74f81f71d7207bc7508d3d26f64be442e4159800e020412c882123425aac74f81ef1d4200340388ea70016004475580db01865b146fa802500fa056475480b12e1905669e1822d26e902c612082d0810300340388ea70016004475596ab1d3e001c06d96c51bea019c8ac80390006010401f915f1d623a941c3808080175aac74f800701b6030cb628df5004a01f469e808b011a0224058800100163aa475a8ea1243a094c1fb93c310424dcc84088490c12056cb51847324ed01c600696ab1d3e001c06d80c32d8a37d4012807d047a3a9411f824b1042209c8d0915110de0a041c38ead00e23aac1688ea902b2118c23b8ea303d25a548ad81b5011213820acd6c51bea01f411e8ea5047e001c06d80c3001a092c410915105020e1c8d080711d560b4475492392d563a7c0ac9375293a07bc750423d800e036c0388eab047a118c412824b800e036cb628df5243a0964000824a847b01c4755800d2d563a7c00380c32d8a37d403e8159049607bc0fb81e91d423ae475193a504b220848a8823d1d665b0c75e8e4d0fd60e1c22e91372dc508f600396ab1d3e07a475193a503ee3ae40f78ea1001a031405f80bd2d8a37d40128d3d25f20a1c11e8eb12dda1d843ac851d2de108f6030849f006e08f412792390bbe1acc92e4287800e5aac74f81e91d464e940fb8eb92d8a37d42848e191d61096600396ab1d3e07a475193a503ee3ae406d96c51bea557c8f58eb12db23864759424b80e23aacb558e9f000e036c06296c51bea019c490918122b23cd4410919d000a16f48f5923909b61acc27b8eb282b35aac74f800701b65b146fa808b011202c47548ea1108a451a038c00d2d563a7c00380db2d8a37d407f8ea303d2451c756838708ea004404580892d950046b558e9f000e03fc75181e902063adc06d80c52d8a37d4033892122b22084001804123d6235c7588503224d0036b558e9f000e036cb628df51d5e07d40ac9735000e036cb628df52d563a7c75781f502b20044b558e9f1d5e07d4b628df500ce001c06d800d124220840078eb100e200e401f8ea50103092c00380c3017e02f4b628df5004a0a6435980372a32127c75a82a11d66475475d4071ad563a7c75781f52d8a37d4033800701b600348ac400fad8a37d40208070801b3abcb558e9f000200340078ea500e220848a8953b2d623a9a038c00701b65b1490e8df4801f023475a800b2d563a7c757800700e23a8c0078ea70716267c440915121522084a2796e50b7a5b32007c0071d5e00440388ea3274a5b146fa808b1d52003c00080db20da1acc75682ab1d761d84286807b104220a446988e5113624bc95b833d0e0e3af439d8ff1134501c6b628df501123a840468eb500160004b558e9f03ea001c06d802500fa119496b91e7036a208441381ab030222e4424886f07c63ae44a1821d0c6610c2008d6ab1d3e3abc0fa800701b602fcb628df5004a0e1c0088ea700e2022c046800b1d523ad412980811d6256540bb8ea483331a144b8417782b645148f3408180e2002c00083872d563a7c0fa800701b65b146fa80811d56040c75b850927ba01ea040c07101123a8400583872d563a7c0fa80072d8a37d4012807d01024e94751846502b6471c42881b5117a0e82040c3872d563a7c4fe96c51bea2084b0d4071870e5aac74f81f5000e036cb628df500ce24848c0882110d2) (ReplayFast.packedGroup 6 0x29dc5544bb7823a5cb25b0c5db0c29048609081b0967f17ac850938b0f021c5259cc7950f1e2eda59bc0d501ae032c9e594e508ad25760f3895c90f7040443d4a6d841a4e223edc7990fb529a6280967894331e2450c4a15881e5802507c4111e65269e3bf89a68b8b14042e249fd8a4e5c82477c77311dd2116081884493f314f49d349f787ae598a4fac0c72c2d278e1e295f893bf1a7caf7425184a2568a4e7c03b2bc124c63d88930939b153c9a849c7836e5622039c0732b1911061e38440804700bc01145e38ff2178a101c61b265106ce10181b2937b03dc97e49b9841e3d924d8c541296d249e3c9892681a31e4406849a78b4a5202011c01b0045269630e94f89347197c8fe49a186ce4b8a4cfc61d224526762a891bc932b4efca8b49758e2a1c6c2af8e1a92e35a64165496381e64bf226ec0f309b90b4630682d092bb037c9f0495b83de575a4acd165233a5b7c902495185ca576249ec40b082e547a49cc05b126f1284265493381c22852497c205272d24b63bd8dfc8fb307e43ec940e91e7269c81548ef8ef21e0421848eda95e23ae8df90fc8d27085434948e58c66524a45ec8ab072122ee31992f526c243ea3a8c75124e522e61e285de912f253445895c68bbf1fec2ef4895842a50ca447c58d280a1804442c1272961220e1498f0e90fb08aca1c487b8aaa02ba43cc131037d216e2b9906890b333ec0c98ab2909f021c03380dd203121162aa8586907f21f48ce882f112e2064390887a907730bc0988a6c9073299c38f8a68906b209406c865f2915209632e87451f7d2036a9a852101b2201e32d95108fcb1cfc97647658e361c5439dc3270e991ce604591a28e6b5994961437586a60dd2389c2c30e0f0ca414c42f7848a0bda2efc5df0fe11c1621e85df27391b7611983988743106c1d04047808e130c41a809a8da31a5c3b294150e2d1a2686d896312d2227c45888c9216a52bc93095248cd7502c87e464f81621b9227cc423236501d6426871a803301d43e480190c9e19ac3688411065a08343f586890ac21b742f7892b252e13e48d746dd88221fac106832d298e068c23084f9878a0e6203ac32d041a1fac33586890da201d423081a309f231ea364d4b518ca12f464240758fd619ac36884110ac201d405b88010fa90e661a5849080eb0cb410687eb0cd61a24368841103c6045421b951b0032193c04887b500ea49f496d943f074a0e64498952300a201741644075865a08343f5866b0d121b4420881e3022a10dca8d860d13620064327809124fa4b6c36586c906ce01d40a280370daf131c258407582a216e49d74019865a08343f5866b0d121b4403a86d70dde106c39580188daf4d6c93e4075a4fa01d403987eb041a0cb42b086d70cde068c23087b32bb91b5e03a80730f62577200cc019139a116c4e746d1865a08343f5866b0d1211740d18c7b0ac248b2363c1e904351a260ef95d3137919ae30e862118f5193e3f5820d065a158494c939701224a7cae994070c3a469231fc7ff081a53222f1c7ab0ca617863a487ec8bbf1fec245848927721fba2eed11312c622c4484911c8bb706ac0d882070c1d168604b82e51da5165e01d8045008e392a2c0d2c309e115f659f84c1966a130459b451d8e12459a27cc801288d139e3d587f089cb494c3f844e38a8a4e7a270c1df00ae0772252d2252b151276046941c88ef019c43c411982321682238c115035910ce02b90d487870f0c8834431a58613d2212cb3916c1002e00589f5084a1c0437d8d0a884b27d42128d10885f193ca88442593ea533a1f6c2db08120c021e0d5e523190efe2cb859b2a850ef68a790eb1fa90eee209950107050ed6206934687471034acb805d07790c6e1d1831b19d50e8616783e686370e8418d43b1882e07721d1c79306360e8c9038cd707431c7c1d043af86ba0f0488d43a387460c6e3c7831b19f50eb6209826f077d0eae87c83fa87471e4c3c8873f19da17bc66c43a197ee33ba1cfc0950ab24eda1cdcc950e4a33ca1bec62d19bd0cf63148ce886471c8438f8c9286371c7c67b42ed99de336c67d42d58e3e3392168c20729550a563bd8783076d0a26400841126710a1e3ff94a124020a9c2444259905a208444989372bc215bc19c42558ba2157405b4253826244542da424b8f16554a11ec5230e2902e620580b882ef03ac899415babb646a4169885b032d056631193bc820b1c7c5dc40cd8152076205cd3370172536205fcd010e3e341a05cc3fd27a902de106866c816b0b6c38d40b18f021de41da40af865a4eea03ec0eb0da101c60de9170804b04241c58882802b0e2c4a3884f2bc50046208848c801f1f2c7e1400d840a54ba005c9b918f2271c63e40078e9a156c38d40038006003475380071d5e0c2cb9a4007801a3a9cb9b800f070e003475396c51bea0eac00180071d560414186830700163af47548eb3093a41b4b9586ef0dba51f475a400f801a3a9cb558e9f2d8a37d41d58003000e036c012807d00223aac082830d060e0c2c0058ebd1d523abc759849d04a614148f5800f104249247504011801a3a9c00196ab1d3e001c0088ea92e5e469a008c0111d5e003475396ab1d3e5b146fa83ab000e036c012807d04a6003c75092812415004600381031d6e003475396ab1d3e5b146fa8003017202d406d9281243a))) (q (ReplayFast.packedGroup 6 0x2a3c33c891b113e22c48d8955707d52a3e3af8c648c07085446188c710c2242448f930f0c0619e40718a8e972f55cc2344b1394ee29d452ec703185d29563da87f0949f17ac5274a17942e1fc2527c409082e104c52c8409082e1edc209871f17d920e658985ab081e102420984171072293c2f787cd14aa04c452e8b1c94ab16ac0318409082e1edc2098a551456448483b86af17d92c4e204841710722c4c2f58a529627103c2048413082e20e452785ef0f9a17ac5f58a5d842a0e1c83a93a91fe2255420d8a5d123e57c43d690fb0c4e1392527ca4f162a04c42f58bce9073104c2078b9717362c4c390883902622c9a41cc417081e20e2589cb9b081e2e5c2f58b129737018c2078417172e104c5cd8bd714c628b42c69077221a1aa45334bd782622cba5cdc40f172e17ac6154b9786b21e542de82e1083a41d49d493e7129a252cab088b1114e212c837839123122e46187824505a52e3e5ac862d16ad2d0e2ad8524948731a453c8b43148631b25c3c32d08b92dd623491bf23752dce390871f19492256167889482ab00cc010815496df2d4c5aacbe50e4a2ffa5a9c71f0e422f8259ac725183d2cc660d8b238e423112590cc2b16271c8460a4a43832604c452145dd83261772588c295065224b252ecb2514ba04c45f94b0b80c2484a583c26b04e200da582c0eb066e226410e4ab5a17e5a22547c5370a76478252dc6c50cd1293623488c3118a227c4a7932c947f50140c988f511fa464c4aa932b07d1225e7c98bce912b0cbc17e483b883a571a344cc190976303a324c215295d094e38f8b50819f12fc129406380c6225420b86490c4e17ac63e8413081e17c46518c9b1506321c6108b5318ba12fc66c90fa80c71f4c204841718f6225432d86490c4e1a2441d87b50bd631f42cf95470826103c52683cb019e54f41a7967b2386131c65588970f7a504c4a68127113e0dc412f852329ca020c0c7806301e628fa44bc7b7169a2cd43808896949b103c204859f0fa6551c34487b5082e20ec44a8c7b0ba20f2c14980cf07660ee4a8392990f021bb244bcb27162e2d546b28b52912b225c34487b5082e10243e9935725ba22541d98293286d292e7fe8c00912f1a2420b84090bd631f42098896916f2dbc51c82151659225e1e68897194629fc641910f1699225e38f86c916a232145f2825315012256344841708121f4c9ab92dd10761ed42078fed040a0ca4b3d91769077167c3e987d10f9a19649288df519f51a26204840f0fa61f3434486591bf2318a344c5eb18fa105c2098409081e0b8452d883b112a1a2420e8423149a2ec45cd8253097e31c2344c5ef160e20ec170840f0812104c20b8c7d0bd6296c3448897116e2ea458285f1198122de20b85eb10762c1c344889705c2103c204841318fa296c10a8a450be22c145474897998608545484689960e225441d82e1081e1024209841718fa17ac52d85fb0b7a1a242f88897026208547c98d08912f0d4c55a8a4d1f264f9c83a9261112d1a26583889510760b8420784090826105c63e85eb14b6167c2fd85bd0fa62c2c10a8217042222dcab781910c22189c34485f1223e292a45bc2e1081e1024209841718fa17ac52d889506a620ec2de88b3129e22dc2f890fd149522de45888c3116e25a445988ab219e4d048618fd506e6119ca8b83170ea637f2585c3530bf616f458586890c4e07b49ab81912aee22cc45b90cf115625a41b993411faa15344ca4b0b948e04c47c985f117792c1e170840f0812104c20b8c7d0bd6296c44a83531076167c2fd85bd0fa611a446188c7113e22c448f83732ade0644a8e86110c4e19dc5838131154a1a245234b0799861a245d4489590760b8420784090826105c63e85eb14b622545898a290bde2c2c10a85f111da2c4251fc59f1df208ec32d8610912b20ec170840f0812104c20b8c7d0bd6296c20e889527522c1452082150bde2dd244ac413112a17c45c3489590760b8420784090826105c63e85eb14b60d643e985f10bde2dcc51f8215112a189c9ab81912af6549241dc40f082620ec58385f116612c1e2098c7d081e20ec5838b3305c2102420b85eb14b62c163cd842b0fa6447c3de8627129a4d5c458956c9487434443c483b85c2103c2048413082e31f42f58a5b06a617c441d8c51172e30b45eb8a430c4e3802521c40f0bd6105c2098c2d172e0d4c3e99357032244a4ae3483b881e0b842048413082e31f42f58a5b0fa6167c41d8a43221e2e4241dc7950f7a3c644a6894b107622c483d842b2352315487a4a5b94b62f3c58a8a4f026217c47c98ad294b717bc52d8b2514562c745828427042a4ea42f88b2294b717c45908a5b0262294252dcf9317fa296c6044b2196422e2252dcb8f06a21e6c7b5941314b52e3e5c48f93171d2c865f98bf114a63fd45f54a5997de29640988b208d1310741ac86891cad380688090f49bfb45f44284df98f5a1fc410284e49bef0c541888fd89beb1c343074d41836e52ba69ec423223d33ee2cf865918c61eb43f89071040a59ea676c6590f5a31eca1b4c2994ce04c46144cd9a1de55aa66bcaa916f2331c8878d1098fb1c9439085eb0826105c2048aa917fe2de46638c730976094a63dc5d525ba4d5a63cd10f155931c6b4d969c98ab064499d4c01884655ba5f6cb1f17da295c8878c00985f) (q (ReplayFast.packedGroup 6 0x247c0e283550cf614dc43b4139842a2934185840905c21efc806894d12aa218448f81bf038a43ec33d81f1008a038429f875f0a6e26ac8f0413596a62ffa097c07f0bde018c2098409081e1f340978135163a2c5458d81390bd62c6209cc215280a4cbc87d934b11fe189c59288c90f5a285a09ac5ef00c6104c03f813516ce17ac5ac813911ea501209cc41300c617bc03f812f026a17ac5b38b590326241c9858139129a21840e18531169504e659e87be826b17ac09780630826103c09c8b2b042a01fc5ab88ed265e2db433d87ad026a0faa09cc12f0bde018c209840f00fe1f340c98139042a057c2f58b29280a437c87b415f842a189c3168b330f5a1fc420d8a3f02bd04e688b886310ce219447c8923118e501409c815f8bd62ca209cc4690836107409c85eb161229542ca41398c4e43ea09ac75b16d504be0318417082628d42f78a37081228ac2078a2d0b7a0b840978a29083a0d6483a93a927ce25344aa8957042e22c448f88c920de571c233830712b6266c428862b113619d42b58338825f018c20b8413146a17bc51b84091456103c51687b5026a28bc09c812f12aa247c9a583eb148104e620b84130e0228e209ac413082e28bc20b8413026a17ac5194135882e104c2f7840f0796018c51a8409145601fca0288f511fa464c4aa911914760a4c45b911b0e020d3c8dd83a1148104be20b841323762904209841722321ee451d8769147a15cc33d891b11620e82094c1ff2be101fe1f3816d0bde104c09487b500c6105c52788390b7a102420783cb024204bc1078189026a070413281931e8a38b40d7810902be00f4431884b215223e489f8827027201fc28584d684cb2cec3808b6883831efc4a68861035e064c59585dd16cd06be7a28e2d038204240af803d01ba483a09ac129082617bc1f387b500c6105c527840f145a28bc51b8a350c06290416983ea825f102420b806307ce0f2c090816d0252104c2f588390b7a04bc09a8a33145e28d42c68645147104d61708ec5036e0bcc17c8f451ef23dd4084815f00920904132412f87ce05b409383cb031e102420b80630242104c2f58129081e293c41c85bd05c23d2c7b7810902be212c89f8875026a106c0d781931d8a2cac5ab8b3b05f2512c097870104d23e420d7c1290826103c20b8a2d145e0b4ca2541359e9604247b781271f420ecc1f2829f1f323e4417980492b4a04d2090c121035e081499f45dd91da0fac5b6459596be108c5c785dc87cf104c0948839161a1c7c58741298252018c20b840f07ce16ac0988c2914c616343228a5e87cf17ac20781291641099e2118b7484232a343908a7a8253293c1a98063082e165409481310256099c42f842311da34f487e86371496180c1088217129a255c044819712fe22c4464915507ce57b48e4485f94f22a742c68aad0c8b1c048c2921e84cf105c094813100c6099c54c871f1535099e0948131026604ac2f58a4f06a620e42c686450f7e3db44a688b111ee388c26b86af10be12dc133889510e7105c52483a18f9a1cfca3083a12c05099e3df894d082e0b843c8894104862604402887304cd225620b8aa690bf105c20989ca8c8b17ac1698417082629dc4e542d3882e2972094c5950bd6293c031841702522a14538860315220b4c3818a8c8c0718b469e42d38b2a1efc4ab88c912aa247c4a688b1149e0d4c7b68049082e17ac41c8129148a29c41708603083655bc1f384670216090418381371086468416946038f6a105c3e6912515190fae3df8955123e1f34a2595810ced04a62ca80630bd6293c41c87cd042a23b40948ba71976317c3da83eb0f7e512c4aa841b123e51721f5c703196d04a65278595042a23b4094812d00c6105c2f5883908261f341708193172e106c20f84210c8a0fac5cc89bf1376290c3da87f10c4e180c42f846f151e4c3a1f5c21503262e5c20f87010e060fac8d888a3113e219448f88c3261e53f423780e122dd0fae10a8193172e107c20d88ed06a61f3444a87bd0f1a0fac48d86770c4e1fc466943eb916247d41f54895842a0d4c4a6895512ae2184458891f11924c3c1f594fd08de090443b4645842a0d4c3df8f6d129a255c12f88611162232498783eb08de025c44a45958bd6293c2f78063082e16543228cb503262a1a322c5ef0bd6105c6308063149e0d4c0988a970c8a1efc4a688f709ae3db43578a9e8c8b1c0454f45958bde17ac20b8063149e20e42de87cd1496191420d85950262291c54b8aa50f6a16343f886270c02242c4a78b130f7d165652785bd00c617bc09385eb082e3184322841f0836292c41c84090f9a2a1c5d48cc3025a04a43da95f128c206bc2ca820f08ca05b41e594f72cae3dea322ca4b05c24654ab78b97116622d4458894f10ca243446187bf0f7a119c3558767063603ac300860503da15143228911123220bc4388e6304364c7c65e459585c2018c2f78417196a27a44f58a8703261f343f8862710be0d4c0e08097173611bc461889f116224242ca4b9b8f9a1fc431384170bde2a1c0318cb503262e6c98b88b3116a253c48686010ece1eec39f875d0df6340a5cdc32f059e0bf412f91b1113a229448389570c021d9c3dd875d197d217e1a9886310be433c48391930b2b46c430083eb0b2a0904a2f4a8f865e189c20b8a7100c6317c0c98353012e) (ReplayFast.packedGroup 6 0x1b641aa86db0ab2156c7df4355894e00a428f87cb07ba168c370848906aa432c38b46e1a762424c38b45a38f960f74aa483550b460a6c15995dc8dbb0f741f58e5d0f061e043be90e50f120c9a36dd54d0bbd1b661ee86dc851b0a3474b905920bd196e150964a8b471f2c06b832106a90c9e38a871b064e5742154c0d710cd0a364f98a691d1d059e5f08729158d04961e983ea80df0d8472e4051824a059c278908b0aba01443c487870f92262c43e85f880a3059c278855d211601bc041828d024a023c01b82a90db21b8415680510db6168c4c5818910ba17e43e395410f960ec22d1c98b045650e431081a58f9a07720b3c6df25da020c14684ef024a023c03780850522036401b85250b46196ca88898a824b0a3414882a5010a020c36c86e10dbe0a7c037889709e251a406c812510e61c5a092c06f006e059c7aa81a5030a049244ec0911e2904963ba87770249225e2ab88948afb15f45ad84bb1699225636f86d90e2921763c4885c910f150489848798f921f4424844ad8aae12b485048758a8215342a3906290cb127c432887529a213cc06b82990bd648ea43bc2e31d9121d602a9611093e01bc266887501960a3442ed073167e217243ac49f099a17ac27848739c560024181486788ae3efc230486580aa0a2cb08849f052651b41b494d113fe17ac9464863811245d242fc0ed227121663c98b38907341cc2dd46798cf2199a3b4c7f92ab11d9e3c286898b4e169401b46798cde1fe43f7433b88ca0cea31bc0b50ab64c6a315c32f2cfd181667f8ce30c66344a301c465110d1806a7f8e9a8bd31a9c16c87168bbb17740f781e903ea3dc22eec5dd03ce07c47a645dd9e8e3d0a2d9d06d0e2d1656340857e884301ec4e7803d0005100e20482db05fd0fae209942487570eac20143e9812638721f3c03f1de50f9610283f52cf50e860738067061a152c8ac43558fa6123c2488233015d0c6e9628d008623502c3dc42f9a0ea41f47ea405180de0144afd42f382760762169d03f2b263fa2134c0952cea551a132cb0116061bc457e425d81961484309861525321dfc38e425983b2078c30e951a842700f4072921c84234b747c041c581160c1c8c041af8206161a0b0c77d0f021b920afc15f19461ca457e415f8e4e2b92097c7270e4a5682094c25f2361048616c86a704b9033e3d7864d1405018e2299558801317c420b800900c62ac400485f1082e018c3908a8280c717bc00480630be2033c132840902422ff40af8cf103261f342d581312aaa071444e88a3177a241c8c988650f6a06ba090c0630be200241088129019e085400485f108120b840c9812111ee246c5ec867b0ae63012090c12104ca04c4a02412984ca048409880cf042a002403185f1081221e443190cf11f25014aaa8bf88243033c10a800900c617c420485eb19722fc40c98409082e018c00485f1081e033c5f8812f079604840b6838704ca17bc2de87cd05c2596c5cb8f6f1e8a3354210841f025208ec07c80f30202058406d83471c5a3b047c088491ef600ec12c412f825e2eba108ccf50e3e33e2067c265001217bc03184170812103c0678bd3186a299462085e9184e5554098858d114623f434485b2819f018c207841704ca002420482111872298c5e885e9184a30dc0678c0c842300242078211189a103c00482110e423082108c2110bd2103c590421184ca002420b8413081e0b8410885f115a6064c53542118be216342d58ad314d626d46168211280a55bc98b88f511fe0c444838867114a180443c83750c5618bc10982410e7109962f880090826581a108c8b311f250120e2d0e721d220ea0d7d56f18023c1420d8d0919e25104a38415f8bd63302082c105177504be20e88af107501fe555871f156100260af81af025e002403f89910e061c042078c4482bf06bc097800906a601fc2f78063082e1f3485a889d120e464c0e2821102be3ec488887670f1a1e4418d819307d24c5c300860508360b3c31385150fe24a54682415f835e1bec38187cd082e018c03f812f0012071410890b5114a255c44e9193120e0d4c2f78f1921fa1d9c3c6831b03260fa4300841b0c4e1fc40af8d04842342d444f88c3114a255c451891f10ca43f478290ed1e321efc87d841b0f1a1c0c31387f110b10716097807f001242d44528957113a464c8d681af06a6105c2f590fd1f261efc88c8a910e0221cc54541af8bd606ba0e1c71f073506be097807f0012070c85a88a310ca06bc031841704224a9c0e2421180fe04bc20b8f93042107163e68f93216a227c46188a3123e2a1410a90ed0c923d2420d8cbb0f5a1fc431386790ebe32da0e1c40f18221c7c60941c18e3e2cd20dfc16d07964d0a0d7c5ef18de17bc207871f187e1c7c097800900fe17bc85a88a512ae43fc681812f00fe002485a889d23261c7c2f78063082e2a840af819319dd057e1a9957718022eec1d08d06801310242f7800902732fec3908bde801304e42f5807f025e105c2048f930012294a09cc5eb081204bc03f840f112d002610a800908de3f5c4618769290d002610a8a4d083610243e681390eba002478483770f1a1e3c451891f21f6189c3f88c0680131d7410a8a4d06161aac0af87bd0ed20dcc4518865123e06fc0e2931121f619ec0f8853f0a6e24cc004887682bf25344aa8861113e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b7a5e7c72916a12bae3918aea977b188440090cc975f030c8ed4ba982d20eca5c3c205170d2e9e3148d04973718cc87d423b818a035411d4b998f5e115432a87f08cd743f44ab88c9129a22c4211866b2a52472257fcaff0e5232925cbcae90e52320a5c7cacf16db1ca460d4b6b8c321f525b4c01d01512d9e208924a86370c6c6754b5f89c202a4ae948078b3e201a12dc25b0e312d6e5b081150c292be63bf860e952f0304a4c4a758f1216643c24453831605e41dc444b88a603620a9c449089603620a1c1530285288e33682070c2927c637386e50aba556a4f5ca5f028a063a4c9c78f0c5a431a475c35304be46d245cc20d01b10efe1df88838e0226fa0d8c11503611ece9fb85611c111a5e3938a22877f0efc2f786968287050c01b416586d205923b7d1b126da47223a5c7b700151a5e5af8ce3077e31cc83c894d11ee17cc66394831941193e32585210c1d0efe1df8b5a88ff113444b43bf91d638e43db800b16be2de447589c908fe104445c8d130f1e2de44f58bff06a610444e488b91a260f1414987b30dde08a44f88c7319c6193c663862302920efc0ee81e32bce064402d89390d2e33cc0d991b911051a5e4e486ef0342080c4c18e192a65193e2c58f6312ce1dbc3ed869721e511fe5af88eb188a0a4c4e486ef079611fc67189f129ee446c11381611c06157c057447f87960a4c3d989c90dde41e423f894d12ae344c44f88c913262ffc8d8825f058a0b24197808508ce106c8db83b302c205a43a5874901b111fe3d9863308fe447c395841b0c9d27c614987b313921bbc0b68a97028a020c0c748eb91d62d6a4f5c437078a3832475c9f1155227ac3db800b0796383420d8437089a311468988eb21d927c64f586f713e210dc1e2936b1c1a1c8c16d8af893e31c0c3db8a7518211d3e3ad874f13e127ae3db86ef00162d6c4f58b5f8e0626fa4f5c7b30d3e0a4c372872b2a6627ac5ff8d1316b241fc671841b084631142ec888296b731bc3818cfe96b318cc23f4b578c66162259ec72314412cee67f872315e52ce65548cc7221e2de2563c72315f12a6656389de8233046409e8a98966f049caf34b3587ba2c92599c75d0e9e4dfa486c237121910ae215907b232643d431395c703222612595c61f28790046400823100212ca60989110964b2004a0c47418e821d0c06c4b1d8e82519c2ab92ec945728ac9764839ab7e20e258dc3dd24d92c6652082fc86ab1eac1aa4029829a00a2589c32f103d29d66398a75162631bc3ae875b0d252c5620d862716052c4e63a8c73182229d463787bf042a3cc2587c33f068e0362584c73f0e152c1e061909692d71fcc0ff896a96071eac39f87f4960317cc11d46618cc20362572cae515fb2bf429585271db52bf680f85351dbd2b9677090330a5e408256bc98914d517863d686610bc12b4e84095d28ed3114c3b44ac79c5657fa558c00f09ca00343f84aab8412179254dd6650b010efe3bf83be845f2a6c11780d901ee4ba2553c20527ad29ee1a58a7a878319341e04839a94e20e21f4d4a707d12276a53889c8db7529c36d4767a94e1d9a344d4a70d110d56a538354954b529c583425da94e097254ed4a7166d25d6a538974901b529c406487ba94e21ea497d4a7125d20d6a5388348bbf529c2ef4075a94e01d21ddd4a707750e7ea53839e8233529c08c4a9ba94e51324c1d4a713052a66a5394c2952f529cad34a91a94e5bd2547d4a722d52a2ea539594821b529c08640afa94e02ba543d4a72cc12a16a5394ee9507529c9204a7ba94e48aa53cd4a7291529c6a53947e8683529c1a04a6ba94e5532534d4a72a9d2996a53959e94c7529c9dc4a5fa94e3f4a52ed4a72a3110e6a53843894ab529ca804a53a94e5392527d4a71de12936a5394c09497529c9e54a47a94e50d241bd4a7106d2916a5393969487529c7444a41a94e4c02117d4a7045d28fea5392f6947b529c94c4a3ba94e4a6a06cd4a701b100dea538036946f529c8394651889a194251ac21514110d7e1af83d726b928ce426931a945f0854a518a2f1239274639289d0945f1e4c9864a2d8b161e7434c93f0945742843764a29a64e25fa50bcf411df927fe96a861291731ebc45c49f38d3e5522419c83315ae31ca45cd4a7088622e24f5c29313bd27a650886870fc9274638f8c5a9397416c82a85fd1f1126fe4df8c5b0e3e31624dfc7210e4a31ca2d1c4090b4526ee16d92bb016926d663394c518e926aea5386892b3a00da4cdc6190c9a1dfc3bc860f0e1a25fa4c9c44d2549263e3c2884da94e21324c0c73f2af925fe32693869283529ca6649238142100a1e0d39d0ee2101471e81a9034e0f02488c73f288924361ee848685e7067c179413fa94e053c09f490b892a130a483c3d3081a200411b848a91f320042089186918f38ec73886731cdd230e3c49358916b162c9f848b38c4a1f52457c61b2691228e0c8883a912f102c4e8487d8a7a137a439c5fb0a49217620e952b20dd02ae055807a8e0b1fe4a4a46e1883a11a2262c71f09891b760f6821a8b77017ca4645a385b64cf41ff87770f020d9410687d50fc64c6a1aac405087a4f3c382402987ba39741da942707d60d8c01494c113261c7c391898e80df2bec3948ca080530ed41ee83eb1cba1e0c01487810efa1034a13806f21ca1b7425085bb0f96) (ReplayFast.packedGroup 6 0x16e41ed405d8afe0f44014805d137e131c38588f280bb509c014857f07a2051c206805d070a0e0413984c7137e295427686a280bb509c0a3878b08c201741bd826d023111860a387b107a21034a1082cd05861e0c14886d30306124424381750ff617941068460920f1ec44c186ec91671d8c2bf48958d8a175a38ec5fd1d251c4e38e871309fe14248234833a28a545a38ed0431cee140c82042a98d3e28620a3c14717d60f440a382a90e3a23e415894f488c3565c8528460828f0aa441987ff028d20ce154871d1002051a38ec0290bf10f4e31184c6828f08a40a383d28e2739e427d8e7a855300a415446b58d9a0b0a229d0a108a5122665e8e4e855310341e882a909120f0a31fc2bf054a380a244c2a9081a0ac41e88b2518e90ed685093b511de1c521c6c38d0d6e1ae4818438d9fc21ad47f542a9871a565c85d836107a210341548c6d0ffe4d6c38942a9955e0e34acb9427217629541b083630f020f44852834b068a0d0ca8f83d505520b246558299137e17e448384892b920a34850889485532abc1c690bb06c60d841e890a505521c2c3c0877d0f06565c2fc8907068a547c400942707a210343c58399137e0f549b395c9064e428435142a9871a0ed40c18345155e0f4485290bb06c2547cacb83630f020aa49ad863f18f60f541edc6a3137d0f5652e871a871b09b41e8840d07aa0f6c592838d0bf1122635283290e0e03643a084eb0a3e1b8c3bd86d6871b1ffca50935b07190f6e1ed834305360d2c1ea826d155e10343c585f92c92200448383d3098e04f41bd8175284e25044df884d08c61224005871d051a42849da87148e3b21348c585832bbe165434595c90aaa147c61b89ab08e21c7463093b107c620cc63e8e8f1c523a4c74e8e350d7e0ff2419c4ff1f7a3e349458eec89132134634877b09120a3485092cd09d61c7421c93b08913160cae489450aaa1b9a229d3b50e390f6e13788330bee0f542bf83d126b623cca68833c87ab0f4420682b3164a17e42068aaf05660f541508453284e2504352826f0ffe0f44244935b164a09b40c183db21e21e0c63d90cb11664d3438d48b3881a1a943c584b10a4622ca65ecfe10a063f9265dc7112cb9001e0038716997332dc84980070d4a428a65bc7170e3202544264cb5851a26fa1eac40d07aa1ffc2484cab87aa50a43be94209937131c3514c619f723e24774928b1d0d0f4e1e9840d18c2122a63ece591ca6395223cc4791f5131ee6378c6709ed31de9da84b098eb17e45f5c3d3081a2faca1481850efa0f6a636c3d3081a2c942fc4c6998d21ba20d7c551035d31a696190a30b0131861c083a7031d000e01e803b0005114e1ae87a908a50e36165870709110aa62fb82a8843b039410e428d871a0a32389c71309112fae20682b9078706141c242a98ffe103436c949118da42642aa916305520acc95990a5070a4d9c5f542a9a9221f043ff840d092212240c190f107860aa25b0c55d25fd23ce63088f30a1a141c73448f39ce61424812433d96c20cf2351c8f318d23b0c73743c9847e0f24b1446a18b8640c219ece73206e140c81742ed867a0bb20a1c7810d421a8c0a1838098df4de49da916298db06bc7b9849085db337c683863d05d90cf666d833d05d931a6a5284fb1cd1319e06b919088f314247d142a9a132161c23c82a898c340dc737850b2041317e3d283d926ed317622680ce98b71ebc4bf4c019802350485a46e1842a1b82594c351165116fe4aa891f12a6238433a85bf0a1d314e3908c52980b15cc56f46638ae6325a330c6630cc12ede27f8e7295832f043918ac0863b0c7414c495181ba25425ccc77d180926ee20489ba942b1ffc50a483f8ff22e621d3c3a7176d044e08995b087930c2441f428787920a1a012c06b004926e631389b8893b01b424e447781ce11da62ac11123812a1e10492ce83e3023c543419583e20652141c23f050520362cf880c8b430cbc2d04c5181d65bfa626c50d2c5d310607391ee987f409481784fb206d30e63c7879529ba1c7c5e14c37a0b6418427f8e9a986b412473e84ff208930b63d88781185a2952602c783180a56ba617c7490db524ce0438932985b13b43764a4d828629341c2494187ae29544a042f384520bca615c2310c4254e408a95d29853052431183b0928329940188940984f1f3417d42f585ea4dba1ccc7ab0bc60e62557c27302960ed2379c6f30dee57aa379caaf0de62aa2612c3bf17821bcc5e24c21881e0d1459a4c138aa615544334c1197562c348878a48981f1e4c3ca8bb2971b0d445c647e3840a1f8a18dd0050635303610582090fe1286e3ca8791177d10568d8914f17150ff60888a1a834f069c20a86130f060ff220ac1a70c29053e1f2820526aa0e0209fc14f04e609b409f414f882a4b041c2814f14a904fe20a813f14aa0e023ecc54d0fb130261a88c0782624822602c64d18092fde5fb94dc980b0f945014bfd8312121a2c7c0f705fd0e362c7838d1cfe141c7454b61aa0a39bc282902a8bbf18645b043998bbe1b6c534839897f71fec58d86d90bc229aa0bbd07512ae232417c854d1fe2532c0f6817697f312ec6504bf398ee1c0c6894bf1a152545a5f6c9830dc92fae0c18187091524062c8890097b30d1c04282cc97af016402e81e297a7297c0f1439d859a0e741634bd18cb2)) (q (ReplayFast.packedGroup 6 0x9be3fd87ab0e7e1f9448887ef0ab2111c333424b973a1c845d641b1997e1c8464041ab8e4a1c7c5f2414f8316552a0a6c447035504fe2bf83da809b013409f83d918be1f343fb8a6506ba0a4cb39919a82971fe439f960312221c1416b814e805700ac4df404d8bba013209ec56f0cc501361af804c80af0a7c1d9404d87ae015c02683ad00dd01fe27489b480a70a2c147805280af0f5c014805700de0eb4209935d07d601fc32c87830f5a33b43e5840d0fe2139459e84f3075d01fe037841307ae09bc02b95ab027e17b43fb86250495015e1b1813d029a052c1eb8383075a4d741b093eb006e015c2fb83d080af015c47e836280af0d8c1eb838326ba2e640d8836104de0eb40a68057098e1c2c03f898b06390e0e1c189bf07ae17dc2bf8c6f06c6053426381850d450e0e02b815e80ff26fc274800b0e163ba403f8f890372060c7dc437f8ab61fb21bcc5730ade29f21b1c3d707d601ba0a7c65508ad04fe02b82de813f546c84082070fe5015e037841304de027c1bf8783075a29941d187e50f561cfc4c093eb00ae277c5088b1d13d204fc85e8347242a197c5819445029e24fa02bc06f013e0fac209826f06fe0eb453283a30d3e1eac39f93eb00ae0a9c1b18a2a80af01bc13783ad07464fac53289bf0826027c1bf83eb0e7e1f9434f87ab060658f449c805714aa129c37682ad0d45027e03783ad14ca0e8c3f2873f2c061eac9f5826f095a277c5088b1d13d2129c04f82a31431027e39f85e90d3e1eac3c5809f06f2015c3b3409f8e7e580c209838307761e0c04f80730cbe2c0ca22883d127f1f2c30844ad8fca1a7c3d5873f055628ac7cf84ed0d0e12b449f86590f962c0c41e8610967b148c59e43a380de104c13783d706fe0d841f583ad0f6e0e8a5d8c08d29792e5e32f95109713597c02b83ec96e7135c6424b5b99fe1c9464c4b3d96b6197c3e587f1029e185a59dcae715fd01d601b852300e908f665b8093109a08f401b47918f261e446704a71a7fa29c2592c5610ec92b662b9946e95a32cf455446f797821bdc5df4ac982ce1c7c3938ac8955f0f945814aab8c3633b21acc359083a4f9a217caab0e4610ba555cad10e3e2b3a296c52d07e129c64268a74885f1c9c6224401885e03621fdc3fb08be0fec102840094cb0f5c0264a4d9cfa4114284904a8533035c14c4a1988260c0a4fbcbc30e3e2f224b2cc3512ca39dc282904092cb142c27e8e7892832cec393871f15e9032635380c8926308ec7b946978e3e1a5a47ec14d0bf10326064884c917b05bc0c7404d809a104c03747dd8a16143482147c3834618742d285230c291c4e364837a8d6b035c805413f812a129c09f463f818603143a645e5aa8206240f1404d809a17764fb806e8baf1e6c3ee88bd12c909ce5cb87250e4e2b62026c35f0099049673e904b0a064122026c04d0bee09cc037826f0bae0fac9ae87830efa1e04ad5804d27d6250409283d1898e4d741b087810f060fac13785f1030a0c743e1824b0c4a148c63b8714824b1c242f88185098e0b2409290a121061c521d1c70b030a0c720bfc6b5059905ce38f872519590136014806f04de56ac1f58127137e0e8c26385e50ce24d741b0845904e64fac4a083d1036201344988127137e0e8c26387810f0611641a388fd25da129c28f863f0b061c4a026c2e10e16002c5ec831d1fa23e1482292a102fe05cc0268ee71f6617748fd49318606262c219805d0e2523f62eb84c7197612c431d9083030a0b222ebd65d05f50e8e6388bcb07461c0425f85b511fa255461c87b889d313a42eb8cc88bcb09cc03793eb128209bcad585e491e7328c3908d108d132dcc68945e5a6ba1e04014880304961894291871b0e2a0fac3c184c7096218ec84181851ecd0f464a0868900660f422efd60919a10e8e5d894f10846109c5c4427384e64f1a18ec2cd063a0b22064c09301920e8a2ebc4bb097e328a274c4bd097e321a16fc2df0e421c7c65144ab8e1625c2242c7250e3e2e9223cc4791c75118606980c1069910363d687452971101e8e68cf686bf0d7c03743d18a46177a1e1c1f71f050ebe3be8783041a2aaa1d1c6a5196e428c3a64385aa2a18421c0c52125c10b7e65687251a2109b63e584852ba501be03781478e461c8438f8ae080df01bc392872715c50496a3e84b080a70b7c003402987a200a40a380532b2e0a7c1d7405380a600a40c2812480a700a41c2829f0562014c4c48147081a0ae413683a3080e0e043c08a5512622ff40c490cb09221fec63392670e2d0e8e0c28028870b00a420683c286f72fe46634029805217bc0a3405d859a1b4c161402b8e160cf2014c1470be201741e8802906ba051c3da878b25860e8cacb840d04da0deca36802b08c10dee0a38293075d04667ae901707163f9202ec05d0be2051a02ec3d1028e103402e942706860d2c08c8029070a09b4139837b08c31e2c2eb84ab14c90dee1e8814706f6295427480d90bb2088c0c7438587a21c2c1c240298afe00a423081190e150e16a1082c906c20a6208cd42707a2051c206811909da0e14136827314c90e16a1383d1081a0e14a10814b14a90d8e0a58c2c823304641b14461898e32d21b1c57f07a2050e26383da8233509c02e83d1028e10340a18a1906c60d84526802102320a6c1598a70823310341e8857f070a) (q (ReplayFast.packedGroup 6 0x7c464b81c3183608541ab8c8d0f2641e479e8955123e19ec3af8ca086af0a0c0968b4d14fe443c2f58c8285530aa4141812d0386306c53f81f1192e2e843ca82151fae1d7465042a9850604b40e18c1b14fe07c464b8ba10f2a443c6418215231e585479e841d17c20d841758ae083e301340968283169a07c4141812d077e29fc2f987b9190507c6141812d169a07c4096828314fe2d346528ba105523234791838485531edc1548bcf217225e20f8c1c3025a0a0c60d8a7f06ae2e841df91bb083e07c45f0435786ae04c41c2c5f319050d5e4bc8b3319410aa609885e719050a0e026812d070a1c84141842d03860efc6228aa905521e4c3dd8955123e588c10a94fd137d0aa60968ce28507013415487290e420e141ab842d0c6e04b4607844705061ef44a68957113e22c44648bc117a6439c5ff841d1f2e20ea141cc0f14722a7c5248a9314ae41e47fb8f1921ba41dc20e894b12ae085c02488a7119254b423382831721111e0968c0f0f76255c46484471782588c3708b54888f303c51c8a9f1492295c8c78ff721ba107410b824122da205a216c5f306ad107e4a68957113e22c44648c00870b01342f5835686c7106c0dfc365037d0d5e390812d16710aa60e18b23025b01342478637025904be3d7873f05260d8a096c12d0e3e1c942da8bd315021c7c24787250386307c59e812f0bd62d6c1cd8a2f191d04be097871f0e4a123c1df81ab05522d6c4f08c8f042a1e4c83c85891e7a2534188944b0c4e18d43188861083e2614499912c85531c3432c95ad155e0aa2096c7270e3e16d42478725025e0efc0e191bb070a255c4648447077e46ec4a6889f06ae255c464894b20f622c43c7864918023ec48d88e23135e306409686a90d5e098440885eb182e302c7fd87db0c66164c2df842d0b12202c42f4649979a2f7c10a85eb16ae2f72223c447164d18de1b0806e8b6b17cc247c04d025e0efc5958bd2888f2d2c3248b1683e30d9403783ed2cbe4cf498c881f03e2007410281ad2bca18dc325852115f1104e09883770d5e421a1c2d1bb12ae23244a6889f14c2294451891c9295e3ed48d880eb25a10c7634f8a84829726040a5412f870a01340e187b70e4a0c7437e8c99183e2e945a88a81042a443c6428351025e1aac1b088a1083a2f9a18ec725070a01345e9831d090a1e543dd895711921c7c5ad806f16562a041b090ed083a2f9218ec1c3063a307a1c2c04d0e4a104c37e8b510dfa0e12209c725091e013422384850f2a1eec4a68957113e22c4464841300de16d459e4413882601ba223c04d0e4a111a2dac1c306c2052a247c5f30f6e1c9485c804d088f1c7c242825317ee2a045948c848827070c38f8485183e532c5898aba838701bc1a2840f03861fec58c841306ba0f7436c8b1b0922111c52387490bc2511432e826e882701bc3db83dd0e1616d21bac3bf0ded070e0e186ef00de0f742da41c383861a240e183751632104a0e1c88303850e16ad48ba483872cf48dd894d116228141ba8b190e4a1c7c0378a81081e0d1440f82fb03560b3c98b927b160a06440c9841b078a11040e1848f0b3217ac1c24a05809a094a1bac3dd06ea1bbc03785b5881e0d1485e437597b20dd458c83dd00de588c796840f068a207c04b82fb16de0b3c2da91bb0d1116d64a6895510c222c447b891f24f6106c243820f0cf616d46418a0514fd16d63908533155255ac663437591062f64037834500de2cf4392871f103e46ec6428a8117ca2534098889f11ee16d4357837497b301345e9c25317592f463938725156d2f3e39f9206963330840374a47948e2c625d6cb790e422d32582cb0516792e7607e858297130d2c1a1931501b10c561c58314822701a40894b738f5630ba1ccc7fb07312da69e48bd293d7103c5fd49ab803627aa3ecc3190fb10096024802492b32aac4d5486383de218a472c79911c90976062825c862b0c544ac41f181ea07c25b3c61d141e42bc9f9877110692d7e3bd94e88e0b1cfc3824b3d8e4a1c7c6574401a80e18843278400882746ec4aa891f2c46104c650878f0bd6323477d8c588827588c39085eb0c0a4b64639436185b6597c2098b89003a008445785250f020d8499e4525816a18dc2924b2b8e4a1c7c54087b919092c763c48b2a960b121438f95db16a92c0e16d931b21661d0400342538e4a094a569c30d29ad2b0e146818d187d2aae04880950c251c3630d8aab0cb22f44763870d1f6d2aee5f28b5118022a0253ecc330e42305a532c0d722552956114849083c3188c00e815103c128ae3118b66936b2da44da4a19846218842088b5e93bf063c0b685f88bcb06142f249b5846218846158ad28ecf0f1416195c5031d0a2e3b3828a932b0134312493f96e6325247ec2d705f518963128bcf15751ee609894031dee1ee23b3c7230e422afa331c13127fe55c2312c7210e462ada2f6c72116951776081936889d3473c93a44ad86161194582444b8fa60c0a209d65f00b60fb2206c30f23e90fbe6668cb309b631921f5c0a101460f663a0823c87af05f41f743d190022daa1ddc7250e4e2afa1d7c1f713290eb638f8c1e8747115422543838aaa154c3f943638d3e28aa1b0d0b303590d7eaff8b030e7e20f217ac7470e8a036202cc05905e90d763fd84452ab10c76390871f18350a2e56187291749) (ReplayFast.packedGroup 6 0x3d4434089ef26fa2a5c303860b251205d422692dd2a4e5a8c12882c28d4304047ca86a103da07a47f385d51ea11a8633c8fe10a96040c7ed830d01fa393c07b8ecd0076021c06d91e28cf3040c7ed830d01fa393c07b8ecd0076021c0808f9501b638647f385e58a9a07b48f145d39c9e3f9424485090cd23f7a2e6cd570fa911e60d182db08f116161df895e8aa7105c18182fb01461aa21f4ca4507d219e2271cf17170511e62d18e2487cf1f2c20b80a12c3a5a8a03ac1a900e90cf665487211a290cae0729268864f40f43508f6085130cac836800684db18cc3a78750834f282455c413b8c6647cc3ed4125892e14bc27194bb013503363788b7a811716dc2664079970a013438f8b7c8033022c951400184520f741a589bf0aa6000400c82b3054e0afc23c8f071f2238ec1f38f948033000411483dd1f5a0d2c1ee8229137e154c00080cd00f2006413681250a0a140472041259f76143471f40cd84520f744e48fac80330d0c1a583dd04522bbc20883450ac22bd457c82890dd6122c3e5929728622a0c00c86650f620334aee807980f226aa066c22906962be42b082a502750066a7681a71c56269a000c34306960f741148aef0822000415f82a500f20494066856115ea00645b995dd14f61ec4144877b29da1992066c34306960d141ee8aef0002020c066426d86860d2c1ee8083068a2bbc066c0cd030a08a420885e52a821f2c245826d033e096a136c25907ee1c62066c229030a0332092c185284501e6041834306960f741a2826c80030d2c1a2800100f215744d58ad7280e095203cc3dd069626fc2a986a3068a4f6c51584c680030d2c1ee89bf0aa606d4231813b0a7215742b0812500ce039419381eb043201e4434800112420c644834327824a04ec2ae83dd069626fc2a98a47202d04961ee8e670276157423183dd15de26fc1a585530ac20c9c07681b503d644ec43489af1cea39b40929302864f0f741a585531cdd049618b831913e63944153812482770d0c1a583dd045226fc2a98aef0822122c1a287cb0dd60a24541820709c2082ca7d87ff0bf217342e985bd03ba04ec06389ab0f9206d419e89b5054e16144838af50d860c9c1f18e652835241e81c8e750a0640c22c2c72b120e1c2a2a9c55314760a242c24a3b9476501c5674019935a0062136c55d04da08345c4426d8aba08a420882890dd6122c3e58a83040e09b257cca3d011e006257ad36524fa1baa4d5c22907ba10441a2834b0686157453d820d040e082c24589ab04db02a41364aef84520f742088345069602542ac8a7b041a081c24587cb04da13840544ae18bf61992567c0cb0b092af601b8a5329a511262248abc957758c4037479b883628521c8c79b072253ac87a44f9aaf213e2209c8f7113e104a557cc5318d51da62f1883f0ed2036254dc1091c21000e001921c95271afc2a5947894e701b404685432301298618492e48f033114554821519fd101e5108af3042a2b3a18dc40706363392126c24d009a09da05ad33d0f0202d252aca9b09e1294606180c108ad291e281901494631b2c9da40e181c20712317c53b0a4e45ea1f3cfa901d208fc21a8faf062e0f9c35996f287cf3ea4074806700ee4dec2688fab1f4e14fc0468a4707ce53442ec8f4b146207dc8ab43e7811a3ea429f803f00ee3e8c23c961b0a4e0f9c1cb88210c5e29364658972948f0c5c7d7925508f226fa518c0e923cd28be42488d30b861524b42846c944b32945d084271835101e18d8406943307fc1008f00940b0b5c18047dd949a1f7473d85071ced27ce28685011cf126d67168f810a063dfa4d7c06700da39aa4bec54d0a9640b24b4c7f70a3924fe9bc93b50fd924ce499856d0ade2bd2499cc0515c5249e2aa874c92471f2c9ef46ed928a1bb247ec031003a09da450cfe10a923f9a442c3bf08b50de6539837915411d463a8897c88bb2c4422e48618aaa1d9242fd3792b7213d4254860e9017010403c475f8c6619d49b08f688ebb15b465046a58a4618c42df446b85b64c64235841b12d246ca224caef0262289221bc5e3149d101639f89f286cf0d9498c870d267a11241b38b03068e248a1b3c6a5033e213455280a307d90a1e1b28437080a0a1a090c367024116ee31181510b76579a3a4c4bf16891bc65c186f117011d0e263828c8e530d9498c470d86ca113498c412184d6048237bc65d01b11b86149919a8d5715cc86446a985b216fa0f0c0a303c1111e0d084468c9f12fc25e8c1488ab11545d4445d88ba0a52325d1f923d5192602a84cc8c6f227c458842c808b011406f92908c6b09dc126925e8c632c9438a4357809a0d5a2dfc61d168225621abc88306ad16d63bd864e85db1c7c176437f873e0dfa1e1c7fb068a123a0f9c1f307863d120f9c1ef03e63d7a2c4c0ef01ce39ba223c5e904790d5e1ab82832b060d5c037834504a61c9414184470909123e20883dd14a9111e3df894d11ee1c7c8c7825f0d5e24fc20888fd16cd10b685a88852add0d5e59e91bb129a0a0c208806f068a22c42428253231e097c40f835705f5107e50c89b521010e1634c892686c31cacabe4357859e2c12154c2db2afa1d0c1fd4283809a2f4c392812d04be0a0c37e907717490a0e5e9812d04be463c24241f186a62e320e1c01f2b4504b60268283025a2d3415483bf14fe)))) (q (q (ReplayFast.packedGroup 6 0x3e543408fe7030a393c0728fe109fe010403d81b3104105c602f81d10ce21204b0d91f922f5017e0e88671036a017c76681d3039a3e547bb81e702e23f7c0e38fe501da086c43691992c3609420e3c05f1d9a075c0ef417180be3b340eb81d1038e017c76681d31f2a07347bb81e7036a07443388fe501da086c436919902e20614727848923d905c6128805f1d9a074c7ca81cd1eee079c0e88671036a3f94076821b10de16e458583f280bf07440da86710af63f7c0c28e4f00be3e540b88fe5013a0604244409d81ba273c04e88271fce21bc36e417182e23ddc0e781df83a2071e6cc876282e3017c7ca81851c9e15ec7ef809703a21884338819112ba077c43687cd233245944e7817103a216e434084c91fce05d424f8f511fc204442364171a8723864244405f830a15ec7ef805f036a07440e3822104623ddc2e781711ea1173e348811103de393c06e8067010e3f942e788490852057429e853b0b7a0e5c7f045cf9fca393c06e882d10424e844e78fe3091212849b890a0885307bc42488551242454c9cd830508520e1c1f184571fb915ee2bd80dd04a115ee0e881751ea2061425981b50ce202647278e611fca1a447ca86c710da46644e793b3285915e64e780dd2555027607689cf1046209c417886f2742257404e44c381da192a070c55d05a2081c7f180e10ccd120604c853525423b3223ed0a113fa3f8a198c331137d07460c289bf03a23f7c04c8331285a423c7f241d183a2131a1f9c82701ca479c7e041d18afe3f940e8857f1fca16e47ef83310b5617ac0c28e4f0082586c41188cd1216130c7f08497072f42847f143318a1209460c28e4e83a316e42998fde822f393c0448d9908e612047ee8fdb06160e5a07fca43059503e60718579013503ce0bc8f5081e3150429f8feb14c63f9a023c535008d03862fd8972813b3ddcae78fe2813326fc04c8fe5018a02f46cc809d01c23fa428685071c9e3f7c07d80f101f2015424f92ff1c323f6c7668f9509e616f42ec85cf1fce1d8433981ed1ea201a407f830b061a0c1c7ee8feb1fb21b5496683f3150a03ca07fc0991fca14fc04380db102652cc29585fb0d0e3f8a079c30b1fba1cfc49d40e1813a02647f280c501e610d43658fdf0ba6134407d80f11fc62bf47ed8ecd01c220b446589fc81e7027404c8fe501b6031405e8d991fd615040e88fe706623f7c334849f25fe296c35988950d9e16f42ec8f5100d207dc1288e4f01e63f6c07a80ff1d9a3e5404386730af63c2c2dc805f022e30b423e96891fba06d418c832a8af706f48a4956088fb030406180bd1496294c43340f380d23f9c7f580991fca036c06080c3017a0cbc3ac847d1d9a016c0798a4b14a63e5443384871fba4c244db87d888fb02647f28feb0eb20c347f3854101b6021cb5f945484a302647f2854101b603ec0788fdb1d9a0c34043915d04a10cc60e88fe701323f942a080db0a12393c07d80f101f23f6c7668f950eb214d407086730af5074604c8fe50a82027406d8e192bfa3f7c7f18509011a149c727818901f603c40bd8f951fb63b347a880e1061a01a40f4915c813b02647f280db09123f8407d80f101f201b429e84fb0a023f6c7668f951fbe3fa40438251105e02747f5830d23ae046e0f482e4813b03ec7ed80991fca14f40788ecd04a220b446580550236027433f8fe2813b03ec7ed87111fb2074404e42e582f63d4208dc09902363f92128c05501c2046e29589371fc5038640c809d85723f0204cc0f701fa3b347279275013a3fac07e8e4f02023e5407b8ecd1042232c07080991e1616547f3811b03023f7c2858fe90d9625b426884931fc614bc2a28518830316e424f84c8823750b4083c5b9098d038604e8feb01fa04047ca80f71d9a040c08380991e1603840c08fe302363f9c2e88a310595060608180f71d9a04047ca80fd013a3fac08380991e160384253896d0595046e0808f95013a3fac08380db02063f6c07b8ecd01fa393c04c8f0b104e21bc41080670182058c18583071fba3f6408d8219036a06e47bb81152781046e0818fdb01fa393c07b8ecd066214c42744099904620bc04c410783da07ac0f48fe71fba3d442ea8a6c81c33f84413886f1042212404e8feb01fa393c03381011f2a03dc76681031fb6036c070854311423f8c340811b0b7a17547a8895b02ba3ddc083892b03021fac0da92291fb9046e3408a6d05a23f747bb84652561038641088d32332021c62880e11fba3f6408d85bd14da3f9c0d9ca2f02ea3d4208dd58b0e223f8a04ec0fd1c9e03dc766803b01b609440d9942d00f606cc7f0854b02363f9c0818fdb061a03f4727806701ee3b3404381011f2a036c410809d1242079c7bb41b382363f9c1288fdf02063f6c18680fd1c9e019c07b8ecd007604047ca85d121423f8c2a3852f1e223ddc04e92748237040c7ed830d01fa393c07b8ecd0076021c0808f9501b6179204ec823105e20841288fdf02063f6c18680fd1c9e019c07b8ecd0076021c0808f9501b6181c62889211fba07a47a8811b013a14bc7f1860d08fa06cc0da895107ee3f6204ec09d01360b940da93c31fb1181e2a585471fc2514c7f142518cf23f842a581031fb60c3407e8e4f01ee3b3401d808701b61a848f181011f2a03dc08180fd018236640f681eb03ce07a47f38fdd1eee) (ReplayFast.packedGroup 6 0x372023c5d10aba13c4254937b010e011c04d8e0b013f288c33240478ba2157427884a90042026401d80891c3217e445795e72162199c053818f040e3b3477f804681371f2c08a40898aba4992043c0871d9a038c7ca803b1e1606f40ef8012810f038c7ca80871fbe00ec785809903be3f94076808901aa14e42ab85590ab63f847f3809b1fd613ec0f68673043606d40db898b014e3ddc727801d2c364b9c26181ad1042397c2fd890f0e5a190a044c1df1fca038c7ca80871fbe00ec7858195011216f42e885d51fc23d4429e84fb252642acab0408981fe06546cc809f1c9e262caa084170712027c727954105c2262c0da804f03be3f9429e806d032a038c7ca80ed00763c2c1688f770762022408581e70c3a199c1068fdd1dca3f6438893c51fd63f6c18c87590675027e0ef8fe50a7a021c7ef849500da03cc0ca862701c63e54076803b1e16012c28a961b25ce2084469885513f21e7404f867105a23ddc044810b03ce06dc4a4819711122014835859106a61a7486c409f83be3f940438fdf2c36209c437853d00da06540718f9501da025401d8f0b0132041c06c830503323ddc168860d11b61a0c3378033004212bc17a809f263602a20ccc08903ce06dc195419581c63e540ef8fe501da021c7ef8fe70a7e07b4339809b043606d44c58e4f0a12130c965409b90d2026c07f80871fbe21b48cc961b1c9e45fc7f3818113f103ce0438fdf09f603fa071c09906623f9407180f301ff42847f040f181a63f9472780e900ce026407f8fdd03ea0b2c07888372dfa3f62079c0f30a7a038c07c80871fbe0624727961b104221248cc80e900ce02642368fe70d0a0b441cf8f77060a02240f7918081f300ec785810901e5038e0438fdf01362084b0d8124813716f40438fdf11a621244fc8fe10ba202747f3409788da170c42988dd2525021e01d8f0b12723b3404390a11fc2077c7f2801301c606f40dd8f951eee06247278489084220840bc8f51145e06647f340438be6131a009cfe501c600ec7858043012e393c0098fe3247e4e82009c0971c9e004c7f2803b1e16010c04390a109120eba04bc0131fca038c01d8f0b00aa06247ca817b1ea2011c7f0853d012e3f8c25080f9010e026a07cc0431bf6450204dc0951fca038c33886731fce15641688f77013603862b689be813701a401d8f0b0086026404d8f11032a0c1445c8fdc812f14f407180430a561264471809a808f004c0c48f9502f63d440f48fe500763c2c70c84711fce42843398fe30a560fc2009cfe51fbe398475f8e4f105a232c00984fb1fc211c423e40139fca3f7c75f882d11963984727853500763c2c0218097002616ac0238fe108e203748508aaf1fc606244b98c5714de18a40ec80e11fcd011e75f8831119e14d407c84950989004e75f8831108e038c0218047002604da07cc53d01f111c601d8f0b008617442ec8fe71ea20274084884b105e44fc75f81371fbe16acb0940f98a6a13ec07c43af8a6e15e21cbc49f0bf216dc59f8784813b00ec78585bd0bb259147a84087894216f401d8f0b013a021cafe85d91fce3d440fb95172152209c4e783971c9d027604e81df1fc9027604e8e4f0bd611c204ec0e3075e3f8429e803b1e16010c25085bd00f6208446984df002612047a885d51fce027424d8f94813b00ec78581bd0ce6027224dc5bd09423f841d780e300763c2c021807b0a7a208446984df002603cc240cee32152256c2368f7711b63f9a238c4a10c910ebe250856509120e5e02a849a810f57f47f383970aae428404c86870bf6021cae58fe4810f16f401d8f0b013214fc2ec8f51075e15d4339856d010e3e5476681c925f90fce2ec8f50810f021c01d8f0b013204240fb88d72a2e0c14425889d105e38147ca43978d0e261426343318a9e47c2128cf51043a07a401d8f0b04a23f7c29783f10ce20882128c5bd1ea225dc7f095872acd088604c908f213255a210ec03b1e165584425882f0a623812105d5611ea1077e2a781d78132160a0e9c6710d02086c0f68fe683a300ec1098f0a839b04242e18f3f08d9071e04c8093147a3f9c01d8f0b10f615547ca892f01d607b47bb81b70bfa086cae189c683733d44084846c836700ec785809900e212b476682e127b506062e182e482e314044df40dd898e0372083c03b1e16082c10082071ea23e547bb81b70d8d03767ef86711fca037408381258312393a08ac7a526ed03767ef86711fca3e5406e8e4f020f017c1cb40dda1420b947ef8fe51fc6149c076867100763c2c0f483f11d9a262c0da86c710d6239c4fe405fac3647e4317403b820e060408a81d1030a393c0d98ecd0076037433883311fca1a443408f951fce07b40b88fe30a8a125c29781251eee071c10e805f037223a202fc4631fc6017c28b85fb08e208147ee846508c23f6a0e3c86d0373466493a41258372049208ac1151fc605c608381d10bde428208ac1151fca061472781070a7605c40c0c1811fbd045617081d100be061472781b31d9a00ec08386711b321a4434586810d1e3e547f381ed1dd61d8c99281b900123ddc850908b022a12a42ed41b38132017c9504107830a393c7f081071fca122429e81711fbe16e40b88fdf01d2017c0e8867101324bf42648ecd0942273c7f1882b0a562452083c1b3020e3f7a0d9c1d10d22)) (q (ReplayFast.packedGroup 6 0x27fa083c7f901aa031406b864d0782186411889ff0ab60dfc3f9877108e5004632683c10ff2186408380110216183c08a854f046e552a08ac6190c9a1fe41e081070022042c3079409081e1f543b887f1007625fc41a8a690e220d242c7954a8023041c3fc840f0c9a4fdc1e094091c2e06740088445022a08bc1a0818711f1045630c85b51825042e3bd85a7029a1fc2083c7f90c3256bc3ba90ac80231fe40088383068103fe17a8a3281f32aec1ab40f3830e0f2c55840f189763c32071c38d05a5037e3e8878481bb46bc17f40cd847208941ae85e301b102ce32b89d8815b1d04abe40ab90ce107c3bd8400814f094c5bc409d889a0d941d5409b82622a7a04cc3bf2376255c464900f1109025e01a802104ed0236a6d80cc8113028c17f40878846221202dc61d08f1013e2139392808f1884096403b8c9a25fc1968a028033030c190963e8027016c727804700263e5404c80191fbe00ec2848fe50aa247c201dc0871fce013c01d8f0b00b6393c01e80472e0e0272043c04f0ba2011a027c0871fca013c0eb4087810e3f8c00c8fdf092e016c72780e90a12149c4e886ba809f00647ef805b1c9e011c0438fe30aa215747f28fe70a12586c02f8aaf104218a45264019808e127c02785bd09e24e2ca6880131f2a03e40bc80470aba3f9c02d8e4f0b7a25dc7f280e91fd614e4359803b1e1600f40438fe3011a3d440fb801901123f6c18691e2803307dc02d8e4f01d23fac03380871fc6023401d8f0b1fb20064189919928aa475ca86891711ce1cf439b863d0ade146a044c0470aba3f9c7a881f700b6393c0748feb01aa035c03380131f2a021c7f1808d00763c2c04488212332212442a913915363f741c3847b107a115c7658f768113016c72780e900764e44785404f80763c2c02d8e4f007a011c0278fe501d2022470c8fe7241e0272044c097008e02246cc94d10d9e1b143848396812f013c04b80470be6037204bc5e7098d022602380131f2a02244ce8fe481133fa402d8e4f008e143455783f300b6393c7f4850d00763c2c01e80e900f6208442491990aca272402380131f2a0264a8b895b03ee3ddc7f3855d01e22272023c0131f2a05e402d8f511fc2021c7f1803b1e16393c01e809b008e025cac5404780763c2c0238f510212021c7f18fe10932150c24480891fce11b4241884a8137393c0238f511fc2004c7ca85c31fce026c84d8488813700ec785803d010e3f8c7f084990a86022412b8fe4812f236446e90a9105602aca8b405b802606247ca40479ea2011c7f2804f80264af47ca4047810e3f8c0098f95013214ac2938ecd1fbe016c4b193db09ba06d40ea8f77008e03a4092404783de00ec78581091fc2004c7ca80871fc6011c425916510ae29cc0cb83050bfa3f9c1008a410ac23fac18683131fb60bbc7ec404783de159401d8f0b0212021c7f18fe10a8601b40098f95011a11b47f382010312393c244803d00f6045c2148820802700ec7858099008e07b40278fe5002603b43398ecd012e3f7c97e81b5043621b48b280a71fc2026c0dc40a7809e004c76680971fbe016c24f84ca8137013c7f0809b02f6122204dc0871fc612648cc917f009e3f94076803b1e1621f4059950d1c9d025e02780131d9a011c7f2867301da021c7f1854503da0234293805f1c9e025c28384fb1fd23f840bd82bf1ea23f6c0348ad31fd628c42f8863a812f03b42bb88f110de086c0da898a809f013c053804703da021c7f1803b1e1602b47f0809714e6037c8b2809a81bf013c01d8f0b014e3f7c025804703da021c7f1809714e645fc8cc807b2b1602cc72740ad81324eca04dd42d02f606041054097814e3f7c0438fe3008e151401d8f0b01ca03ac7278fdb02f60afc7a88fe9021213f404b404f8136393c02780990b7a02cc7f0908b060a154401780d9006a021c7f18d9902f602b47bb8251040a3b347ee830b1bee0c647ed9653127a3fac3b18844815b026c7278047009e05ec7a880ad010e3f8c01d8f0b036e17f44e3885510d2074c11040b38302011a04dc077009e16f40538fdf010e26fc285942d1fd2154427b86cb25d9013e056803b1e16029c7ef804b010e3f8c0278f510136393c0598fe1285a1292059c305013215442ec908b09ee2abc017850b255e3fa47ee86cb06323faa04dc2e5009f02cc0438fe3014e3f7c24b803b1e16012c02381ed011a0424ab0880f01be393c10e8ecd009e038c7ed404f809e0ac47e082410135038e0438fe301320c2c183830d1fba3f647f581c70aaa09ea06fd0a9104e0742053c0f31ea200ec785804701c655848b2886d014e037c05686c70ce215fa06fc04701e63d44071803b1e1604240438fe30a8a07b40468d9911ae037c0728ecd1c9e013c72188b281c716f42e180e281e705ec72780e500763c2c0538213104e21bc0e9857e81c725dc7f040a780763c2c0da81bd137a3b32023cfe7010e3f8c046803b1e16011c7f0806d0a8612644df80a71fca004c24480ed09f61404766811b1fbe3fa415f82b902f63f6c7e08f51009204240718fdd135a3fac186875922be09248a687a109b617041ad82430fbe5042071c0871fc602340d9857312c2314444940a781123f9a04dd3c51fb1004e01d8f0b037a004a044c0992b09011e1078099007602242e88e190aba13c425480472e76) (q (ReplayFast.packedGroup 6 0x430c07581ed073d10ce38f8ce688531cfc3d587f50e0a189c45681b088432ae439180a6883f46c456444198ee6592a110c221101d10061108a92819f08840674177844205da1ffc22124d10e8611083a087e7088494743f184421f621f6c22108ed0fa61108c5080fb088403e4025844200921ecc22123c50f5611088868227088408943c1844245321d7c221225d0eae11089b0873f08844e2439784423cd21c6c22128a90e26110915e870b0884a3c438384424f4a1bfc2211db10dd611088d68177088405d436f844220221adc22110090cee110884086630884490432b8442460200bc221002d0c4e11091de861f08848b042ff8442465a177c22122650b9e110915a85cb088489a42d3a04a2edc81742b5a80210ea14cc4170c420044b3b8f3b04a21dcc3f687170ca60fa2146cf73090d09ee35a80b684af130425e8748815b1d04056959b2c05094606180c5149d092676985a105ce3f1211cc23920121d8481c42398eaa1d5c8014235a0ee0a2a03ac2db00ea4cf2118c25f0259088611089e50e4a282a117c2db267a4c64304841b282a1c62110c7210e3e276a064c1a10192067401a83d90d49085e99e82db06da0ffc22880fe83cf0834541401f8e4a1c9c1ab8283043a06d400f8ad5157e2b7cad087950f7625344a588b1114e079c10b86271c2a2b7431485eb15b5085e393801f15aa2afc56f87951266431a0f3c795130e2b2c56290dd2a5a20ec7fb8359048a2e4418781e7042e223439c8c550ace431a00fc283043a188c3c48357082e4224a9881d702b256fc00f8225044226fa112c22512722a2c1f6422585b626ec05a87e30e310886141821d06ae105ca9887890c4642243db82210146054408a9279140a078c52f8521040619744014221850608741ab85eb082e54c40eb81592c42007cadf8a5d109a1c5438d872b059e08845ac8385044a08bc5f190dd174508be10e87890506188c84483570f6e1f94401422598461cfc60e4221982e2f7486e8b9e83af1dfc2ce85990b36075c2928115006d087639289bf0402070414183570e4e1c0432284bf0f7e1dac2c6894d12ae1c7c49288b111921ac412f8ba5192a2b8c02d841722162f92105cb17156e016c5a442018e4a1c7c64241c186ae07020fdc55305ae028432f86f683df17a40f0c4170c3a154c5eb85be8173102c2cc87c3034602e42dd8a4a822f045c45740dd81ba121a0efd1d90605075e01a86a703ad074e04981d283af0b640e941d5961e0c0a02bc2b500ad074e38b8b430e35074617a87f4839f400480a84651f4907366a687d4838f1c843928bc0837713d427b8035053106e667e871f1a0506ce3928c8883332c340988a48832f0a3415e86a2832b1bd44df4181809a029a0a7cc250dfa0dd20a6c5df2c16333a092c6cb24fe458a08dd1b10271045e20586230b324cdc0d185a328b1022620b80888117128c0454115882e0782083c1ef2ba903ce85f83d4819f00fc8f140c98d3e0322055c3bf0f7d01fe4768138807b17b45b8403b873e1f92015ca752b7e007c1b74011802219343fc8910802317dc015954b2b92502408a802b2a96043430c85ef10be01fc2f980ab0c9a1fe43eb85fb00221dec3d787e70c1e56bcb1e937d137e002c3858117031a19c49b484c701b6259461b81f900763cdc8088fbd1dda3a3c0de8d528077152432189132332000c70f81cd1c510046a0481150056552c08680ab002219343fc87f10076036407b803d08ae100c037403d8056552ca0480ab0076036407b864d0ff2266c01e8b99022a043430c909f13fe1c4429180cf05fe0bf43e887850b4e2a92067c64d0ff2427c026801108322dac005870b0796373a01ec99b022a1934a04807f00562d04aa586190bde217c2f985fb01e6033c501816f0ef6183c385963d036a04343eb8671022e063417a80db098e26fc0058965186e07e408d8641142e18047ab803d25ae041a08dc9131232466443880030436391208bc18f01fa0bd2079c1150c9a502403f802b1152552c08685ef015600443fc87e7065a036411780fd01ee1f4438580f305962a1c0c740ab8c9a18642a78555145101fe015954b022a15542fb804d022e0454055802b2a9610cc30c864d002257a43fc85f326d22ad450095c9020604b44ff87110e16002c03f82fd1bbe5a4a08bc1150e8e00acaa58619030a50243fc8c5d134604342fb818709550456326801113361fe462d897f0fe61decad793750e2d02ae3fc861901561decad781cf1e7502ae0c286190c9a02ac30795af039e134429196770ffa230c005870b099226fc085cd39015f379c27f8dde81571fe42d2864d0fe21864af480112812267c0558a51030e05140ba8abc81571864326897f0056552c2aa87f926d100ae01582350c9a1fe43f98a030ef656bc0fd940905e900ae11a9409015602bc43d855f0bee053c0c4802a815707fc055844f240e25fc3bd95af0c32193430795b922c617cc115959103121a444df870b217e0a32055d2070c3219344bf877b0c1e56e48b180110ff225ac5479313160206244df870b0e85004611b864d0ff2244432680110186552c07e810b27ee17dc38583dd12e1004608580ab00222b5c486410baa9602ac32687f90c321772083d67d1f7902ae008864d27ee0f043fc861901ae031406a81072a96153c1c185550156) (ReplayFast.packedGroup 6 0x22616d840b01260c041388403068e024404440938816023c05080a3042e02260cf819b01fd00b60378417013a08740a7861d012600b46078a1b06be318a016c09d029e024c5a0861d1556004410e801b009a08dc3de894d113e00b4291819d2bfe02243a381db04be0c040d680a10146273417a880d099e00dc5cb95b928ee0a9c1528cb483b70874228408996821fd438b8cb70efe02245cb9398833b2d0430e871105ae0b643fa823d08ae08140ff84e0805b1874555801b009a184ca74819d0efe139438a871b05ea0b3c1aa802d03b64142049c011013a0874026814f0c3a189c32c8c0f0f7a25344aa889f123e589433b820f00de105c0ef81fb0fc2053c30e809324c61f52049c011013a08740a7861d0cb2006c0268c0f0f7a253444f8955123e189cb128677041e024c167835520a2049cb51806e83f708dc008809d043a053c30e86590036013460787bd129a227c4aa891f0c4e589433b820f0126294406181fb0fde0b3c3e6835503be00b4828825b03b7097c09383e6812700440a796250cba197c30e809303f609a417a40938126076c06c41fb8022013404e821d029e196460787bd12aa247c4a6889f0c4e187433b820f00de105c0ef871883b70b5c037414f813a087400d8b31046a1bbc0ed894d029d076e11a86ef03b6027402681fb118a253c0a7d07513d2053a0fdc21d03f508d60ed809d043a006c02687bf129a255c4648b3103f7071c458841708a2097c885813480c7018c64141db8f6e076c3778a990015076e026801b013a08743128ac9085e26443df8353129a252c4ab8f6d1162229c464804903b61e5456041db85a22b0204ec09d03a31c34037409d8156253444f804d013a097c5e991b116dd027604e8011003602ac4ab88c9046e01340e8806f17a61c9439081db1f26311450681ad024e0cbc8bc823483b702ac4a688f70e4a1c8467991e5137d07465b780ab12aa247c4a6890911ee22c444f804d00de58945e993ef082e3e4c8d88127009207ec65081d105f606b416782d7192649ec98b84d7083606440ed86270fe21fd43e5874514be0ec20edc675068217fa0e8c01b183602ac4ab88c9129a242447b83bf065e076c237841b041e08d464981d102d20f2cb2b845483a307443e58277161d074620b888f2d46189c0e84235882e18744d296a303c60ec417a80a3088d07ee0268bd31f26049c037841727de23dc38f86af09ae206c1cd8c8f0c3a06b44d28381161d06b620b82fb03f60c0a04ec063190a1c7c64140638e4a1c846634011813a01bc03183bf0f6e00444df4063813a01bc20b93e5046e17bc0d68745003608dc04e806f00c61fe4310908902961edc38589bf127e379c2638ddf158613fc5ce8d38835b1fe431090890ee61fb498d86550531018e00d814b0e9500461e5841727ca17bc3fc823700c6373c2638011089a427c1b282770d02160461f40118ff217bc41f801104a21da449f82d315862e744f785550fd9018e41f87f900221c2c03195f7086d037e34e869b002f1a3400b409d813a0d744ca409d825a0d743fc8011046e0a2c11a883f0ca211343f78365046e013447e8097013a06b42d4870f01be4c1211ac35d046a04b2145c35d025a0a2c1df8234851704b412f804d06ee2534055828a86ef04b412f889f083d0d761ae870d025a0134055894d113e2f4c12f804d23620ddc5a98a5886bb006c3db814b06ba002c141804d032e2eb21aec283009a304211bc23717b10d565968b0d21ba2c7a168d0dd10ba1034a96423786ba0b443fc87af0f1a1dc4037823706aa0a0c096825f2356105211ac25f04690a2e8c7828a86bb1e8c16f43558c4242221a4c72119050d062b58ad8846f1de43be823685a31e8c3d685f8846f4c643f3931a807708dc11987fb12220d7401d423787ba08dc16885f50be215fc0c489bf18de326a168c01b05bd0926769824910ee3b5a146c2c1057e121a00dc01b00dd09de3f885610fdd006e1e1801a84df227c0f0822d97a646c40d541e1825a097c44f8bd3236204d20e1caa9014e1ee4663401b8036278c11641978462463a00dc01b045903361ab80c080372c64066801b08861ecc1e3828c80371ecc00d81e1137e01341df812d012e070c1e284f3187d033658c8e090f66006c4df804d108a04b404b81c3056213cc0cb401b8e7e006c3d581e10ff61fbc21e8a988037006c2f187ab03c21fec207873f288a481c4f89431019a09bc248829d025909be1a0834904ed006e00d82d104de50c44f542d185a210f40f08a9885a31fec3d59448845b0d5c02680c083c30784a18822d0036078403789eb04dd08b60f083dd06aa08b43d5804d1842178c2f7898907321f4452a840484ef195453c422dabe607863db870a818304b412f8450805b46c483b8b8a8037078402680c1005a006c9f9827702590306060865d00de0f743fd840f16361b643f486da83c303043fd80018002123a0efc2d103ba049c8288bac818311b4238847300de08b4060941f08220d0405081df03c111ce238941f0ff629ac53c87f30ef62e5c17a44718a422d7c412446d809a04b412f93f706ae11465e99077038f071c5d0441f883e1892227c23f0625031e06380cb0cd90dd60fb8374888b02ac5e3411b823600f2219c43319c110ee7ea8e570a9a109c1a888c9114a20742338469229e))))) (q (q (q (ReplayFast.packedGroup 6 0x36e69580db1b9e043628589be81b734ac02080db1ba200646d887870f120a84009810d02d642842fc8dc90d021a442a38dcd1af207b41f6416b9a5600646d88dd10ba217646e68d610a9a07dc1f6410d8ee61dc43c3865a81b7036c6958dc7020713fc4df40db80321e1c02f82cb0dbe002c6e7405f8f0e18ea00cc019137e05ac02f80db064206bc086855f25fe040c69781b70399040e06d810d0abe2e7415d8dcb0032036c08682bb0abe4bfc0d78103137d043608681af0dde1dcc3b887870331043602f810c835f017c0d7410d854a0a8c69540db81b61e1c005810d05760afc6e7410d81b6017c3b987870e2a58ec02f8019214234c44df8789098e076a06dc05f01b6043490c4209a1421c52086c01921424c7202fc789098e017c15e8dc5137e043402f8e99057a14246e5405f8f12131c00c810d214201dc4df87870bf219c474c805f0a1a07346ed405f9bd637bc02f8dde821b082415e8dc704120af44df85031b9608240b5810c841326fc3c48205898e02be03b81ff015d042e08581ff83b612d469841db89fa141469741cd8a16141c69a41b7ab922512086d6552b9204320d7c0db1a720aec6e7419f898e376a0ccc6e9001505ae4c48019019600bc27889c9017a26fc3e893fb0b060acc158964681b70af415f8d2a803305ac00c82a3054e036c0cc85ef035d066600c82a3054e373c0b58d2b1b8e05ce28289be81b706644df401982d600641a181730ee61dc44df80db0196035427782170dd20af40cf40db80322e240b989bf02d600641ee85ef2922372c06d819882d700640b987730ee20a9415d82bf0dd2373c27789c914f626fc3c485ef010652449098dcb0207141c6e2401982e61dcc0b5966d08c200641538103021a3a64826410380320af46e58173003226fc15f82a7057a036e15986b31a56004c6c380e90a06479c6e388210d964544a3a8dd0803305ac0b9966d08c200641a680fb01b6425408182370b7a1f3c3b987710fa21f244df819905461ba4a6f872b036e360469c81db23ce20842ec8187109235a4ab085cc836f1e1c3c489bf036e073410e815e839b1e1c3c48d11188a2f0400882f91a2506de3c386ff0e06583a0cccdcf1b96143469540198ee61dc406b801882071184b3687730ee2040c086950f069905ae0b981990f9208dc4fa8251041a082433e89bf09da05ac10281ff03ca16f43e787d10f1217bc0d7826904de06dc6e581cd0a0e099a0dbc20d040a07fc3e787d10f0e049c5538dcd1af235bc0db8dca84df26fc3e787d10f0e0aec8f4818704de347c69a8d211a6e346c0dbc673036e2a8c53b8a9e84df14346bf8d551ace20cc10942698f9e1f443e48d811ae235a44ad8dcf21520aec0c388271a72084c2e6416b83321f240b9823713ea094410681ff057a0afc4df87890bde52440b5818f0cfa372c2768d2b0a12099e2648dc484a30cfc58785e108bd0666128823702e61dcc3b887770f921e1c15e82a3055e0aec374819909de26fc58795f10bde524498c825b0fba2f2c00f8c7084b71e242634251867e0d1c0b987c904a2139c33089c903320acc6e7425182e608dc6e187770fa21e1c1288dc30eee1e2498c821d18e109461548bca846f05cc3bb829328e5085e3b98771021a1bb20b9c17303bf1e1c38541738f0e077c479878702e6077e0ef8217046b1c7c3928ca6842f07ec6e783cb03be07ec3c48011088a252c83d89570f162ddc6878dcf042e369c5df843b188611d46ea838b02fa35a20fdc7870015077e99987730f120044a90800703f61c446f981df042f0a8c6e741fb8f1200443b995210b7a18c43b28deb0e2a14e4493855f1bde19f46f3849903f6235447385290a3107ee6f3958b02f6591a0efcda70d7e13446f341db9b260abc6e741a79bde34e44df964724aa14246ef419f9a5606766e585031b8d06663e893fb2cd9053e15a803c81ff099c10780fe829b42844ba869f11dd03fe211842c813b460c21d409383ee170c17f402d8e3e0d22008c04d01260274386801117a200b404e80930e1a443c139402d80220274049870d005a1a5a008c09d0156255c46480930e1a006c0168011009a03fc0a68ad081ff03fc053414d9282443c5908cc7146a2ba207fc8b7034e2cb204ec04d005a02741418bad025a097c14187b701fe03068c781c6812700b402680c1012503fe379910f02990306016804d025a097c055826f1299028610a944b162a270a04ec9bf005a02741df80ab129a249447b80a1040212fc2d7876b04621ac2050c09d0156255448f8011137e00b400d87b7009a03fc050803d116e030207fc01b002200b43db804d03622c845448215018319ec2b98cd681430274055894d113e00b47c98131014228843868a57046246c2050c02d0f6e01343918cd6813b00b40268283014202745d581991f250276050809d009a006c016828300221edc3ca87bd129a227c07f80c119ae1c8c20340ff85062c84ab88a66818300b43db8283014226fc02687950f7a255c464894d113e0274234841b19ae10a4504957114410286026801b005a0a0c008803d116e2c34596879527522c54956409d809a006c01682830f6e1cfc34f89bf13021c5c167835519ae1c0c3df894d113e08c420a409385060302016c02d00de022616d840b01260c04201834704e2022405a8095042d) (ReplayFast.packedGroup 6 0x36c6f78101053a1f44091816d05f5040602580d71b95036e1558dca81af01ec06b80db020205b417082ab0f0e05fc02e815e82ff00646df8d9305c636ba080c0db00f604040b6c3cb20d9040606d82ab01ae006402581012c8201ec3e882fb024636fc6c98daf034e4e8c6f941238f0e017413240db81ae006403d87870e160b3206bc101054231344df407b81ae01ec025810101b61b4c36f8def1be6048c6c9829d1b9d048e3c481230a1205ae2638dde824700fc3ac830d05d6526a06dc04b020201ec06d82ab0245058eb278d8e824706744df410180f6048a06dd647137d035e03d804b003236fc6dd8d290da636dc061c503137d025e28689be80f701ec0258096815f363c14e8dca812f1e244df81cd0a1a067a03dc04b0f1226fc0e6805f898e34ba02ec7730f1200441df82890b65012e02e86ef009600644df82c704b607fc3c3800b0dbe1dcc2bf85ef0411017606d89bf00f6012c00c87870f120174385839d058e1c1c01a923b257202ba02ec05f0186189c06d80970096006435980d70202361c6bc8db100ba374401f80e503da0c344be83d88203025c00c82ab02fa04046c28d771b82365c6af854d2c5a0b9a080c06701ce04046b98d951b0607b42a6807d246e0e12080c1010a9a15146d48ded079258f46a2410181ce04046ba8d5903ee0e7a080c0e703da0e7c6d48d5d061a0b9a06bc0191b7e364c6c082cd1be605f4186854d05ce35a202fc101018601ec06d804b00321554933817f00be0e7406b405f8aaa499c31387710f0e1e243ba805f0d9a0f5c1e5817d0aaa499c359832d012e00643bb87d1166a116422f83e307f60fdc0f2871102c605ac6c68d7d1b3e378c2a283f282d7039c2a4816b1ab60e7c6ae416b8a92170c1cb8da107fa35aa0b1c0191b6e357c6b683fd1b710406061862700f6012c00c87710f921e1c3f68101073a1c2c1e5817e8203030c31387710f921fb406d804b0f0e2c2406bc555137e00643c482c7040a1b7c72d803509e5030e03d80db0096058c06181010b2a26fc3b887c90f1237c43f6805f1bca13fc2638ddc818701ec02580190f0e030c06b83250652161c16386810e1636446de8da51b5a1acc49a4163809600641ce964d07960b0a080c09700321e1c08081631be236446de870b05561acc6d2962b22a22084afa4163841a0f7422f4101803221e46e680f7841a117a06dc09700f6012c69c8d2101ee1a0469b80db03da1e1c69c870b0d66012c69180191a5234941e483f31a321514b1e8d3281ef34843c3870b0d66348c00c8d290f1217e42de80f71a3a07a406d82c31a4a061cb158d1b17e2220207bc0190ee21f240be816d0baa21e4161817f0fda0ca4494407b80f6025e0bc810080f7025c0258d231a5a0064694807b0d6634840f581231a4a0f241f98d190a7203dcb1e85871a661a042a28d36824734e406dc2ab1a55025e04b80db00960064166818b003236fc6ea830b1b0211941758c40812f036c03d86b30096058c0b581010afe19c4340818f0556025c0cc80e72bea2084413915110de58ac6d28d751b3607e40914199803236cc6bb8d97002a357a080c7870f12040484d86910b0e17e42a8867c82d7060c093801902d61b4c04b805c82d700644df818702fe05ac27f8dc682d705ac12d8dd682d700640b58db31aee37046af854b06320b9a0b5c0672bea208412d8dd31af637842a583e882c726fc06d803f00f6012c00c817d02f201740bf825b1b8e13fc6e98db51bc235ec0f583a081b701ec02587891b2636244df80db1b1a13fc2638d8a81b700646c280e70da601746c1817d13a6356a03dc04b0f9215fc0ef8d391b2600fc6ea80191b7e1f44348848d1b0211940b18de701b601ea0b1c789164242446ef89bf0976193c60d407b83d600646df830b01ce379c057807b075e20a42a58543113637cc6f58d0d0e2236ba06dcd39007e00646df830b0f9e1f443e487891b0207ac06d85431bd65a342508d43099201c42e640db9a7200646df80e707b1012e00c87730ee21f243c3878b01b6012c03096112d160adc14e86e902c60cf40b5855527da18d438d876505c20b5c0fd8de71bd634e46df8da700da150c073830903321fc46ea8a3f1b0207ac23282e48333036c02582b7053a1dc43b980612c221ba40b18787067a05ac3c593ed2d1618d438d81fb1a720bc46a18da7003236fc1848de71bd6150c93e887b1be236040f6884e82d737a4b47416381b6012c14e8771056e1dcc03096110dd25a2c3c480110ee6218438a410ba0ee023204bc019030e05f468d8d4b1a92353c7078d468097036c4df82b70216036c15b8163009634e415b87730ee20a7404b86e509a21c5204bc04102fa35a400c8dbf1b4e0c2407380670f9e1f443e483cb2a6e062c1ee89d3243a17346c08dd5104204240f48e4d10920cc46f889430a8a16f48508dea8097058c06d82b7137e00643c3850b001605ac14e86b31a4a05f468e95370316346c690810903d215fc025878b0ce217bc9c590a10926025c69982f70a5a349c1788d1882c7036c15b8d2f1bbe05ac1ee816282d71dcc3b887870dde002c14e86e482c71e1c02f8ddf00160a74359817d1ac600646da8d9d0612019c07383cb2a6e062c4e9955d1aa235ec6e990a90426558472688210b7a377485081631bb1036e06d825b1b89)) (q (ReplayFast.packedGroup 6 0x188c2f58417008e25344a5889f116241ec8698019161a2f0c5d98bc10e0603fc5c5805b01b644249c78361177d0066046800b137e0304381801900b6344c21385eb223e17cc18d4019937e0304381800b009a00645f940c1811a17ac42c84170c46002c02687bb129a252c4ab907b11920334991820f0182119c19780dd01e22df431b8c0281e343d422d86270c7a1cac0f780da81bb2d8c31b8bf481831eec4a5907b00b6036c06e8b7d01822d8a06ed18f0c56205a066c08d00164b24026841b18e2109c98c8b7d0f060dac1b68979044a2cda060c63d21e9023600589bf009a02340278c10811b00440da808d164226cc5ca8b2d18920d44023896f129a252c0958133113e22c447b88a7018231c45ea9443223e41fc1c98317048e07dc06640c1808e252c83d894d018210ba066c0cd09ae18f425b8220819b2db40ad408d836a00440468999161a2df421390752752447c83f894d1296255c31381ed0a9a22c483d88c9299603ac18683ff25ea18b45b180db13b218749ab88a3163d0236008808d008e252c4ab907b114e2b040088aff013b25bc83b804906a21e541ca88c91fe20be4213911f072610eca6590c30a9a0c340f686bd04fa03ac19581132219023600882e1082e02346388047129a252c4ab889f116241ec45388c9082a119c12f832f05f60b3c93d8b8b1352300c21d809d2886447c13f8176811b0b840088047129a252c4ab907b114e23240608bab13da332c1a893410876532c7ea8ff11cae027486181f704fe1cc404640c191ee016c06d82db0b1a47946528ba1144a1b448864047a1fa5a5a014c0031779002e0378029019a006c1ab868900061e3c1a289bf008e103c1ab801b0f6e03044e48703001633fc650856d218e264c313860501b61ec430e93571682201c2cf855304520f7412783eb01b90306023857f137e0d5c00d91bb12aa247c0608cff19424b642b686050bd6131c1bd83dd204103064df8047068a0d5c170813d036a118c11483dd090e3ea4801841b01d6257c22d81ed0e5e086444c8336808f000ca7180031002103c0a58357003626fc58e87d507a2011c06d825f018203c43c7815f1512516c53f415f8006200420787d5008e097c58e814b06ae431466340f1955a332c0788ca48183000c3818801081e1f54023825f06ae03020a5c02906ae2eb2091c7a90f8d042e37c89be820346c41a980a081b70c8c1cd405d884601747da40d783360362057c4bf137d02864ab88c9129a22c4a5791c92d2253ca046c0eb05dd013e1c38283009e2cc202fc8ad1889013e096825f009a013c02f918f17a5017e12f86b30f6e042a027c3870506013c02f868880f701345be405f80be1bbc3a580110bd61f948508a1080bf065c1c3804f009a0a0c5be8a3916ee017c050803c80bf052c210404f8f2a109c027807b0f76116c4af93231296255c2a681ed114e23242338753061a03ac02f407b80f6532c99088c480f7013c213907505f2447c7f8894b0eae0c340f6854d01d6229c02fc737117e245c19d838d00d60e3a027c6b3084e1e543db804d00be013ca6588c5129e22ac8dd86b72886023202fc04d084e3e6c3ca89bf0df6116c4af93230e661cc40f680eb070e0a0c50380a705de0bac8c7405d8f1e116c7d894e7102e1cbc02482e323e900663eb8c71014e2ffc0f88019188a029c3358bfe80332f0462293330f1e342c34f801921ba0b3c38b872b1f3a24d42eb40198f1e4e4c3b788c1291e15341208890800700640bd800280330064001805f00f6561c02e92190f0e1e244df800b1bde379c27d816a80f702bc02fc01900ba1dccafe8714803301ec00c805f00ba000c07e87730ee21e1c6e7800b27661b8a00cc7870e161acc00182b900ba006416082ad1b0e37446b08dcd1b62004c0c4854d03ee0fcc6bc405f80061e1c02f870b05820ab415c86b300ba00646c38dd11ac237346e58db100260c342a681f701de113a02fc05d00061dcc3b880d70cfa017c27680510dc9017e02f89bf00ba00643c38789001637cc6df8def1bbe1d6438940d780061f3c3e487870f1217e40c48694815f017400187710f0e0ab420c405d80ba01ee0c6800280bf000c3c4961280bb000c3c4805d1b9626fc02f85070a023714b098dc680bf00646d8805d1b9603bc00187871b9e1c2c15682b90d661b2c0098d871b8e0c2411f853d062606240bd8d7903d2358202ec555173a000a025c7eb065a079a001c9bf0f1201ec02f804b00f634d42838d392c4e012c03d8d3509f634c42838d390f0e1c2c3658d3b0a821acc00180ef00ba349400c82c31a4605f41cf8d1d03d2062c690407b8006017402580190f0e59040578da304b6376c0e68def0e161acc6e582b700f6363a057c05d0f12142405784c71b3902be2818509015e313415b8dc50f122c2c6e340af80060c24284805d009600643c382c705861c2c05781631b165a1c21a8e1902fa34fc6ca8d911ab615040fb884e815f1acc00c964100f75bbcb15400380ba012c00c87870f1236ec6948d972c82000c4109151137e1424281850d1b6a36dc6df8b0b086a1c2c6c2962d11a1000e8f580192c3636d43c485031b6e127cb4384c90005017603d804b00321e1c3c580d71b76036c6f7808d00ba0404057812304c60b8c6888dab066a41b41e28c4682470064025807b01ae) (q (ReplayFast.packedGroup 6 0x2f82072c01f0a2615cc3ae40d197b204cc095806f05c2007c25b84bb0b5a275c4088243002d02661b3806e808702ac4a688f7113e01bc5ec801f06e246c43b685af09762f844ee8366807f032402e800b0156253447b889f00de105c5ec801f27ca26fc01f837123621db42d784bb01a100fe02e800b0192010c1e5822b077e0e1c3db84c701323e8c8128e690e16039401f921d0d660a4c410801322a20a1204cc0ab129a227c4df806f082e4f94310815b11620efc5ec8011003e03ba021c05d001603241e580ab129a227c4df806f082e4f94115862102b6254c47088b1077e2f64008801f02f6010c04c80ef8976329460d80ff01a30d9c5f0409980ee26fc3db85111f4640942898f590a7a1c2c15f82ad03d21acc7ff83f30025017602e800b0156253455d801f009a078202ec00b01920efc068806f17b2013400f87b90386299c04c805d08361ca452b40d197b2004400f8c788193007c663801f069102ee00f81668173253444f810081673e4c5ec40a1803e327c7948ca0811304b40948074810f007c6898ca51a0215c48634075803e04d202dc70d001500e62cc859b0efe074c0eb401f8e4a1c7c00f401980324202015c08902b9007e00f802b01f2307a015c05b00de00e42f5802b003e307c657835702b6021c20d834528a100e65f28075030100ae00f801b183d007e02d85f300722f9400f81d1005632ba01cc02b030201d401c8cae80eb0a0c09688eb015500e6037818106a6220c02d85eb0b5606d420b811113c2323c00f879322220c440248261025e329c0688593021e0d6c42181368057220c015818123760d4c05094e680572f94231888300b601bc2f5802b0e52106c2c2845b0e5617a42f9803901b63d3c645403986ca59bc01c807524f204b2043cc8f1ff6326202dc00b0e4a00440438201032e4fa40d5878f00de02ac4a5907b129a24241b2872905b64cf420d8191110a161439586270bd21c6428a930b01b6016c11781a9025a256413a871f04a6104c5404087810e01341e3806f081e0f8c055894d113e08b4129825f025a08a41a2892328a2106c31b408780222cf439280ab12ae23244a5907b00de0b841d689c1295e4724043871f0a9a03ac0f6830d13c20bba03fc60f01b500e61b2811708fe02e40a081510f6a29c200cc1a1019200da004c00b0072002400c822b0bd606c4055894d11ee02cc06d89bf295a01fa00cc5eb045200441138019001338e4115803d027217ac0d880090156253447b88b1113e0efc114801100fe1c9405d84d71922306407f8c9c8177227c357811a8033008c00c407f845600e410785eb045202ac4ab88c90022063461d836308d100e6107822b0bd608a4004807f0156255c4648955123e253447b83bf002216f433d89c30a7e00e405d8a13189211bc23480ef061607e419d89190c8e135c2998ca481770024107822b0bd602ac4aa891f0f6e19ec1df89c30a7e189c1c3934b0c72036c2cf95030c3a4d5ca1d818b03064d140e486b3137e155c5b48575060a0a5c1878012807302ac4aa891f041e17ac11587b70cf60efc4e1853f0c4e254c4708199269618e406d8b410b3e540c30e941f26ae50ec0c19345094e072405d89bf09a6155c5b480370aea12fc288830500720f620ccc5eb032f004459e407f8156255448f83bf164206c44e1862700fe00440d980ab12ae2324234841b12aa247c476934b0e4a036c44b8bda80ff2c840088ccb16ea4d2cb4f89d901b50026114822b0bd6004410787d3081600240e581990e4e065c57b807f1599065e1df8196833300441df818d032f270c313935701b618b459d418d987601fc6804187897626fa0bfc031107105f645480da80b7068c30e82db00b6488ca70825d087105de811901f0bfa3df20b6ce2f0bfa3a020b5c7a3009a31bc28e815e8007000c39a4163800642220afc00314a90576001831c82b7000ca7141538006263a0a5c0030861044e00190a68223000cb3b410780061602078c0032d01037600195bc819b000cae640c180064a3205dc003134102760019324811b000c961408980064e1202fc0030fa9013e0018784808f0bb418d401982a606fa005c04d008e002c00c89bf009e017c0938701011246ec4a6889f090a439c12940898032011c2428011137e1c043ca87bb129a227c87396a080bf007c141822b00221884380805f05c20ec40c884850f2a1eec4a6894b12ae22c447b907b114e20ec1008725295a082c06d809d00b62fa202fc3bb0e021e543dd894b114e41ec4ab801115ce02745e8404f83820062023c019005717cc00f40198016023400c802b0bd630c2015c00b00322e543ca89bf019a30ec02687bd1296254c470804f011a052402380db022e22bc5ea84b3085631240158c430df6216c622402b8d3e1eac01540478c52017a00cc1c7001626fc0278795036a011c00c841d0f7a43741ac8ff7129a252c4ab806903d222c445388c92b8e54b42338111061209145c880eb1116223439c916522aa041c0ae80bb09b2240200cc08d0bd6011c066800b009e006404689bf0292013c09a8089022e2bcc5788afb01b61c0c355404785c201ba00cc01915fe0304026808d019a0374023894b12ae41ec453809c81bb109c01e8ffb0bd62d8a066c5f30119030656080198016006402781c68033002c026808d137e) (ReplayFast.packedGroup 6 0x3d7477080bb25e501167d48e6f031e48bc108403b802202a41438031000e17c43d480c9028e00041198189044604ec01a84f509a2052c254967b0052011a013c0110152001c2f887ff00625284064814708c60b84207935f068a285436c81790312088c801843f02763d7473780351522009c073903500d240e429c81f70221001e00880f500121ffc1438147003a000402f803b008a001c107817926c6106c9368f0f2a7e014a003c0110136000407a80090ffe017c0038287025e023485f812d247601349af95a30ece0d2c0528ec5012d0236003808d01b5001e008828729421ea40a3801d0ffe06240bd828d055a4d7cab2892d087e0334003408d802203d400487ff00be0114000803b0c660134143812f14b217c43d4814726f213d426884f7204612a404680d5012659ec7388f83008e06240c9935f012d03d6008809b0be200c4a50814708c63c840548f1d012602847098f1f031205ec15f93b51e063bd47898f2703d201a41ea40a9825e131a04dc031000201340978155099200442f88147000201340978155030a04d2010cfc70966392401080932bbe3f2a02cc09b0361011600e8001014604bc6698131156500ee008812f0be2028c54a8131196500260048001014604bc0d881312b3100c6064857e80433f247e381031c91007600887ff00de00ec9af400184520002006c7970f3210ca000c0c90afe004420887ff0922000402c82b1025e4d6c1a282b32852029c3bc87a7003a00349098136801b0f6c12684528003004420887ff09220d1400887ff0822122c248831f0002550407d818503c60764006935b057e010c04880d92942265c0418c67235e0bcc0188cb8800300443ff80010be203242bf935b0822124401081b5025e118c26383db2b722b9402280a91db63e8c81185972cb102a604980a8808b39c47248e3b118e37fc0f68044815339bc81a810f1f510076008801d0ffe104424585f1028a063c12c82872e59008600880f501524f6c010935b019215fc1ed85f109e9043e0f6880a814702e402680a3168e1c845b240a3802201342fb803d056a4d6c097814901462d445a2810f169d028e008804d0bee00f4070814926b604bc3908b5d16fe43043ce805d11f6435c4708633014652a45c24149809a04bc12b857c828f4d6c008414180be1d7a064c5f70021030e70980c31e3d02e62f88010812f1a5c55440378172032404b8141021a00dc7194141a0a617f47c34097812e021c0b640c98192025c0438e8481933a540869056817303244e58093017104f68139039014240c209dd09926f20f6a09cc1391d0a3a540508e8c827304e404980c3209d04e682b810320b904de7358121814e0484817413589ea0f6a097c5f5002104b696e9591031d04a6a4889311179048604b902a8237337438f8cde822f1c24008411582761d4c3494111861a0b92069c0d32205043e86088df0203017408580a281ff1c2487140ef879e03bc73983cf0bea17dc2bf90370126131c81240ef879e17d407780ff1cde021c2638e6881ff0f3c2fa810d012e03e6263902081df17dc2bf40e5886618f45d340a7814e05cc0b88e6e814f029c73940db81b639a4061901c81b702840498e6a81a3404c081901481733e3c83385fd20c900de74885fd1d2900d68108e6f020640aa018c031006a1a9c01b82dd196e1c6c2ad8872805302e481940098bee002200dc0af145900262f98029009a308400487230035032674d871d1c6902ee770900305d23f2a05cd0350bfa3e02059c433032a338a055d4d50d6a161a053c0c3206d028e28789be814313ec4df409d8ace26fa04cc569137d024e28489be811312e44df40878a0e26fa03dc4fd137d01d625b89be80bf15cc4df405d89b626fa02dc61101b5013e30980da8097185406d40478c2e036a021c61d01b500fe2a4809280731584025402b80d20882011c7c51f49007e21388e480130024224401b8012138a008c00905bd002e1fb8fee801301bc004805b00150026004800b801602ac4a6889f003601340448bd28013006c096827104d60024204800b1fe628dc1b2802b003e004404e401f801217ac00f8791001602ac4aa891f137e187c30d9625008e021c96c80a08023002400887b70be6200a00dc0230012002c00d87af01562534458889f077e188c026801f00de016c20b803902c60484097953102b21e44adf803f022a01d452e884d02a61c5438d834f17a60b3c1b98311262e049c12f819107ce0ec410f82f4807f0024037803902b256fc20b953100160484311816300362e5c01f82030cba1f84587823d04e206b201fc9390a422a2c0ea40238bd6002200dc0090be6006c00580ab0046105c0a3801f0022265405d8b3b01722e3a011c0110012188c3db880300bd006e00880230132002a00cc365009d00460088abb00150046037800b0022097c1a28441003600249f481211e5a00fc1148623141e05240518c2902fe006201fc23100233084055894d113e00242f5801b009a007c08d801123622d8c03d826d014d004600485eb0036007c5fa8c0304da2ffa004c03f00ba1edc00880090bf10046064805d001600fc4df804304be02cc09380ab12a623844a583cb077e01bc008801f0f6e4a744ef80770132039425d80d10f1e3292072c9bf003e144c09e80e519fd034600f84bb01a2)))) (q (q (ReplayFast.packedGroup 6 0x3bc3848b0b09ee4dec8108539206a01041ec81f703da013a002c011000200b400980030be2014c028806502f606140c482b91eba3c847d49489000a1acc3d28015290a405c3e58459002e4284083878307ea00a200bc0110f4a1b9ca5f95dc800b0044000806502f63d740c48fa903d2000c15c90372912014c801803b00a200b400985f70be2011427b90332056150c35c898d002e0012032c01100a6014401685f10bea0b2c38484f70285014e00880030bea0ac41598e6f206e04840868b0b2041014600080110a72000c2f885f52006014480b86b50f461fdc4cb8709057224fc0a14051807600b4009830900d60144198832b10420c547ae817b02ea05e47378f2104263ea2028c1f503d6013e7ae81791f5100ee2c480eb03123ea2002c02d00260c241c2830f000a04641ec817b1cdd00b60088001000617c414f8e6f00ce009435982930536400c2c482a1291240dc090810d0102408481c823925fe2d8435a903507e2405a012c011053e17c401282a101dd009614f81bb0542048200bc5c304f640d2001c0110be2000c13c801705921c241da8024805703140294025802200ec00bc001009e00b48198fcb000608fc035817b030a06247ae8f211f5207a4024810900a2005c8158499004a0dbc01590171096170c18f8947206a0e1c07b40178022000402882bf206e05ec7ae81851e4204247e5804903123ea40418085005a40cc001823f00d617d403286b3002a484c80b9021258e1ab424b82e1002d01960088051057e40dc4e480850be213dc029c0d502990146008817b1eba061479081091f9601240c48fa903d200b48198003047e09e403585f120060b1418480eb0e12127481593b526f613d481c887509260f02027c011005a40cc7e58003047e17c43d187f7132e1c2449f902b009e05ec0c28189057e3d747908fa9200607a4024810901d60c2424e404f80221e8c3fb85f1132e1c2449f803b8bea050a016c0111f96000c11f85f10bea42840168997028600442f890a1205602540bd81850312021415f8f5d1e423ea4801810903d203ac184840120721c447fc8ecf202e28f481a85490b860dd2016c0110be242848158fcb000608fc13c802d008a00ec80182c302f606247ae8fa903d203ac20090392ca21c4480b86031ff1011600885f1214240ac2fa9037014e01ec041934d204100ee00885f1214217d415f8142805b00443d287092509000e0088fcb0be20134009803b02f606140c482a5055a3d747908fa92006522481b81e9009200b43d294850f9a000c0278ee10176003c1818071037a4bcc50e8a271dd6287c1a886330721000e008800100760ab401687a5290a1f2c1488293206e2724a4482a5200606247d480851f9617dc2f8804d008a4084356807b205602040288239095213ac001878101ae00a2022c011000240cc15687a5290a1f2c14981891f5203ac0bd8f5d03d201a4a4480831f9617d40268865099a022c060902b01ba59c42a180290fc60fe480b81fd1ff100a600885f70be2012c5708028805b0044000803b054a400c0c48fa901d605ec7ae81e9030a3c840848069055a40dca448fcb0be201141c39167051e251c3e5884b22ca20bc436887f1dc2013c819805329a240ac2a18a7300fa071418590391ff2405c9a9800b0059014e00087cb200606247d480eb02f63d740f48185204201ec4c59541205606d41d88c2726f6086c10c800b137240d2027c0110be217d49a790a1204201ec8154045802203ac7e58049206e17c42fa906d03763fe48158241060e01ec24e9021206648ec9a787071dc201c480b403b80223f2c2fa8e6f00ce00ec3e082a70e12400c2c495f51042050c00885f1276a42840dd814b207240cc1478065074a0c349818f5d03ea405a01dc0111cde17d481b810d01f100b6014804e804f017c63f4023802231bc02e80231f790026004801d0192009c00081b1164222ec125402780020044b1a8b21019206c410a80090b7a018c38f948907c21c24013401d802217dc0008011003a2c840d88215079a00242de802d19a625a4663802798de0fbc3938fa50e4a2c1c11d8a190312290473584e91db900760008b210362085400484f9003a2fbc02f8114803b06c4004801d002200041b286330f322c8410a83cd0f5216f45cd9363123a106c48183b71c1a055c2e583ef00ba2baa00ec00106ca2c840d8846b0013002400885f11961002605c9636800300441ef812f000200b4008812f0192007400081b1004e083c2f887ff1966334c66393630e4e106c9368aec800300442f8803b0002338c003c725191d000601d8053004e083c00080a30b16001c3198677123623dc8608f2f015e2aa2003c0070192051c051800919fe2eec68185b12c3e23d201dc0450e3e00ea022c0110be2586201dc01100a6009c10780c9028e00ec67e80450f364d8a01dc0110b16014c2f88147001a05043968009007616c4a0b8a1480a700442f880c9003a014c04b809b011a061c0578ca48137007416a408da182023447d4097828e007438f8d0e811b238438f810100be3402029c0110be2001c0a3801d01462f2468b8d1319d20d443cf80af0d3222d2022c14702822b1a01dc0c91281009e00887ff26be01ba003c0110002118c1c38287294200c404d80f5000e009c01d8fa9008a05ec15f82b9102a) (q (ReplayFast.packedGroup 6 0x5e471d81ed065603b4032401d800202041c38e212aca24b41d9915300320c7c05d8e2c80370004040817b054a0afc0099565125a0ecc080801901b60c7c05d87cb01f6524402d84f70006038c0728fcd20761714816400b80020e1c0058e75201240f47e7817b030a06247b08f271f5e042454d80eb10a244f45308013055a040481f87cb0036474427a84a9021e08e4077802c803700047b0903d070e40c4193803f00ce0ccc059400b8016003e09784c7076a04fa005c00f2a82007440f82e1011e0214041817b0036002c15680650046159401381e50756401c0b89000804f000404080a300e60edc2b1851f14a5008e034806d1eb5007e80380871ffd002e00080132aca0ecc03587150016273449c81f300060eac7ff80a120010076007954102f600046138101055a008a007c189030a05ec000812f003e09242bf8003003a003c0ec8101001600aa00fc033003e112c2bf801f031206140978003003a003c0b1401d809a053c0138001021a007477f813100163c6a00fc189030a05ec097801e806706240c2817b025e0bf400f402b855a55d200fc4c70afe007c00181150251008eab28716803f00041c38f591e3a3b6c9798fa2802b1f2c0d240079f4a3eac2e18f4a8003001c0bd80070002022c03d8c0d00de02e40b7803326fa047400a927f025e42fc064813e802b01ec045933d01990006064806f000e013405c817502f24df4000841727c6077402183d3004e58942bf8ae10c5a04e4850801f005602d403e815e8003001c05c937d025e01bc02680152142007c03e800100465cb40b780d51376057a011d0a10066047408f90bf24fe011c08980368003001c0ba80b9211600cc0004015800e02e49be8175025e01bc00a8003000202ac08e90bf28c6008c38f80c101a1008e0268009004602bc01a804d008900560038175017204bc02680150012008c05780410076011601e8cdf154204142c58662808301345c28ab30262030a01dc12f001202e40038157009a00ec0209605084901063cc858b0c66172201dc00702ea030a011c13719fd005638f805f002a00f466e80591f162ee200fc4f509ee00cc06a816e803700ac27b400da07605c481640078192010401180b9001a1f5c219811b00ce001c6718bb30e5a017c2138003175e02ac493901a800f1c7c003400d8192008c024804101720034026803b003e00f40dc810506a2162c02e801b020a0d4467f89fb024a042c3968723026604ac1de80df0d81007e01d8633003e050402e90d70b8e02bc4828bc112ce4bd200fc0451a162efc02f801e808b162c02680af21824cd447a88ff00be044403a8bc4807700ec0278045009602bc99a404f8c66050402e807900a500ee0388051009e00ea03cc0af21ad01d683d961f08750126011812f019206c402080b92c72048c0a08201198d008e064802301720194024811a80c7073c05081208093038402f8c8e804700c4056805d00f201042de80dd1eb6026c37780a7004607a4064812f00d2000c07680bf01060ab415f82b9030a004c8008fc91e3e08fc18480490212041c80e8099011201d40314099861208fc1c183c11126027404c8cff0e4e0ce2083d23b217e192452e8493176240a205fc12f0285029e0978079008216f406e80c9031215fc0a14027817e15fc013800280f301e405380b919c9029e05c871f19d101e609789f72c6a01e41a880c9015a02fc053801b1a2501e60268078815b0104064823519fa342c053c05f00cb15fc001404f8b16013434c80af0e3e430402791dd11e90106096807d022e01043e687cb0192026c2bf81350006038402f8107194201944f38ba5084e0d4409784c70d9232148098c07241201bc053810d024e2a9c0564035806a4cd45b28a9518122ed201acab3006a2e1426a8ce8826f014c5548bc119c622ec6894135809a15fc15a8002825b0324b12412995be017c571412597723e2c66e40d181a2399a091d633198904868098fff08ca3e8a022c04500be01c208cc0d326a504560c380e10361044601e805f16fd043e850937900fd00a6077802d0e3e00a2086c37901c2017c5404107804e02fa077c6290c7a02fa000c001025102ae00080aa802303bc00840ff81fe0042081c16b00210406091801081f7000453240f980022e1a005c001001503de092801081eb00043c040e78002117206ecc6f0021036e00091ca81af000454e40cd80021392062c51d002103060008c70817700047f640a780025352052d3f90021028e00093308137265c008409780024412046ce310021022e3fb801081031ea4008407d8f4a004203dc7a3002101c60008c3c80cf000453e40658002307a029c001188901460008c3a809f0004597404b8002310a022c001189501063e38010807700045c940358002313a016c37d19d100a6672862d19b900260048a8c802f0f84008401580122a22002c05b0096156405b4003802217d400a8003098e00d2001c011000200548158053200600ec0168013061200143d48387000617dc2f8817b030a0ae47ae805707723c84a448109007e0d948829034802b00440028387005a004c00185f70be24284819805320060c2401d80151cde05ec0c2818905723d7402b8f211f525224084825503d20e242a29034802b00440299003007600b40098309000a000c2f885f500ee) (ReplayFast.packedGroup 4 0x2e2bf817902ea001c03b80010102000c04980e901520f6c78e8fa309ee052c9bd82130a720ea41d390232332004c1bf9012800f04bc0038a970016131c09d400b800e00040408ae102f606140c4800b012e0d940be83b9054a0a7c15681010f9a42f4037400b800e4dec0bd80830002020408c800b0ab2031c0978295076e54fc36b8a52801700040408a972132000c06380d301b23a0c05b81e502d2081c14a83b72aea008c1b4800b01060a941568abd02021f2c04f84a1027a007c03183d4801700041c38e751c76399c7108e2d0a8203b418c8862800f000409780070c7e4ed4005800f001a161c3a6873b21260f6c14782c3247602c403080f2801b04bc006400fa76a04bc933800d8aaa050a005c001010205ec00582ad2aca24b41d9801901f6499a005c17b0016003c152800d103e01ba006d3b5000205ec005800f051e249c001800d0e9a156c06a81010f96039c014807e801f000404082c52aca24b41d990930032035406d400b8002020402b829f24ce5944ab2892d01e203ea003c00101020e1c005800f02f60ae402b829f03120214ab2892d0026006407d84f70b0e038c0018433064e001c4be831701da0c3c0f681e91ebd002e00083870016006c0088e491ce239d4153854d002601ac11f8317050222048ce90a9003a))) (q (ReplayFast.packedGroup 3 0x1554065800a800b0134097800f0012004c002960d15510016097800f001202bc003817b017204bc00680010102031414981170106021484286e10f965594aba938d21c600e41f284a7242605dc0024013800e04bc0078009031206140008f0301ea02bc78e943100aa42fc909898301fd003e003812f030a000c026805f007a1c7c02c875b022e3c92006c189030a04bc0068091005e023c04a8eff0c922b944bd400d800e002e00080810526045c041816517d9001e05c812f000e002c2bf84c7000603a4049800100ee004404083db1eb213dc518814b26f614e48138365204603ec0fb95752026009418c80cf0041) (q (ReplayFast.packedGroup 2 0x113400480dd01ee13ac0814009819204fc003817b000a026c00080810106021415683a32aca24b41dc80a50962035a003c0b9000a026c000808d146200c41ed817b005500160648001000e001408b8010800b001c002817b030a062400080c50526045c37080152aea474c07c8160800b001400380fd0b0e) (ReplayFast.packedGroup 1 0x2e02a40648001011e025405e80cb0b0e000c57289d500be279a000c0b9000a026c0458001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36280 : (runProg 6 (evenMask 217) (s36280,get4 s36280 0) p36280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h100 h102 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3306 126),(R Z7690 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),(R Z4662 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1498 u125 125),(R Z5575 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6723,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3503,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5009 u102 102) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1646,(R Z5710 u102 102),Z1646,Z1646⟩,⟨(R u108 Z2485 108),Z6857,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z369 71),Z3716,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1127 u118 118),Z5305,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1824,(R Z5842 u114 114),Z1824,Z1824⟩,⟨Z2680,Z7061,Z2680,Z2680⟩⟩,⟨⟨(R u76 Z584 76),(R Z4097 u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1337,Z5410,Z1337,Z1337⟩,⟨(R (R Z2078 u100 100) u102 102),Z6342,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2962 121),(R Z7357 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3351,(R Z7743 u28 28),(R u65 Z23 65)⟩,⟨Z788,(R Z4931 u114 114),Z788,Z788⟩,⟨Z1556,(R Z5606 u102 102),Z1556,Z1556⟩,⟨(R u126 Z2390 126),(R Z6754 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z287,Z3566,Z287,Z287⟩,⟨(R u84 Z1000 84),(R Z5039 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u65 Z1692 65),(R (R (R Z5740 u102 102) u114 114) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6885,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3763,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),(R Z5337 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u117 Z1911 117),Z5970,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7132 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z632,Z4350,Z632,Z632⟩,⟨Z1375,(R (R Z5458 u102 102) u114 114),Z1375,Z1375⟩,⟨(R u121 Z2123 121),Z6426,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),(R Z7444 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,Z7769,(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4951,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1585,Z5636,Z1585,Z1585⟩,⟨Z2424,Z6788,Z2424,Z2424⟩⟩,⟨⟨(R u71 Z320 71),Z3614,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1016 84),(R Z5216 u114 114),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1729,Z5772,Z1729,Z1729⟩,⟨Z2634,(R Z6922 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z473,Z3835,Z473,Z473⟩,⟨Z1210,(R (R Z5360 u100 100) u120 120),Z1210,Z1210⟩,⟨(R u7 Z1987 7),Z6074,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2863 117),Z7170,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4478 u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u76 Z1423 76),(R (R Z5496 u114 114) u120 120),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2204,Z6530,Z2204,Z2204⟩,⟨(R u108 Z3105 108),(R Z7491 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z7830,(R u65 Z71 65)⟩,⟨Z873,(R Z4980 u102 102),Z873,Z873⟩,⟨Z1605,(R Z5665 u100 100),Z1605,Z1605⟩,⟨Z2444,Z6831,Z2444,Z2444⟩⟩,⟨⟨(R u7 Z337 7),Z3656,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,(R (R Z5262 u102 102) u114 114),Z1076,Z1076⟩,⟨Z1788,(R Z5802 u114 114),Z1788,Z1788⟩,⟨Z2659,(R Z6996 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R Z518 u12 12),Z3881,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1270 121),Z5383,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),(R Z6194 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2897,(R Z7256 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z703,(R (R Z4541 u102 102) u120 120),Z703,Z703⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5536 u102 102) u114 114),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2233,Z6626,Z2233,Z2233⟩,⟨Z3245,(R Z7590 u28 28),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R Z7696 u28 28),(R u1 Z10 1)⟩,⟨(R u71 Z748 71),(R (R Z4682 u114 114) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1535 126),Z5586,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2330,Z6732,Z2330,Z2330⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3519,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z5015 u114 114),Z943,Z943⟩,⟨Z1654,(R Z5716 u102 102),Z1654,Z1654⟩,⟨Z2489,Z6863,Z2489,Z2489⟩⟩,⟨⟨(R u1 Z389 1),Z3735,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z5317,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1831,Z5852,Z1831,Z1831⟩,⟨(R u84 Z2701 84),Z7090,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4212 u102 102),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1355,Z5421,Z1355,Z1355⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6366,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7375,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3357,(R Z7748 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z796 76),Z4937,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1564,(R Z5611 u114 114),Z1564,Z1564⟩,⟨Z2402,Z6762,Z2402,Z2402⟩⟩,⟨⟨(R Z296 u102 102),Z3574,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1004 84),(R (R Z5044 u114 114) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1700 65),(R Z5745 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2567 54),Z6889,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z446,Z3793,Z446,Z446⟩,⟨(R u71 Z1172 71),Z5342,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u54 Z1927 54),Z5986,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7138,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z644,(R Z4397 u114 114),Z644,Z644⟩,⟨Z1381,Z5466,Z1381,Z1381⟩,⟨Z2131,Z6446,Z2131,Z2131⟩,⟨(R u121 Z3048 121),(R Z7448 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3422,Z7780,(R u1 Z43 1)⟩,⟨(R u1 Z827 1),(R Z4960 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1590,(R Z5642 u114 114),Z1590,Z1590⟩,⟨Z2428,(R Z6796 u28 28),Z2428,Z2428⟩⟩,⟨⟨(R u71 Z325 71),Z3619,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1020 84),(R Z5232 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5777 u114 114),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2644,(R Z6949 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u76 Z479 76),Z3854,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1222,(R Z5365 u102 102),Z1222,Z1222⟩,⟨(R u7 Z1995 7),Z6118,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2868,Z7181,Z2868,Z2868⟩⟩,⟨⟨Z680,(R Z4496 u100 100),Z680,Z680⟩,⟨Z1427,(R Z5507 u120 120),Z1427,Z1427⟩,⟨(R Z2212 u44 44),(R Z6546 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3200 126),(R Z7524 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3469,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z890 u20 20),(R Z4988 u120 120),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5671 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2450,(R Z6840 u28 28),Z2450,Z2450⟩⟩,⟨⟨(R u7 Z341 7),Z3665,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,(R Z5271 u114 114),Z1088,Z1088⟩,⟨Z1802,(R Z5815 u120 120),Z1802,Z1802⟩,⟨Z2663,Z7014,Z2663,Z2663⟩⟩,⟨⟨(R u76 Z525 76),Z3886,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1277 121),(R Z5391 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2036,Z6226,Z2036,Z2036⟩,⟨(R u57 Z2941 57),Z7273,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4561,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5541 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2271 108),Z6650,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3256,(R Z7595 u28 28),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3325,Z7716,(R u1 Z15 1)⟩,⟨Z768,(R Z4688 u114 114),Z768,Z768⟩,⟨(R u126 Z1542 126),(R (R Z5592 u100 100) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2344 u125 125),Z6737,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3525,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),Z5020,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1658,(R Z5725 u102 102),Z1658,Z1658⟩,⟨(R u108 Z2498 108),Z6869,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u1 Z398 1),Z3752,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),Z5325,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1842 u44 44),(R (R Z5860 u114 114) u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u117 Z2761 117),Z7102,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z599,(R Z4232 u114 114),Z599,Z599⟩,⟨(R Z1363 u28 28),Z5433,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2095 57),Z6390,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z7401 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,(R Z7753 u28 28),(R u65 Z31 65)⟩,⟨Z800,(R Z4941 u102 102),Z800,Z800⟩,⟨Z1577,(R Z5619 u114 114),Z1577,Z1577⟩,⟨Z2406,Z6772,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z308 7),Z3591,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1008 84),(R Z5054 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1706,(R Z5755 u114 114),Z1706,Z1706⟩,⟨(R Z2584 u58 58),Z6893,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z459,Z3818,Z459,Z459⟩,⟨Z1184,Z5350,Z1184,Z1184⟩,⟨(R u54 Z1934 54),Z6002,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2842,Z7150,Z2842,Z2842⟩⟩,⟨⟨Z650,Z4442,Z650,Z650⟩,⟨Z1387,Z5472,Z1387,Z1387⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6494 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7454,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3428,Z7801,(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R Z4968 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1595,Z5652,Z1595,Z1595⟩,⟨Z2433,Z6809,Z2433,Z2433⟩⟩,⟨⟨(R u71 Z329 71),Z3641,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,(R Z5244 u120 120),Z1044,Z1044⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R Z5786 u120 120),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2648,Z6966,Z2648,Z2648⟩⟩,⟨⟨Z484,Z3861,Z484,Z484⟩,⟨(R u57 Z1239 57),(R (R Z5370 u102 102) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2010 71),Z6138,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u54 Z2881 54),(R Z7217 u28 28),(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z686,(R Z4514 u102 102),Z686,Z686⟩,⟨(R u84 Z1431 84),Z5513,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2220 108),(R Z6566 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3206 126),Z7537,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3475,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),(R Z4992 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1633,(R (R Z5693 u100 100) u114 114),Z1633,Z1633⟩,⟨Z2454,(R Z6845 u28 28),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z361 71),Z3692,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,(R Z5279 u114 114),Z1108,Z1108⟩,⟨(R Z1813 u100 100),Z5821,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2667,Z7029,Z2667,Z2667⟩⟩,⟨⟨(R u76 Z573 76),(R Z3931 u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5400 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2044,Z6286,Z2044,Z2044⟩,⟨(R u121 Z2949 121),Z7298,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4578 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1481,Z5549,Z1481,Z1481⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6702,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z3260 u125 125),Z7625,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R Z7738 u28 28),(R u65 Z19 65)⟩,⟨(R Z779 u12 12),(R Z4700 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1547,(R Z5601 u102 102),Z1547,Z1547⟩,⟨(R u126 Z2377 126),Z6741,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z268,Z3548,Z268,Z268⟩,⟨Z969,(R Z5030 u114 114),Z969,Z969⟩,⟨(R u1 Z1672 1),(R (R Z5735 u102 102) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6877,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3757,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1149 7),Z5330,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1894 u53 53),Z5954,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7123,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z625,(R Z4289 u114 114),Z625,Z625⟩,⟨Z1368,(R Z5444 u100 100),Z1368,Z1368⟩,⟨(R u121 Z2115 121),(R Z6410 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),(R Z7424 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨Z35,Z3384,(R Z7762 u28 28),Z35⟩,⟨Z804,(R Z4946 u114 114),Z804,Z804⟩,⟨Z1581,Z5630,Z1581,Z1581⟩,⟨Z2411,Z6782,Z2411,Z2411⟩⟩,⟨⟨(R u7 Z316 7),Z3606,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1012 84),(R Z5202 u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1715,Z5766,Z1715,Z1715⟩,⟨Z2623,Z6898,Z2623,Z2623⟩⟩,⟨⟨(R Z464 u12 12),Z3825,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1205 u20 20),(R Z5354 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1977,Z6022,Z1977,Z1977⟩,⟨(R Z2849 u53 53),Z7158,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z654,(R (R Z4470 u100 100) u102 102),Z654,Z654⟩,⟨Z1391,(R Z5488 u114 114),Z1391,Z1391⟩,⟨(R u108 Z2177 108),Z6510,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7466,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3445,Z7810,(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z4976 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1601,(R (R (R Z5657 u100 100) u102 102) u114 114),Z1601,Z1601⟩,⟨Z2439,Z6816,Z2439,Z2439⟩⟩,⟨⟨(R u71 Z333 71),Z3647,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u117 Z1056 117),(R Z5258 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1770,Z5791,Z1770,Z1770⟩,⟨Z2655,Z6985,Z2655,Z2655⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨(R u57 Z1248 57),Z5375,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),Z6174,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,(R Z7249 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z699,(R (R Z4530 u102 102) u114 114),Z699,Z699⟩,⟨(R u84 Z1435 84),(R Z5530 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2224 108),Z6606,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3231,(R Z7568 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3495,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z917,(R Z5001 u100 100),Z917,Z917⟩,⟨Z1639,(R (R Z5699 u100 100) u120 120),Z1639,Z1639⟩,⟨(R (R Z2478 u46 46) u64 64),Z6849,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z3710,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1119,(R Z5298 u114 114),Z1119,Z1119⟩,⟨Z1817,(R Z5835 u120 120),Z1817,Z1817⟩,⟨Z2672,Z7046,Z2672,Z2672⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4074 u100 100),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1317,(R (R Z5405 u114 114) u120 120),Z1317,Z1317⟩,⟨Z2053,(R Z6310 u28 28),Z2053,Z2053⟩,⟨(R u121 Z2955 121),(R Z7333 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4619,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1490,Z5564,Z1490,Z1490⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6716,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u126 Z3293 126),(R Z7647 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3315 u120 120),(R Z7692 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4666,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1499 u125 125),(R Z5576 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6724,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3505,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z940 u20 20),(R Z5010 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1650,(R (R Z5711 u102 102) u114 114),Z1650,Z1650⟩,⟨(R u108 Z2486 108),Z6858,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 Z370 71),Z3719,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1128 u118 118),(R Z5310 u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1825,(R Z5844 u120 120),Z1825,Z1825⟩,⟨Z2683,(R Z7072 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4110 u120 120),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1339,(R Z5415 u120 120),Z1339,Z1339⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z6350,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2963 121),(R Z7359 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3352,(R Z7745 u28 28),(R u65 Z24 65)⟩,⟨(R u76 Z790 76),(R Z4934 u120 120),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1557,(R Z5607 u102 102),Z1557,Z1557⟩,⟨(R u126 Z2393 126),Z6756,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z290,Z3569,Z290,Z290⟩,⟨(R u84 Z1001 84),Z5040,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1694 65),(R (R Z5741 u102 102) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6886,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3764,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1167 71),Z5338,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u117 Z1914 117),Z5974,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7134 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z635,(R Z4359 u120 120),Z635,Z635⟩,⟨Z1376,(R Z5459 u102 102),Z1376,Z1376⟩,⟨(R u121 Z2125 121),Z6430,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3045 121),(R Z7445 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z7771,(R u1 Z40 1)⟩,⟨(R u1 Z821 1),Z4953,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1586,(R Z5638 u114 114),Z1586,Z1586⟩,⟨Z2425,Z6790,Z2425,Z2425⟩⟩,⟨⟨(R u71 Z321 71),Z3615,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1017 84),(R Z5219 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1734,Z5773,Z1734,Z1734⟩,⟨Z2640,Z6925,Z2640,Z2640⟩⟩,⟨⟨Z476,Z3837,Z476,Z476⟩,⟨(R u84 Z1213 84),(R Z5362 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1990 7),Z6094,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2864 117),Z7173,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4486 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1424,(R Z5498 u114 114),Z1424,Z1424⟩,⟨Z2207,(R Z6534 u28 28),Z2207,Z2207⟩,⟨(R u108 Z3114 108),(R Z7502 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨Z87,Z3454,Z7834,Z87⟩,⟨Z882,Z4983,Z882,Z882⟩,⟨Z1606,(R (R Z5666 u100 100) u114 114),Z1606,Z1606⟩,⟨Z2446,Z6832,Z2446,Z2446⟩⟩,⟨⟨(R u7 Z338 7),Z3658,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,(R (R Z5265 u102 102) u120 120),Z1077,Z1077⟩,⟨Z1789,(R (R Z5804 u114 114) u120 120),Z1789,Z1789⟩,⟨Z2660,Z7002,Z2660,Z2660⟩⟩,⟨⟨Z519,Z3882,Z519,Z519⟩,⟨(R u121 Z1271 121),(R Z5384 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2024,Z6202,Z2024,Z2024⟩,⟨(R Z2903 u64 64),Z7258,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z704,(R (R Z4542 u102 102) u120 120),Z704,Z704⟩,⟨Z1447,(R Z5537 u102 102),Z1447,Z1447⟩,⟨Z2234,Z6630,Z2234,Z2234⟩,⟨Z3246,(R Z7591 u28 28),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,Z7698,(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R (R Z4683 u114 114) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1536 126),(R (R Z5587 u100 100) u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2334,Z6733,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3521,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),Z5016,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1655,(R Z5718 u102 102),Z1655,Z1655⟩,⟨(R u108 Z2491 108),Z6864,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u1 Z392 1),Z3737,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),Z5320,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1834,(R (R Z5854 u114 114) u120 120),Z1834,Z1834⟩,⟨(R (R (R Z2713 u100 100) u114 114) u120 120),(R Z7097 u28 28),(R (R (R Z2713 u100 100) u114 114) u120 120),(R (R (R Z2713 u100 100) u114 114) u120 120)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4214,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1358,(R Z5425 u114 114),Z1358,Z1358⟩,⟨(R u57 Z2086 57),Z6370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7378,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3359,(R Z7749 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z797 76),Z4938,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1566,(R Z5614 u120 120),Z1566,Z1566⟩,⟨Z2403,Z6764,Z2403,Z2403⟩⟩,⟨⟨(R u7 Z304 7),Z3575,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1005 84),(R Z5045 u114 114),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u65 Z1701 65),(R Z5746 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u54 Z2573 54),Z6890,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z450,Z3794,Z450,Z450⟩,⟨(R u71 Z1174 71),Z5344,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1928,(R Z5990 u28 28),Z1928,Z1928⟩,⟨Z2825,Z7140,Z2825,Z2825⟩⟩,⟨⟨Z646,(R Z4409 u120 120),Z646,Z646⟩,⟨Z1384,(R Z5467 u114 114),Z1384,Z1384⟩,⟨Z2136,Z6474,Z2136,Z2136⟩,⟨(R u121 Z3055 121),(R Z7450 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3424,Z7789,(R u1 Z44 1)⟩,⟨(R u65 Z840 65),Z4964,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1591,(R Z5644 u120 120),Z1591,Z1591⟩,⟨Z2429,Z6798,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z326 71),Z3620,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1021 84),(R Z5236 u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5778 u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2645,Z6954,Z2645,Z2645⟩⟩,⟨⟨(R u76 Z480 76),Z3858,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1225 84),(R Z5366 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1996 7),Z6126,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2869,(R Z7192 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z681,(R (R Z4502 u100 100) u120 120),Z681,Z681⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5508,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2214 u44 44),(R Z6550 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3202 126),(R Z7526 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3470,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),Z4989,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5677 u100 100) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2451,(R Z6841 u28 28),Z2451,Z2451⟩⟩,⟨⟨(R u7 Z342 7),Z3670,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u54 Z1089 54),Z5272,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1803,(R Z5817 u114 114),Z1803,Z1803⟩,⟨Z2664,Z7017,Z2664,Z2664⟩⟩,⟨⟨(R u76 Z526 76),Z3915,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1279 121),(R Z5394 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2038,Z6242,Z2038,Z2038⟩,⟨(R u57 Z2945 57),Z7275,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4563,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5544,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6666,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3257,(R Z7596 u28 28),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3326,(R Z7733 u28 28),(R u1 Z16 1)⟩,⟨Z773,(R Z4689 u114 114),Z773,Z773⟩,⟨(R u126 Z1544 126),(R (R Z5595 u100 100) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2345 u125 125),(R Z6738 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3545,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),(R Z5023 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1659,(R (R Z5726 u102 102) u114 114),Z1659,Z1659⟩,⟨(R u108 Z2499 108),Z6872,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u1 Z402 1),Z3753,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),Z5326,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1844 u44 44),(R (R Z5861 u114 114) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u117 Z2764 117),(R Z7118 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z609,(R Z4242 u120 120),Z609,Z609⟩,⟨(R Z1364 u28 28),Z5436,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2097 57),Z6394,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),Z7404,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,(R Z7754 u28 28),(R u65 Z32 65)⟩,⟨(R u76 Z801 76),Z4942,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1578,(R Z5622 u120 120),Z1578,Z1578⟩,⟨Z2407,Z6774,Z2407,Z2407⟩⟩,⟨⟨(R u7 Z312 7),Z3593,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1009 84),(R Z5055 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1712,(R Z5758 u120 120),Z1712,Z1712⟩,⟨Z2613,Z6894,Z2613,Z2613⟩⟩,⟨⟨Z460,Z3821,Z460,Z460⟩,⟨Z1191,Z5351,Z1191,Z1191⟩,⟨(R u54 Z1936 54),Z6006,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2843,Z7153,Z2843,Z2843⟩⟩,⟨⟨Z651,(R Z4445 u114 114),Z651,Z651⟩,⟨Z1388,(R Z5475 u114 114),Z1388,Z1388⟩,⟨(R (R Z2161 u46 46) u58 58),Z6498,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7459,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3430,Z7803,(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4969,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1597,(R (R Z5654 u100 100) u102 102),Z1597,Z1597⟩,⟨Z2435,Z6810,Z2435,Z2435⟩⟩,⟨⟨(R u71 Z330 71),Z3642,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1046 u53 53),Z5245,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1765,(R Z5787 u120 120),Z1765,Z1765⟩,⟨Z2649,(R Z6972 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z486,Z3862,Z486,Z486⟩,⟨(R u57 Z1242 57),(R Z5371 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2012 71),Z6142,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u54 Z2882 54),Z7220,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z689,(R Z4526 u102 102),Z689,Z689⟩,⟨(R u76 Z1432 76),Z5514,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 Z2221 108),Z6570,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3209 126),Z7541,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),(R Z4995 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1635,(R (R (R Z5695 u100 100) u114 114) u120 120),Z1635,Z1635⟩,⟨Z2463,(R Z6846 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z362 71),Z3696,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1110,(R Z5292 u114 114),Z1110,Z1110⟩,⟨(R Z1814 u100 100),(R (R Z5825 u114 114) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2668,Z7030,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z574 76),Z3935,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5401,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2047,Z6294,Z2047,Z2047⟩,⟨(R u121 Z2951 121),Z7300,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4594,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,Z5550,Z1484,Z1484⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6710,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3261 u125 125),(R Z7633 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R Z7740 u28 28),(R u65 Z20 65)⟩,⟨(R Z780 u12 12),(R Z4724 u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1553,(R (R Z5602 u102 102) u114 114),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z6743,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z269,Z3550,Z269,Z269⟩,⟨(R u84 Z997 84),(R Z5033 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1674 1),(R Z5736 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2521 57),Z6881,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3759,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),Z5332,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1895 u53 53),Z5958,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7128 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z628,Z4306,Z628,Z628⟩,⟨Z1369,(R Z5453 u100 100),Z1369,Z1369⟩,⟨(R u121 Z2117 121),Z6414,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z7427,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R Z7766 u28 28),(R u1 Z36 1)⟩,⟨Z808,Z4947,Z808,Z808⟩,⟨Z1582,(R Z5632 u114 114),Z1582,Z1582⟩,⟨Z2412,(R Z6783 u28 28),Z2412,Z2412⟩⟩,⟨⟨(R u7 Z317 7),Z3609,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1013 84),(R Z5205 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1723,Z5767,Z1723,Z1723⟩,⟨Z2625,Z6899,Z2625,Z2625⟩⟩,⟨⟨(R u76 Z467 76),Z3829,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1206,(R Z5355 u100 100),Z1206,Z1206⟩,⟨(R u7 Z1981 7),Z6026,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2850,Z7164,Z2850,Z2850⟩⟩,⟨⟨Z657,(R Z4473 u100 100),Z657,Z657⟩,⟨Z1392,(R Z5491 u120 120),Z1392,Z1392⟩,⟨Z2187,Z6514,Z2187,Z2187⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7469,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,Z7815,(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4977,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1602,(R (R (R Z5660 u100 100) u102 102) u120 120),Z1602,Z1602⟩,⟨Z2440,Z6821,Z2440,Z2440⟩⟩,⟨⟨Z334,Z3649,Z334,Z334⟩,⟨(R u117 Z1058 117),(R Z5259 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1773,(R Z5793 u120 120),Z1773,Z1773⟩,⟨Z2656,(R Z6993 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R Z514 u12 12),Z3868,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1250 57),(R Z5376 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2019 71),Z6178,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u54 Z2890 54),(R Z7250 u28 28),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z700,(R (R Z4531 u102 102) u114 114),Z700,Z700⟩,⟨(R u76 Z1436 76),(R Z5532 u102 102),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2226,Z6610,Z2226,Z2226⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7578 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3498,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z928,(R Z5002 u102 102),Z928,Z928⟩,⟨Z1640,(R Z5700 u100 100),Z1640,Z1640⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6851,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z3712,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1124 u118 118),(R (R Z5300 u114 114) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1819,(R Z5836 u120 120),Z1819,Z1819⟩,⟨Z2674,Z7048,Z2674,Z2674⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4080 u102 102),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1322,(R Z5406 u114 114),Z1322,Z1322⟩,⟨Z2054,Z6318,Z2054,Z2054⟩,⟨(R u121 Z2956 121),(R Z7343 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4649 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1495 u125 125),(R Z5569 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2295,Z6717,Z2295,Z2295⟩,⟨(R u126 Z3294 126),Z7668,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R Z7694 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z4676 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1530 126),(R Z5584 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6726,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3506,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z941 u20 20),Z5013,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1652,(R (R Z5714 u102 102) u120 120),Z1652,Z1652⟩,⟨(R u108 Z2487 108),Z6860,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z386,Z3722,Z386,Z386⟩,⟨Z1129,Z5313,Z1129,Z1129⟩,⟨Z1828,Z5846,Z1828,Z1828⟩,⟨(R Z2689 u20 20),Z7075,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4114,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1340,(R Z5416 u120 120),Z1340,Z1340⟩,⟨(R (R Z2080 u102 102) u120 120),Z6358,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7368,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3353,(R Z7746 u28 28),(R u65 Z25 65)⟩,⟨Z794,Z4935,Z794,Z794⟩,⟨Z1558,Z5609,Z1558,Z1558⟩,⟨(R Z2396 u102 102),Z6757,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z294,Z3570,Z294,Z294⟩,⟨(R u84 Z1002 84),Z5041,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1695 65),(R (R Z5742 u102 102) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6887,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z436,Z3776,Z436,Z436⟩,⟨(R u71 Z1169 71),Z5339,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1919 u102 102),Z5978,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7135 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z637,Z4372,Z637,Z637⟩,⟨Z1378,(R (R Z5461 u102 102) u120 120),Z1378,Z1378⟩,⟨(R u121 Z2126 121),Z6438,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),(R Z7446 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,Z7774,(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z4956,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1588,(R (R Z5640 u114 114) u120 120),Z1588,Z1588⟩,⟨Z2426,Z6791,Z2426,Z2426⟩⟩,⟨⟨(R u71 Z322 71),Z3616,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1018 84),(R Z5224 u102 102),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1735,(R Z5774 u114 114),Z1735,Z1735⟩,⟨Z2642,(R Z6936 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u76 Z477 76),Z3839,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1219 84),(R Z5363 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1992 7),Z6098,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2865 117),(R Z7178 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4490 u100 100) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 Z1425 84),(R Z5500 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2209,(R Z6538 u28 28),Z2209,Z2209⟩,⟨(R u108 Z3117 108),(R Z7512 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨Z88,Z3456,Z7835,Z88⟩,⟨(R Z885 u20 20),Z4984,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1614,(R (R Z5669 u100 100) u120 120),Z1614,Z1614⟩,⟨Z2448,Z6834,Z2448,Z2448⟩⟩,⟨⟨(R u7 Z339 7),Z3661,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,(R Z5266 u102 102),Z1079,Z1079⟩,⟨Z1790,(R Z5806 u114 114),Z1790,Z1790⟩,⟨Z2661,Z7004,Z2661,Z2661⟩⟩,⟨⟨(R u76 Z522 76),Z3883,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1274 121),(R Z5387 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2030,Z6206,Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z7265,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z705,(R (R Z4543 u102 102) u120 120),Z705,Z705⟩,⟨Z1461,(R (R Z5539 u102 102) u120 120),Z1461,Z1461⟩,⟨Z2241,Z6642,Z2241,Z2241⟩,⟨Z3254,(R Z7592 u28 28),Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3322,Z7707,(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R (R Z4684 u114 114) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1539 126),(R Z5590 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2336,Z6734,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3522,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),(R Z5018 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1656,(R (R Z5719 u102 102) u114 114),Z1656,Z1656⟩,⟨(R u108 Z2493 108),Z6866,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u1 Z395 1),Z3739,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1139 7),(R Z5321 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1837,(R Z5855 u114 114),Z1837,Z1837⟩,⟨(R u117 Z2757 117),Z7099,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4218,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1361,(R Z5428 u120 120),Z1361,Z1361⟩,⟨(R u57 Z2089 57),Z6374,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z7381,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R Z7751 u28 28),(R u65 Z29 65)⟩,⟨Z798,Z4939,Z798,Z798⟩,⟨Z1569,Z5615,Z1569,Z1569⟩,⟨Z2404,(R Z6769 u28 28),Z2404,Z2404⟩⟩,⟨⟨(R u7 Z305 7),Z3579,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1006 84),(R Z5046 u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u65 Z1703 65),(R (R Z5750 u102 102) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R Z6891 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z457,Z3795,Z457,Z457⟩,⟨(R u71 Z1175 71),(R Z5346 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u54 Z1930 54),Z5994,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2830,Z7145,Z2830,Z2830⟩⟩,⟨⟨Z647,(R Z4422 u100 100),Z647,Z647⟩,⟨Z1385,(R Z5470 u120 120),Z1385,Z1385⟩,⟨Z2145,Z6482,Z2145,Z2145⟩,⟨(R u121 Z3056 121),(R Z7451 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3425,Z7798,(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z4965,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1592,(R Z5650 u120 120),Z1592,Z1592⟩,⟨Z2430,Z6801,Z2430,Z2430⟩⟩,⟨⟨(R u71 Z327 71),Z3633,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1022 84),Z5240,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5780 u120 120),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2646,(R Z6961 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u76 Z482 76),Z3859,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1232 u120 120),(R (R Z5367 u102 102) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1997 7),(R Z6130 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2876 u120 120),Z7193,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z683,(R Z4506 u100 100),Z683,Z683⟩,⟨(R u84 Z1429 84),(R Z5510 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2216 108),(R Z6558 u28 28),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u126 Z3203 126),(R Z7528 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3471,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),Z4990,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5686 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2452,(R Z6842 u28 28),Z2452,Z2452⟩⟩,⟨⟨(R u7 Z343 7),Z3689,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,(R Z5274 u120 120),Z1103,Z1103⟩,⟨Z1805,Z5818,Z1805,Z1805⟩,⟨Z2665,Z7020,Z2665,Z2665⟩⟩,⟨⟨(R u76 Z529 76),Z3923,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1280 121),Z5396,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2041,Z6250,Z2041,Z2041⟩,⟨(R u57 Z2947 57),Z7276,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4565 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1475,(R Z5545 u114 114),Z1475,Z1475⟩,⟨(R u108 Z2274 108),Z6670,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3258 u125 125),Z7607,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3328,(R Z7734 u28 28),(R u1 Z17 1)⟩,⟨Z774,(R Z4698 u120 120),Z774,Z774⟩,⟨(R u126 Z1545 126),(R Z5598 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2346 u125 125),Z6739,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3546,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R Z5026 u120 120),Z958,Z958⟩,⟨(R u1 Z1663 1),(R (R Z5729 u102 102) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2504,Z6875,Z2504,Z2504⟩⟩,⟨⟨(R u65 Z418 65),Z3754,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1146 7),Z5327,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1871,(R Z5866 u120 120),Z1871,Z1871⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7120,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z620,Z4246,Z620,Z620⟩,⟨(R Z1365 u28 28),(R Z5437 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2100 57),Z6398,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),(R Z7413 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,(R Z7760 u28 28),(R u65 Z33 65)⟩,⟨(R u76 Z802 76),Z4944,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1579,Z5625,Z1579,Z1579⟩,⟨Z2408,Z6777,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z314 7),Z3595,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1010 84),Z5056,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1713,Z5761,Z1713,Z1713⟩,⟨Z2619,Z6895,Z2619,Z2619⟩⟩,⟨⟨(R Z461 u12 12),Z3823,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1197,(R (R Z5352 u100 100) u102 102),Z1197,Z1197⟩,⟨Z1937,Z6010,Z1937,Z1937⟩,⟨(R Z2847 u53 53),Z7155,(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨Z652,Z4461,Z652,Z652⟩,⟨Z1389,(R Z5478 u120 120),Z1389,Z1389⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6502,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3060 121),Z7461,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3441,Z7806,(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4971,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1598,(R (R Z5655 u100 100) u102 102),Z1598,Z1598⟩,⟨Z2437,Z6811,Z2437,Z2437⟩⟩,⟨⟨(R u71 Z331 71),Z3644,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1049 u53 53),(R (R Z5247 u100 100) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1767,Z5788,Z1767,Z1767⟩,⟨Z2651,Z6975,Z2651,Z2651⟩⟩,⟨⟨Z491,Z3863,Z491,Z491⟩,⟨(R u57 Z1244 57),(R Z5372 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2013 71),Z6150,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2884,Z7241,Z2884,Z2884⟩⟩,⟨⟨Z693,(R Z4528 u102 102),Z693,Z693⟩,⟨Z1433,(R Z5515 u114 114),Z1433,Z1433⟩,⟨(R u108 Z2222 108),Z6594,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7547,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,(R (R Z4996 u100 100) u114 114),Z907,Z907⟩,⟨Z1637,(R (R Z5696 u100 100) u114 114),Z1637,Z1637⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6847 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z3707,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R Z5295 u120 120),Z1114,Z1114⟩,⟨(R Z1815 u100 100),(R Z5826 u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,(R Z7043 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z3939,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5402,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2048,Z6298,Z2048,Z2048⟩,⟨(R u121 Z2952 121),(R Z7310 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4610 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R Z5553 u114 114),Z1485,Z1485⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6713,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R Z3263 u125 125),Z7636,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R Z7741 u28 28),(R u65 Z21 65)⟩,⟨(R Z783 u12 12),Z4921,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1554,(R Z5603 u102 102),Z1554,Z1554⟩,⟨(R u126 Z2384 126),Z6745,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z270,Z3563,Z270,Z270⟩,⟨(R u84 Z998 84),Z5035,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1675 1),(R Z5737 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2522 57),Z6883,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3760,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z5333,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1897 u53 53),Z5962,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7129 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z629,(R Z4322 u100 100),Z629,Z629⟩,⟨Z1372,(R Z5454 u102 102),Z1372,Z1372⟩,⟨(R u121 Z2119 121),Z6418,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),(R Z7434 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,(R Z7767 u28 28),(R u1 Z37 1)⟩,⟨Z811,(R Z4949 u120 120),Z811,Z811⟩,⟨Z1583,Z5633,Z1583,Z1583⟩,⟨Z2413,Z6785,Z2413,Z2413⟩⟩,⟨⟨(R u71 Z318 71),Z3611,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1014 84),Z5206,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1724,(R Z5768 u114 114),Z1724,Z1724⟩,⟨Z2626,Z6900,Z2626,Z2626⟩⟩,⟨⟨(R u76 Z469 76),Z3830,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1207 u20 20),(R Z5356 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1984 7),Z6030,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2851 u53 53),Z7165,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z663,(R Z4474 u100 100),Z663,Z663⟩,⟨Z1421,Z5492,Z1421,Z1421⟩,⟨Z2189,Z6522,Z2189,Z2189⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7472,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3449,Z7824,(R u65 Z69 65)⟩,⟨Z859,Z4978,Z859,Z859⟩,⟨Z1603,(R (R Z5661 u100 100) u102 102),Z1603,Z1603⟩,⟨Z2441,Z6822,Z2441,Z2441⟩⟩,⟨⟨(R u7 Z335 7),Z3651,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1067 117),(R Z5260 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1779,(R Z5796 u114 114),Z1779,Z1779⟩,⟨Z2657,(R Z6994 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R Z515 u12 12),Z3875,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5379 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2021 71),Z6182,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u54 Z2891 54),(R Z7252 u28 28),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z701,(R (R Z4532 u102 102) u114 114),Z701,Z701⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5533 u102 102),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2230,Z6618,Z2230,Z2230⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7588 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3500,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z932,(R Z5005 u102 102),Z932,Z932⟩,⟨Z1642,(R (R Z5705 u100 100) u120 120),Z1642,Z1642⟩,⟨(R u108 Z2481 108),Z6854,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 Z367 71),Z3713,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1125 u118 118),(R Z5301 u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1821,(R Z5838 u114 114),Z1821,Z1821⟩,⟨Z2677,Z7051,Z2677,Z2677⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4086,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1331,(R Z5407 u114 114),Z1331,Z1331⟩,⟨Z2055,Z6322,Z2055,Z2055⟩,⟨(R u121 Z2957 121),(R Z7354 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4650 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1496 u125 125),Z5570,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2310,Z6719,Z2310,Z2310⟩,⟨(R u126 Z3302 126),Z7680,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,(R Z7695 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),(R (R Z4681 u114 114) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1533 126),(R Z5585 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2325,Z6731,Z2325,Z2325⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3517,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),Z5014,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1653,(R Z5715 u102 102),Z1653,Z1653⟩,⟨Z2488,Z6861,Z2488,Z2488⟩⟩,⟨⟨Z387,Z3733,Z387,Z387⟩,⟨(R u7 Z1132 7),Z5314,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1830,(R Z5851 u120 120),Z1830,Z1830⟩,⟨(R Z2691 u20 20),Z7077,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4209 u102 102),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1341,Z5417,Z1341,Z1341⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6362 u28 28),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7372,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3355,(R Z7747 u28 28),(R u65 Z26 65)⟩,⟨(R u76 Z795 76),Z4936,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1560,Z5610,Z1560,Z1560⟩,⟨Z2401,Z6759,Z2401,Z2401⟩⟩,⟨⟨(R Z295 u102 102),Z3572,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1003 84),(R Z5042 u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1698 65),(R (R Z5744 u102 102) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6888,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z440,Z3789,Z440,Z440⟩,⟨(R u71 Z1171 71),(R Z5341 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1925,Z5982,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7136 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z641,(R Z4374 u100 100),Z641,Z641⟩,⟨Z1379,Z5465,Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z6442,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3047 121),(R Z7447 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3415,Z7777,(R u1 Z42 1)⟩,⟨(R u1 Z825 1),Z4959,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1589,(R Z5641 u114 114),Z1589,Z1589⟩,⟨Z2427,Z6794,Z2427,Z2427⟩⟩,⟨⟨(R u71 Z324 71),Z3618,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1019 84),(R Z5229 u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R Z5776 u114 114) u120 120),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2643,Z6939,Z2643,Z2643⟩⟩,⟨⟨(R u76 Z478 76),Z3840,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1220 84),(R Z5364 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1993 7),Z6102,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2866 117),Z7179,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z679,(R Z4494 u100 100),Z679,Z679⟩,⟨(R u76 Z1426 76),Z5502,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2210 u44 44),(R Z6542 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3119,(R Z7523 u28 28),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3458,Z7846,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),(R Z4985 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5670 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2449,(R Z6839 u28 28),Z2449,Z2449⟩⟩,⟨⟨(R u7 Z340 7),Z3663,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,(R Z5267 u102 102),Z1082,Z1082⟩,⟨Z1791,(R Z5808 u120 120),Z1791,Z1791⟩,⟨Z2662,Z7007,Z2662,Z2662⟩⟩,⟨⟨(R u76 Z523 76),Z3885,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1276 121),Z5390,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2035,Z6214,Z2035,Z2035⟩,⟨(R u57 Z2940 57),Z7267,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4544 u102 102) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5540 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2269 108),Z6646,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3255,(R Z7594 u28 28),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3323,Z7713,(R u1 Z14 1)⟩,⟨Z758,(R Z4686 u114 114),Z758,Z758⟩,⟨(R u126 Z1541 126),(R Z5591 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),Z6735,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3524,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),Z5019,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1657,(R (R Z5722 u102 102) u120 120),Z1657,Z1657⟩,⟨(R u108 Z2497 108),Z6867,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u1 Z396 1),Z3750,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1141 7),(R Z5324 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1839 u44 44),(R Z5856 u114 114),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u117 Z2758 117),Z7100,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4230 u114 114),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1362 u28 28),Z5429,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2091 57),Z6382,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3019 57),Z7390,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R Z7752 u28 28),(R u65 Z30 65)⟩,⟨Z799,(R Z4940 u100 100),Z799,Z799⟩,⟨Z1574,Z5616,Z1574,Z1574⟩,⟨Z2405,Z6771,Z2405,Z2405⟩⟩,⟨⟨(R u7 Z306 7),Z3589,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1007 84),(R Z5048 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1704 65),(R (R Z5751 u102 102) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2579 54),Z6892,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z458,Z3799,Z458,Z458⟩,⟨Z1182,(R Z5349 u120 120),Z1182,Z1182⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨Z2834,Z7147,Z2834,Z2834⟩⟩,⟨⟨Z649,(R Z4425 u102 102),Z649,Z649⟩,⟨Z1386,Z5471,Z1386,Z1386⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6486,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3057 121),(R Z7452 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3427,Z7800,(R u65 Z62 65)⟩,⟨(R u65 Z845 65),Z4966,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1594,(R Z5651 u120 120),Z1594,Z1594⟩,⟨Z2431,(R Z6808 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u71 Z328 71),Z3635,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,(R Z5241 u114 114),Z1023,Z1023⟩,⟨(R (R Z1763 u102 102) u114 114),Z5781,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2647,Z6964,Z2647,Z2647⟩⟩,⟨⟨Z483,Z3860,Z483,Z483⟩,⟨Z1235,(R Z5368 u102 102),Z1235,Z1235⟩,⟨(R u71 Z2007 71),Z6134,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u54 Z2879 54),Z7195,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z684,(R Z4510 u100 100),Z684,Z684⟩,⟨(R u76 Z1430 76),Z5511,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2217 108),(R Z6562 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3205 126),(R Z7530 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3472,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R (R Z4991 u100 100) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5687 u100 100) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2453,(R Z6843 u28 28),Z2453,Z2453⟩⟩,⟨⟨(R u7 Z344 7),Z3691,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,Z5275,Z1105,Z1105⟩,⟨Z1808,(R Z5820 u120 120),Z1808,Z1808⟩,⟨Z2666,Z7028,Z2666,Z2666⟩⟩,⟨⟨Z545,(R Z3927 u100 100),Z545,Z545⟩,⟨Z1282,(R Z5397 u114 114),Z1282,Z1282⟩,⟨Z2042,(R Z6254 u28 28),Z2042,Z2042⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7297 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4566 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1476,(R Z5548 u120 120),Z1476,Z1476⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6682,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R Z3259 u125 125),Z7613,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R Z7736 u28 28),(R u1 Z18 1)⟩,⟨Z778,(R Z4699 u120 120),Z778,Z778⟩,⟨(R u126 Z1546 126),(R Z5599 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2347 u125 125),Z6740,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z247,Z3547,Z247,Z247⟩,⟨Z961,Z5029,Z961,Z961⟩,⟨(R u1 Z1666 1),(R (R Z5732 u102 102) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6876,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z421 65),Z3756,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1148 7),(R Z5329 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1893,(R Z5867 u120 120),Z1893,Z1893⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7121,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z621,(R Z4266 u100 100),Z621,Z621⟩,⟨(R Z1366 u28 28),Z5441,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2112 121),Z6406,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3029 57),Z7416,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R Z7761 u28 28),(R u65 Z34 65)⟩,⟨(R u76 Z803 76),Z4945,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1580,(R Z5626 u114 114),Z1580,Z1580⟩,⟨Z2409,Z6780,Z2409,Z2409⟩⟩,⟨⟨(R u7 Z315 7),Z3596,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1011 84),(R Z5197 u102 102),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1714,(R Z5765 u120 120),Z1714,Z1714⟩,⟨Z2620,Z6896,Z2620,Z2620⟩⟩,⟨⟨(R Z462 u12 12),Z3824,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1203 u20 20),(R Z5353 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u54 Z1940 54),Z6018,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2848 u53 53),Z7156,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z653,Z4467,Z653,Z653⟩,⟨Z1390,Z5480,Z1390,Z1390⟩,⟨(R u108 Z2164 108),Z6506,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,Z7463,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3443,Z7809,(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R Z4973 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1600,(R (R Z5656 u100 100) u102 102),Z1600,Z1600⟩,⟨Z2438,Z6813,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z332 71),Z3645,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u117 Z1053 117),(R (R Z5252 u100 100) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1768,(R Z5790 u114 114),Z1768,Z1768⟩,⟨Z2652,(R Z6982 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z493,Z3864,Z493,Z493⟩,⟨(R u57 Z1245 57),Z5374,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2016 71),Z6162,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2885,Z7246,Z2885,Z2885⟩⟩,⟨⟨Z695,(R (R Z4529 u102 102) u114 114),Z695,Z695⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5519,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u108 Z2223 108),Z6602,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3211,Z7559,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨(R Z915 u114 114),(R (R Z4999 u100 100) u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1638,(R (R Z5697 u100 100) u114 114),Z1638,Z1638⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6848,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z3708,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1116,Z5297,Z1116,Z1116⟩,⟨(R Z1816 u100 100),(R Z5827 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2671,Z7045,Z2671,Z2671⟩⟩,⟨⟨(R u76 Z577 76),Z3947,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5403 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2052,Z6306,Z2052,Z2052⟩,⟨(R u121 Z2953 121),(R Z7322 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4614,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,(R Z5556 u120 120),Z1487,Z1487⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6715,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u126 Z3291 126),(R Z7645 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R Z7742 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),Z4928,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1555,(R (R Z5605 u102 102) u120 120),Z1555,Z1555⟩,⟨(R u126 Z2386 126),Z6746,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z285,Z3564,Z285,Z285⟩,⟨(R u84 Z999 84),(R Z5036 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1689 65),(R (R Z5738 u102 102) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6884,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3762,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),(R Z5334 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u117 Z1909 117),Z5966,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7130 u28 28),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z631,Z4342,Z631,Z631⟩,⟨Z1374,(R Z5455 u102 102),Z1374,Z1374⟩,⟨(R u121 Z2121 121),Z6422,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3033 57),Z7437,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,(R Z7768 u28 28),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4950,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1584,(R Z5635 u120 120),Z1584,Z1584⟩,⟨Z2423,Z6786,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z319 71),Z3613,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1015 84),(R Z5211 u102 102),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1726,(R Z5771 u120 120),Z1726,Z1726⟩,⟨Z2632,Z6910,Z2632,Z2632⟩⟩,⟨⟨Z472,Z3833,Z472,Z472⟩,⟨(R u84 Z1209 84),(R (R Z5357 u100 100) u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1986 7),Z6046,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2862 117),Z7166,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4475 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),(R Z5494 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2200,Z6526,Z2200,Z2200⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7481,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,Z7825,(R u65 Z70 65)⟩,⟨Z864,(R Z4979 u100 100),Z864,Z864⟩,⟨Z1604,(R Z5664 u100 100),Z1604,Z1604⟩,⟨Z2443,Z6824,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z336 7),Z3653,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1070,(R Z5261 u102 102),Z1070,Z1070⟩,⟨Z1787,(R Z5799 u120 120),Z1787,Z1787⟩,⟨Z2658,(R Z6995 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R Z517 u12 12),Z3880,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1268 121),Z5381,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),Z6190,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u54 Z2894 54),(R Z7254 u28 28),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z702,(R Z4535 u102 102),Z702,Z702⟩,⟨(R u84 Z1438 84),(R Z5535 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2232,Z6622,Z2232,Z2232⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7589 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3501,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z935,(R (R Z5006 u102 102) u114 114),Z935,Z935⟩,⟨Z1643,(R (R Z5706 u100 100) u120 120),Z1643,Z1643⟩,⟨Z2482,Z6856,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z368 71),Z3715,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1126 u118 118),(R Z5302 u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1822,(R (R Z5840 u114 114) u120 120),Z1822,Z1822⟩,⟨Z2678,(R Z7058 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u76 Z583 76),Z4089,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1336,(R Z5409 u120 120),Z1336,Z1336⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z6330,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u121 Z2961 121),(R Z7355 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4654,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1497 u125 125),(R (R Z5574 u114 114) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6721 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3303 126),(R Z7689 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36280 ok36280)
