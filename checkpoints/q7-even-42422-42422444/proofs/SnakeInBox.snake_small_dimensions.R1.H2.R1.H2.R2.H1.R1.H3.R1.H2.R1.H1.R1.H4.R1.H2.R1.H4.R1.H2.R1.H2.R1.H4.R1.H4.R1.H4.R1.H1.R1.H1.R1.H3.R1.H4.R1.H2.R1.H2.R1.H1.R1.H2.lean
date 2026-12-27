import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s32893 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 53330676293661) (lf 7379508371979579588652) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 16443064362) (lf 5033746499) (lf 5033746499)) (lf 1876069)) (node (node (lf 9740205143287027277830) (lf 3482023) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127005875298467) (lf 8043645207327418089526) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 8781587002582412951560) (lf 14564270279) (lf 14564270279)) (lf 15906726061)) (node (node (lf 11879587985) (lf 900825483422728199) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 1117002667207360584) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078771728) (lf 7305604289999667413014) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007269)) (node (node (lf 48930482233365) (lf 900803496814116888) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802505322647) (lf 1103489669972656136) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622395033) (lf 108862791794726) (lf 123709622395033) (lf 123709622395033)) (lf 3326217))) (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079184) (lf 8043681230626878980140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1459221259480481796) (lf 16443441240) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13208400242012121219110)) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 12214845494) (lf 11611234467) (lf 11611234467)) (node (lf 12175328519691862294538) (lf 90169349013516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 69826438324303)) (node (node (lf 14161207443) (lf 109960223506504) (lf 14161207443) (lf 14161207443)) (node (lf 12953460911) (lf 125359358771296) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 7969876227838769135638) (lf 6107619411) (lf 6107619411)) (lf 16577781975)) (node (node (lf 720660063086346376) (lf 1035911485635477528) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466222563482) (lf 1103469879568367636) (lf 104466222563482) (lf 104466222563482)) (node (lf 120410617757850) (lf 7674737340853250474026) (lf 120410617757850) (lf 120410617757850)) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1035922480751755308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 1103500669518282826) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175128777)) (node (node (lf 1187975) (lf 1008889888475185176) (lf 1187975) (lf 1187975)) (node (lf 1351106279510409228) (lf 8633977051981774651456) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027366541) (lf 8781623033578455236620) (lf 14027366541) (lf 14027366541)) (lf 202317723713616)) (node (node (lf 98966248267922) (lf 16644104312) (lf 98966248267922) (lf 98966248267922)) (node (lf 3691405347) (lf 136355146301546) (lf 3691405347) (lf 3691405347)) (node (lf 14564384979) (lf 114359544709146) (lf 14564384979) (lf 14564384979)) (lf 2007229)) (node (node (lf 18143888236557) (lf 864791188308672540) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 1103490770423824406) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 119861130412190) (lf 130854635290686) (lf 119861130412190) (lf 119861130412190)) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3506533) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 119858847760436) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 93467615510536) (lf 44535120453641) (lf 44535120453641)) (lf 1630363545428901930)) (node (node (lf 2214731789) (lf 11543085067) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 117661166649416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 7674593213570546450452) (lf 14027448519) (lf 14027448519)) (lf 811091)) (node (node (lf 118209782161559) (lf 900803493189877784) (lf 118209782161559) (lf 118209782161559)) (node (lf 99517816152213) (lf 9150666049822886068324) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 93469494558756) (lf 53332287348761) (lf 53332287348761)) (lf 3227907)) (node (node (lf 10805829783) (lf 15033171996) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 16443015204) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 7674737351848366751806) (lf 6913040483) (lf 6913040483)) (lf 3309867)))) (node (node (node (node (lf 548869) (lf 3309887) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 100067101294636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235326147) (lf 1103486374122078256) (lf 15235326147) (lf 15235326147)) (lf 1603336999258325028)) (node (node (lf 110511187435657) (lf 3424627) (lf 110511187435657) (lf 110511187435657)) (node (lf 1368229) (lf 8486403093894271664182) (lf 1368229) (lf 1368229)) (node (lf 114912455598217) (lf 7674512144379207122956) (lf 114912455598217) (lf 114912455598217)) (lf 1941733)) (node (node (lf 1204243) (lf 12886040640) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 126458199326806) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 91269531746326) (lf 16174948559) (lf 16174948559)) (lf 8121147495)) (node (node (lf 10330573011789929414664) (lf 125354526933016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107986125593821334) (lf 1103500665089097736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117015867454570648) (lf 130853024677926) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3260685))) (node (node (node (lf 1597575) (lf 3260743) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 117659287601196) (lf 2617548835) (lf 2617548835)) (node (lf 15369576645) (lf 1103492972131467326) (lf 15369576645) (lf 15369576645)) (lf 15504007367)) (node (node (lf 9731940485) (lf 3441023) (lf 9731940485) (lf 9731940485)) (node (lf 15772016811) (lf 9150548930943806783542) (lf 15772016811) (lf 15772016811)) (node (lf 15772246211) (lf 7305676342096147333132) (lf 15772246211) (lf 15772246211)) (lf 132507192090831)) (node (node (lf 1220629) (lf 14362001419) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 136354475212896) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 6125039693076896153626) (lf 14698602707) (lf 14698602707)) (lf 2039929)) (node (node (lf 972865490711134344) (lf 11543085084) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1581245) (lf 16442884116) (lf 1581245) (lf 1581245)) (node (lf 15101288663) (lf 118759067680816) (lf 15101288663) (lf 15101288663)) (lf 3227927))) (node (node (node (lf 2483200005) (lf 3195219) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 7896026217641687826484) (lf 55528894275589) (lf 55528894275589)) (node (lf 127008023044291) (lf 76974940848136) (lf 127008023044291) (lf 127008023044291)) (lf 16175112393)) (node (node (lf 1302667) (lf 94560953008139) (lf 1302667) (lf 1302667)) (node (lf 95119232770189) (lf 123158187999296) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362766885004) (lf 84672327663636) (lf 114362766885004) (lf 114362766885004)) (lf 16175194321)) (node (node (lf 1237015) (lf 1032203) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 16644030584) (lf 12148170899) (lf 12148170899)) (node (lf 14564384919) (lf 7453376403172240179226) (lf 14564384919) (lf 14564384919)) (lf 1720444884563640382)) (node (node (lf 2214830101) (lf 1053942375476805660) (lf 2214830101) (lf 2214830101)) (node (lf 12953575599) (lf 1103489671180615706) (lf 12953575599) (lf 12953575599)) (node (lf 53332287299617) (lf 130855037943876) (lf 53332287299617) (lf 53332287299617)) (lf 3195173))) (node (node (node (lf 188423) (lf 3424615) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 128654940913716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 108860778528776) (lf 48933166948361) (lf 48933166948361)) (lf 130307900137643)) (node (node (lf 3288473609) (lf 12080734260) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 126457259802696) (lf 3288719399) (lf 3288719399)) (node (lf 1695947) (lf 107762072190996) (lf 1695947) (lf 1695947)) (lf 2023669)) (node (node (lf 7895918115861830975622) (lf 8412490000317058220056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 1117019159881777254) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769417) (lf 114360215797796) (lf 66526963769417) (lf 66526963769417)) (lf 3326211)) (node (node (lf 12819095707) (lf 16107044892) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 1103492970386636836) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024035) (lf 7969903275824812474438) (lf 6913024035) (lf 6913024035)) (lf 3457325)))) (node (node (node (node (lf 548875) (lf 3473729) (lf 548875) (lf 548875)) (node (lf 123708011454623) (lf 8633895976193365557292) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 1103496269726875696) (lf 14161633475) (lf 14161633475)) (lf 125909316706469)) (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 1450149) (lf 117659958689846) (lf 1450149) (lf 1450149)) (node (lf 14564335817) (lf 84671790792716) (lf 14564335817) (lf 14564335817)) (lf 62129856929895)) (node (node (lf 5570207763) (lf 13422362631) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446959) (lf 14362329174) (lf 62126769446959) (lf 62126769446959)) (node (lf 16174948553) (lf 104463671476246) (lf 16174948553) (lf 16174948553)) (lf 8523800663)) (node (node (lf 119307280507029) (lf 136349643374616) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819341467) (lf 1103473177566429196) (lf 12819341467) (lf 12819341467)) (node (lf 1794139) (lf 96768432144426) (lf 1794139) (lf 1794139)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (node (lf 3422871587) (lf 126455380754476) (lf 3422871587) (lf 3422871587)) (node (lf 56629748359235) (lf 1103496271069052996) (lf 56629748359235) (lf 56629748359235)) (lf 16577781959)) (node (node (lf 253969) (lf 9328361479) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 981884782781349942) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634058124478159274122) (lf 108861046964236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1080995317913796814)) (node (node (lf 29139004465157) (lf 15033524320) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460881) (lf 131956697071716) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 7969714100451206758426) (lf 14698569875) (lf 14698569875)) (lf 25233924184)) (node (node (lf 85232590831888008332066826) (lf 1035922479140667420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 1103492969312894996) (lf 12953559213) (lf 12953559213)) (node (lf 15101255839) (lf 7453376415266868084784) (lf 15101255839) (lf 15101255839)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 105565196386356) (lf 11611185315) (lf 11611185315)) (node (lf 8486466154191170060422) (lf 7969669054559328321544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2040049)) (node (node (lf 1433735) (lf 100064886702108) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 131954281152576) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 7969687075554907602964) (lf 1695823) (lf 1695823)) (lf 16175177937)) (node (node (lf 84023517438318590189256710) (lf 1035951068658057312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466531) (lf 1117010363788755030) (lf 1466531) (lf 1466531)) (node (lf 14430134423) (lf 7969741125347505913888) (lf 14430134423) (lf 14430134423)) (lf 17249018049)) (node (node (lf 1302559) (lf 12885426204) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 16442982432) (lf 12819292335) (lf 12819292335)) (node (lf 17248821457) (lf 130855172161606) (lf 17248821457) (lf 17248821457)) (lf 3211559))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 8412679166894570913844) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101460473106039095304) (lf 130851011411976) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1071986469458690250)) (node (node (lf 5436219409) (lf 12214919222) (lf 5436219409) (lf 5436219409)) (node (lf 4228243499) (lf 13422805064) (lf 4228243499) (lf 4228243499)) (node (lf 1958095) (lf 118757188632596) (lf 1958095) (lf 1958095)) (lf 2023651)) (node (node (lf 1253401) (lf 8412535036313332006936) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 1103458883646619656) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438467608) (lf 7969885242734605287460) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3514795)) (node (node (lf 1564831) (lf 1026938369496236060) (lf 1564831) (lf 1564831)) (node (lf 1153027620231151776) (lf 1103478676869480486) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15369789635) (lf 8781623065464292442182) (lf 15369789635) (lf 15369789635)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 8633941012189639344172) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530236715075) (lf 16443277380) (lf 55530236715075) (lf 55530236715075)) (lf 1892455)) (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 87970325725196) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826572574799)) (node (node (lf 12013707411) (lf 1035937874518523976) (lf 12013707411) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 128657491050586) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948497) (lf 114359276273686) (lf 16174948497) (lf 16174948497)) (lf 7986667575)) (node (node (lf 88520954912905) (lf 963853891597418520) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819259547) (lf 1103492968776024076) (lf 12819259547) (lf 12819259547)) (node (lf 14698569931) (lf 114360618450986) (lf 14698569931) (lf 14698569931)) (lf 3326223))) (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 11543756844) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1103496271203270726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9076870067985174806694)) (node (node (lf 647199) (lf 10201653272) (lf 647199) (lf 647199)) (node (lf 11068262641749675245580) (lf 9150620988537844842550) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15906463941) (lf 7305766414088694906892) (lf 15906463941) (lf 15906463941)) (lf 1080995317645164718)) (node (node (lf 99516071190675) (lf 15435874315) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 131956831289446) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 7305676349792728727578) (lf 47834326425623) (lf 47834326425623)) (lf 2105589)) (node (node (lf 14698143899) (lf 981883680853491740) (lf 14698143899) (lf 14698143899)) (node (lf 35738356211743) (lf 1103472078725873686) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008926177661403294) (lf 108864402407486) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3375461) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 8265042163909842763828) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 7305649318299359805448) (lf 44535120453701) (lf 44535120453701)) (lf 1925227)) (node (node (lf 1695919) (lf 229387) (lf 1695919) (lf 1695919)) (node (lf 6936768500368374268044) (lf 8634103152771341254720) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 7674566191972782178324) (lf 5302214727) (lf 5302214727)) (lf 16174948529)) (node (node (lf 100615582834835) (lf 1053967664244621323) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856932) (lf 8855473106447699329120) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076770979996205891734) (lf 114359947362336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1157561459784024256)) (node (node (lf 2080595991) (lf 1035937872303685660) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 1103496268653133856) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345441441) (lf 118761215164496) (lf 141302345441441) (lf 141302345441441)) (lf 3326247))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 9150666023434607001652) (lf 12282290339) (lf 12282290339)) (node (lf 110514274869385) (lf 7674737322161552801800) (lf 110514274869385) (lf 110514274869385)) (lf 1071985919098699946)) (node (node (lf 14026940557) (lf 1080963973643681803) (lf 14026940557) (lf 14026940557)) (node (lf 7449600047) (lf 1035937873914544200) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 7969885233938512265236) (lf 62128917192777) (lf 62128917192777)) (lf 1859763)) (node (node (lf 18143619768329) (lf 105563317338136) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841255) (lf 1103475376321282056) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509721) (lf 96768163708966) (lf 123709622509721) (lf 123709622509721)) (lf 3211529)) (node (node (lf 35736342749209) (lf 1080989262411497500) (lf 35736342749209) (lf 35736342749209)) (node (lf 1597507) (lf 1103490771497566246) (lf 1597507) (lf 1597507)) (lf 15504007331) (lf 3375413))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 90117) (lf 90117)) (node (lf 35736342700049) (lf 98967589650476) (lf 35736342700049) (lf 35736342700049)) (node (lf 13356277955) (lf 1103496269324222506) (lf 13356277955) (lf 13356277955)) (lf 55531981545509)) (node (node (lf 9731907717) (lf 3539313) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 8412580088802280210486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 8781623031379431981064) (lf 119310502125705) (lf 119310502125705)) (lf 16175177957)) (node (node (lf 14027071633) (lf 900825483422728203) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 119861129461846) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 6125039690877872898070) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007221)) (node (node (lf 48929945329673) (lf 117657945423896) (lf 48929945329673) (lf 48929945329673)) (node (lf 855784546461073558) (lf 1103490769484300296) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136904298930329) (lf 111061815083046) (lf 136904298930329) (lf 136904298930329)) (lf 3178765))) (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 8486403088396713525292) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1459221259681832964) (lf 16443621486) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 13208400238163494748198)) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 8412679167994082541622) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698537163) (lf 91268860657676) (lf 14698537163) (lf 14698537163)) (lf 69826438324271)) (node (node (lf 12013756563) (lf 109959619084299) (lf 12013756563) (lf 12013756563)) (node (lf 16174686383) (lf 126458870415456) (lf 16174686383) (lf 16174686383)) (node (lf 5839151171) (lf 7674737329858134196246) (lf 5839151171) (lf 5839151171)) (lf 16577781943)) (node (node (lf 7969714099905612644488) (lf 819749693805658140) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104466222497946) (lf 1103472078591655956) (lf 104466222497946) (lf 104466222497946)) (node (lf 794715) (lf 107763951239216) (lf 794715) (lf 794715)) (lf 3293461))) (node (node (node (lf 1409392645) (lf 3260753) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 9150666019036560490540) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 1103512764146368586) (lf 127007083520195) (lf 127007083520195)) (lf 1974503)) (node (node (lf 1302673) (lf 1035911486239457304) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 900825487046672448) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513037) (lf 82473304375316) (lf 15906513037) (lf 15906513037)) (lf 202317723713584)) (node (node (lf 810731505810817156) (lf 16643981323) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282405043) (lf 15704506474) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 118757591285786) (lf 119311441748119) (lf 119311441748119)) (lf 1941693)) (node (node (lf 15944730714125) (lf 12214255644) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719620923834398) (lf 1103496267982045206) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1843297) (lf 108864805060676) (lf 1843297) (lf 1843297)) (lf 3277089))) (node (node (node (lf 7231862348606289805445) (lf 3539301) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 123157382692916) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 96766150443016) (lf 48933166964745) (lf 48933166964745)) (lf 1630361895557480490)) (node (node (lf 3288473613) (lf 1053936877918584843) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 119860189937736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712335) (lf 93468420816916) (lf 1712335) (lf 1712335)) (lf 811059)) (node (node (lf 118209782145171) (lf 10200776728) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098981675319574692) (lf 9150639029324633423974) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526426882121) (lf 7305703376888051138596) (lf 66526426882121) (lf 66526426882121)) (lf 3260675)) (node (node (lf 12819112095) (lf 15301640220) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421857) (lf 1103486373316771876) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181475939) (lf 7674737355146901635140) (lf 7181475939) (lf 7181475939)) (lf 3326251)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 87046201075363972919787536) (lf 8043600165833586163756) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624729795) (lf 1103489672657010736) (lf 13624729795) (lf 13624729795)) (lf 1603336999258325028)) (node (node (lf 13490135177) (lf 3506547) (lf 13490135177) (lf 13490135177)) (node (lf 1450151) (lf 8633977046484216512566) (lf 1450151) (lf 1450151)) (node (lf 14564270277) (lf 7969660049559096819724) (lf 14564270277) (lf 14564270277)) (lf 15906676909)) (node (node (lf 1543675923) (lf 963875882433953856) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 128657222615126) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 93468555034646) (lf 123709085573321) (lf 123709085573321)) (lf 8121147479)) (node (node (lf 10330573015638421454856) (lf 126454038577176) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1107989974220062870) (lf 1103512759717183496) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117012018962432152) (lf 7453376409769309945894) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293453))) (node (node (node (lf 1204363) (lf 3293511) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 119858310889516) (lf 2885984291) (lf 2885984291)) (node (lf 13490495621) (lf 1103496270666399806) (lf 13490495621) (lf 13490495621)) (lf 16577847527)) (node (node (lf 11611021453) (lf 3473791) (lf 11611021453) (lf 11611021453)) (node (lf 15771984035) (lf 963870384271835190) (lf 15771984035) (lf 15771984035)) (node (lf 15772377291) (lf 96766418878476) (lf 15772377291) (lf 15772377291)) (lf 132507192090799)) (node (node (lf 29138736029715) (lf 14362435670) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751766673) (lf 15033417824) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134467) (lf 87971265249306) (lf 14430134467) (lf 14430134467)) (lf 206716307161176)) (node (node (lf 972865490711117960) (lf 963864884028997660) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1548469) (lf 1103486372243030036) (lf 1548469) (lf 1548469)) (node (lf 15101288655) (lf 130853695766576) (lf 15101288655) (lf 15101288655)) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3277139) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 8412535051706494795828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023109831) (lf 81372987424776) (lf 127008023109831) (lf 127008023109831)) (lf 1974501)) (node (node (lf 1433739) (lf 98959536390155) (lf 1433739) (lf 1433739)) (node (lf 103915460059277) (lf 125357211287616) (lf 103915460059277) (lf 103915460059277)) (node (lf 129756332376204) (lf 7231817312605183361044) (lf 129756332376204) (lf 129756332376204)) (lf 16175194289)) (node (node (lf 47832447000599) (lf 1138814) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499315) (lf 9150621006130030886998) (lf 1499315) (lf 1499315)) (node (lf 119311441649815) (lf 7674737332057157451802) (lf 119311441649815) (lf 119311441649815)) (lf 210015244697662)) (node (node (lf 2214830093) (lf 1080963973643681820) (lf 2214830093) (lf 2214830093)) (node (lf 12953575583) (lf 1103472079396962336) (lf 12953575583) (lf 12953575583)) (node (lf 15101272273) (lf 111063962566726) (lf 15101272273) (lf 15101272273)) (lf 3227941))) (node (node (node (lf 319495) (lf 3457383) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 111059801817096) (lf 48933703852041) (lf 48933703852041)) (lf 131407411962027)) (node (node (lf 5435957257) (lf 98965375664180) (lf 5435957257) (lf 5435957257)) (node (lf 4228259887) (lf 128656283091016) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 108861583835156) (lf 16040714443) (lf 16040714443)) (lf 2007267)) (node (node (lf 7896026202252887867526) (lf 8855211858086892765208) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098981675319459988) (lf 9150666053121420951658) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287234073) (lf 118758262374436) (lf 53332287234073) (lf 53332287234073)) (lf 3350935)) (node (node (lf 1302683) (lf 16643981340) (lf 1302683) (lf 1302683)) (node (lf 141300197630113) (lf 1103496268921569316) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181459523) (lf 8781560015069509140550) (lf 7181459523) (lf 7181459523)) (lf 3522861)))) (node (node (node (node (lf 286739) (lf 3522881) (lf 286739) (lf 286739)) (node (lf 106113677861009) (lf 819749698637578284) (lf 106113677861009) (lf 106113677861009)) (node (lf 15235375299) (lf 1103500667773452336) (lf 15235375299) (lf 15235375299)) (lf 15906676933)) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 1351817) (lf 119858981978166) (lf 1351817) (lf 1351817)) (node (lf 119311039013001) (lf 7231817308207136849932) (lf 119311039013001) (lf 119311039013001)) (lf 69826572574827)) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 123159932829786) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027399313) (lf 107762206408726) (lf 14027399313) (lf 14027399313)) (lf 8523800631)) (node (node (lf 88520954929289) (lf 10201579544) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685041835) (lf 16442818572) (lf 12685041835) (lf 12685041835)) (node (lf 6107586635) (lf 7305703380186586021930) (lf 6107586635) (lf 6107586635)) (lf 3244303))) (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 128654404042796) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1103500669115629636) (lf 56630151028807) (lf 56630151028807)) (lf 15503777959)) (node (node (lf 647185) (lf 83571943637016) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 8855446061760190873654) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027415749) (lf 114358605185036) (lf 14027415749) (lf 14027415749)) (lf 1080995317913796782)) (node (node (lf 10182728842672787832836) (lf 15301927012) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174817457) (lf 136354743648356) (lf 16174817457) (lf 16174817457)) (node (lf 981902380672499858) (lf 7305649328194964455450) (lf 981902380672499858) (lf 981902380672499858)) (lf 16712130777)) (node (node (lf 10404368998033136959498) (lf 94566456066076) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685058221) (lf 1103496267847827476) (lf 12685058221) (lf 12685058221)) (node (lf 14698602703) (lf 7674737344151785357360) (lf 14698602703) (lf 14698602703)) (lf 3162395))) (node (node (node (lf 11074084997) (lf 3277145) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 9150449850652492824628) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489772093574) (lf 84671522357256) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1974473)) (node (node (lf 1695879) (lf 105557411463179) (lf 1695879) (lf 1695879)) (node (lf 130304007577741) (lf 136352327729216) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 87970862596116) (lf 5436465227) (lf 5436465227)) (lf 16175177905)) (node (node (lf 84023517546404981246148614) (lf 1080987064931844192) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466515) (lf 8486511200076538052698) (lf 1466515) (lf 1466515)) (node (lf 16577650887) (lf 96767761055776) (lf 16577650887) (lf 16577650887)) (lf 17248952545)) (node (node (lf 2214846491) (lf 963875879145439260) (lf 2214846491) (lf 2214846491)) (node (lf 12819292319) (lf 1103489671583268896) (lf 12819292319) (lf 12819292319)) (node (lf 15101206689) (lf 114362765934666) (lf 15101206689) (lf 15101206689)) (lf 3227943))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 963869284760207412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 7305793433487435923464) (lf 114912455614661) (lf 114912455614661)) (lf 1071986469458690218)) (node (node (lf 9731940489) (lf 12214255627) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 8486511190180933402696) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 130851816718356) (lf 1712209) (lf 1712209)) (lf 2023635)) (node (node (lf 18143619768341) (lf 8486322012608304431128) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 1103469878763061256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900403601495359512) (lf 8781541981979301953572) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3547567)) (node (node (lf 1318945) (lf 1035947767908483100) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 16443031590) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789603) (lf 8781623070961850581072) (lf 15369789603) (lf 15369789603)) (lf 3260721)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 864779649745617040) (lf 8855301941074556616748) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1459205866317692932) (lf 16443293766) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 61029808365639)) (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 10994466657705893576714) (lf 128655075131446) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 7231844329804901122060) (lf 1663051) (lf 1663051)) (lf 69826438324327)) (node (node (lf 14161191059) (lf 1053952273028038728) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 131956025983066) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085524113) (lf 118757322850326) (lf 123709085524113) (lf 123709085524113)) (lf 16712130791)) (node (node (lf 119307817394325) (lf 8634085116382599184408) (lf 119307817394325) (lf 119307817394325)) (node (lf 12819194011) (lf 1103496267310956556) (lf 12819194011) (lf 12819194011)) (node (lf 14698569883) (lf 118758665027626) (lf 14698569883) (lf 14698569883)) (lf 3178773))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 963864886713696300) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1103500669249847366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175128805)) (node (node (lf 647215) (lf 10200743947) (lf 647215) (lf 647215)) (node (lf 1351106279510458404) (lf 1035927978309894198) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13624713357) (lf 7305793435686459179020) (lf 13624713357) (lf 13624713357)) (lf 1076488969238724782)) (node (node (lf 99516071190661) (lf 15704342539) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421747) (lf 136354877866086) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788998) (lf 107762474844186) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2105581)) (node (node (lf 14698111123) (lf 1008905279020367900) (lf 14698111123) (lf 14698111123)) (node (lf 69823350956087) (lf 1103478675795738646) (lf 69823350956087) (lf 69823350956087)) (node (lf 123159933796510) (lf 111063425695806) (lf 123159933796510) (lf 123159933796510)) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3391845) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 8486403092794760036404) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 7674584199774221926408) (lf 48933166964805) (lf 48933166964805)) (lf 61030076604459)) (node (node (lf 7600842271574581133446) (lf 1138716) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486564) (lf 8855464081656258527296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 7969714097152671875092) (lf 7449731147) (lf 7449731147)) (lf 9445818464107209818288)) (node (node (lf 118207768879251) (lf 1080989262411497483) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347856916) (lf 1035951068054077536) (lf 169328347856916) (lf 169328347856916)) (node (lf 1777753) (lf 118757993938976) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 4228112411) (lf 1053952271081603100) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 1103512761327796256) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 130855843250256) (lf 141302345375905) (lf 141302345375905)) (lf 3162411))) (node (node (node (lf 79791760533807327459983364) (lf 3408241) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 1080962875072053300) (lf 15503515811) (lf 15503515811)) (node (lf 119311039013063) (lf 7969885227341442498568) (lf 119311039013063) (lf 119311039013063)) (lf 16175177963)) (node (node (lf 10805715081) (lf 100064618856502) (lf 10805715081) (lf 10805715081)) (node (lf 11879702699) (lf 8855491107652069310536) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 7969930269934786052116) (lf 53331750363153) (lf 53331750363153)) (lf 1728691)) (node (node (lf 48930482233367) (lf 8633941001194523066392) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841239) (lf 1103478674856214536) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441666201) (lf 7305703377987562766374) (lf 119311441666201) (lf 119311441666201)) (lf 3227913)) (node (node (lf 53330676293663) (lf 1053968763756265500) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 1103492970520854566) (lf 4765294659) (lf 4765294659)) (lf 15772442819) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 810742499382820908) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 1103500667370799146) (lf 13624713411) (lf 13624713411)) (lf 195719848542276)) (node (node (lf 10268778629) (lf 3359091) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 8633941017687197483062) (lf 11879637157) (lf 11879637157)) (node (lf 13490512009) (lf 81373255860236) (lf 13490512009) (lf 13490512009)) (lf 1974509)) (node (node (lf 14027202705) (lf 12886007872) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 123159664394326) (lf 12819226795) (lf 12819226795)) (node (lf 14027448521) (lf 87970996813846) (lf 14027448521) (lf 14027448521)) (lf 2023543)) (node (node (lf 48930482233353) (lf 119856968712216) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107989974220161190) (lf 1103492968507588616) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867454570696) (lf 114360350015526) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195149))) (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 1008911880453030032) (lf 8633977040986658373676) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495683) (lf 1103489673596534846) (lf 13490495683) (lf 13490495683)) (lf 13208400242012120989734)) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15772000427) (lf 8486466144289054965814) (lf 15772000427) (lf 15772000427)) (node (lf 15772278987) (lf 7305658327697637818380) (lf 15772278987) (lf 15772278987)) (lf 110620845065368920025317422)) (node (node (lf 14161240211) (lf 14362001415) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 128657893703776) (lf 12953460909) (lf 12953460909)) (node (lf 5839151123) (lf 7969885235038023893014) (lf 5839151123) (lf 5839151123)) (lf 16577650871)) (node (node (lf 972865490711134356) (lf 864785690750451740) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103366039781530) (lf 1103473178103300116) (lf 103366039781530) (lf 103366039781530)) (node (lf 745501) (lf 108863462883376) (lf 745501) (lf 745501)) (lf 3162391))) (node (node (node (lf 2483134469) (lf 3293521) (lf 2483134469) (lf 2483134469)) (node (lf 55528894275619) (lf 7379517383576880857140) (lf 55528894275619) (lf 55528894275619)) (node (lf 118211393167559) (lf 1103500669920936016) (lf 118211393167559) (lf 118211393167559)) (lf 2040039)) (node (node (lf 1433745) (lf 1080947480969019403) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 117660629778496) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906414733) (lf 7674521155976508391444) (lf 15906414733) (lf 15906414733)) (lf 202317723467824)) (node (node (lf 98966046916740) (lf 1032199) (lf 98966046916740) (lf 98966046916740)) (node (lf 1482931) (lf 136355548954736) (lf 1482931) (lf 1482931)) (node (lf 14564384967) (lf 130852219371546) (lf 14564384967) (lf 14564384967)) (lf 140753864851644)) (node (node (lf 1946378261) (lf 981884780365135900) (lf 1946378261) (lf 1946378261)) (node (lf 11732696719070564040734) (lf 1103500666028621846) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510288929) (lf 114362363281476) (lf 6510288929) (lf 6510288929)) (lf 3326241))) (node (node (node (lf 1105927) (lf 3359079) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 104462731952136) (lf 48933703852101) (lf 48933703852101)) (lf 131407546245291)) (node (node (lf 5435957261) (lf 12080701492) (lf 5435957261) (lf 5435957261)) (node (lf 1433647) (lf 123158724870216) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 7674611227969055965204) (lf 16040730831) (lf 16040730831)) (lf 679987)) (node (node (lf 118209782210711) (lf 1053925882802176024) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098981675319574676) (lf 1053968765098475622) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106505241) (lf 107763145932836) (lf 48934106505241) (lf 48934106505241)) (lf 3293443)) (node (node (lf 1319071) (lf 15435874332) (lf 1319071) (lf 1319071)) (node (lf 106115691323553) (lf 1103489671851704356) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 7969885260326791331908) (lf 7181492323) (lf 7181492323)) (lf 3391789)))) (node (node (node (node (lf 155659) (lf 3408193) (lf 155659) (lf 155659)) (node (lf 106113677910169) (lf 8264961094718503436332) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161600707) (lf 1103490772168654896) (lf 14161600707) (lf 14161600707)) (lf 195719848296484)) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368201) (lf 9150485880549023481910) (lf 1368201) (lf 1368201)) (node (lf 119310502109321) (lf 82472767504396) (lf 119310502109321) (lf 119310502109321)) (lf 1941677)) (node (node (lf 1812111379) (lf 1008911876090232839) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 131955757547606) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353743) (lf 96767089967126) (lf 132506252353743) (lf 132506252353743)) (lf 8121147447)) (node (node (lf 88520954929301) (lf 128653061865496) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653868811560468630) (lf 1103464381473275916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9150593986187843141784) (lf 7674737338654227218470) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3326221))) (node (node (node (lf 1335435) (lf 3342663) (lf 1335435) (lf 1335435)) (node (lf 6644080675) (lf 123156845821996) (lf 6644080675) (lf 6644080675)) (node (lf 15369543813) (lf 1103490773510832196) (lf 15369543813) (lf 15369543813)) (lf 16040911047)) (node (node (lf 11610988677) (lf 3539327) (lf 11610988677) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 8412697182392592056374) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 7305703363693911605260) (lf 129207314800843) (lf 129207314800843)) (lf 131407411994831)) (node (node (lf 29139004465171) (lf 14630871130) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607917) (lf 126459138850916) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 7231844337501482516506) (lf 14430134419) (lf 14430134419)) (lf 25233924214)) (node (node (lf 1269787) (lf 981879282806915100) (lf 1269787) (lf 1269787)) (node (lf 1548461) (lf 1103489670777962516) (lf 1548461) (lf 1548461)) (node (lf 15101288607) (lf 7305766433879904206896) (lf 15101288607) (lf 15101288607)) (lf 3293463))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 819754096684089396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7896134315035445444742) (lf 5903633718300100444168) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2040037)) (node (node (lf 1695883) (lf 98965375057948) (lf 1695883) (lf 1695883)) (node (lf 130303739125901) (lf 126456722931776) (lf 130303739125901) (lf 130303739125901)) (node (lf 129755929673868) (lf 7305604288900155785236) (lf 129755929673868) (lf 129755929673868)) (lf 141303419363537)) (node (node (lf 47832447049751) (lf 117656804900950) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 1035945570495938646) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 91270202834976) (lf 135804250415255) (lf 135804250415255)) (lf 17249018097)) (node (node (lf 1946329101) (lf 100064014286876) (lf 1946329101) (lf 1946329101)) (node (lf 106115691372719) (lf 1103473178908606496) (lf 106115691372719) (lf 106115691372719)) (node (lf 17248821465) (lf 114362497499206) (lf 17248821465) (lf 17248821465)) (lf 3309861))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 136351522422836) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101460473106039095364) (lf 114358336749576) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 131407411765419)) (node (node (lf 3288604689) (lf 864791193341919286) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 131954818023496) (lf 7449485359) (lf 7449485359)) (node (lf 1695943) (lf 111060607123476) (lf 1695943) (lf 1695943)) (lf 2007251)) (node (node (lf 7896026205551489900678) (lf 98966247473176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 1117021358905032810) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 130852890460196) (lf 66526963769369) (lf 66526963769369)) (lf 3449251)) (node (node (lf 12819095703) (lf 1032220) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305052832) (lf 1103500666968145956) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504023779) (lf 7969930297422576746566) (lf 15504023779) (lf 15504023779)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 7379562415175108132908) (lf 123705863905425) (lf 123705863905425)) (node (lf 8338874188302428700867) (lf 1103512762401538096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15369543845)) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 1450121) (lf 123157516910646) (lf 1450121) (lf 1450121)) (node (lf 14027399305) (lf 7305604284502109274124) (lf 14027399305) (lf 14027399305)) (lf 69826572574823)) (node (node (lf 10134659219) (lf 963880280480464968) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446929) (lf 125358956118106) (lf 62126769446929) (lf 62126769446929)) (node (lf 16175079633) (lf 108861718052886) (lf 16175079633) (lf 16175079633)) (lf 7986798679)) (node (node (lf 119307817394327) (lf 8412679151501408124952) (lf 119307817394327) (lf 119307817394327)) (node (lf 12684976283) (lf 1103489670241091596) (lf 12684976283) (lf 12684976283)) (node (lf 6107521051) (lf 107763548586026) (lf 6107521051) (lf 6107521051)) (lf 3260687))) (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 131952938975276) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1103512763743715396) (lf 56630687899719) (lf 56630687899719)) (lf 131407143526599)) (node (node (lf 253963) (lf 864774695634010119) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 1008906380545622070) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513099) (lf 118756651761676) (lf 15906513099) (lf 15906513099)) (lf 8855513644349823500462)) (node (node (lf 10182836929063844724740) (lf 15301640203) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16174686353) (lf 15301853284) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 91269800181786) (lf 1761367) (lf 1761367)) (lf 17249018073)) (node (node (lf 10671579283) (lf 900818886352863260) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 1103500665894404116) (lf 1564735) (lf 1564735)) (node (lf 14698602655) (lf 8781623053369664536624) (lf 14698602655) (lf 14698602655)) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 864790092957876276) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 87970057289736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2040009)) (node (node (lf 1433759) (lf 229383) (lf 1433759) (lf 1433759)) (node (lf 103915460010125) (lf 12885934144) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 7231844334202947633172) (lf 5436465223) (lf 5436465223)) (lf 17248952529)) (node (node (lf 84023517546408279848181766) (lf 1117015861950873696) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 8634085152666482901082) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 107762877497376) (lf 14430036119) (lf 14430036119)) (lf 17248952513)) (node (node (lf 2214846487) (lf 1053947873035026460) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 1103490771094913056) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821409) (lf 118760812511306) (lf 17248821409) (lf 17248821409)) (lf 3260711))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 10847144912193109417990) (lf 8265123228703135580212) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125765) (lf 7674728314962298044424) (lf 119310502125765) (lf 119310502125765)) (lf 1071986469458493610)) (node (node (lf 10805715085) (lf 963870384875814966) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 8634112164368642523208) (lf 4228243495) (lf 4228243495)) (node (lf 53331750412361) (lf 7674728321559367811092) (lf 53331750412361) (lf 53331750412361)) (lf 2023603)) (node (node (lf 13745439023113) (lf 8633895965198249279512) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 1103472077786349576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 7969930278730879074340) (lf 123709622509769) (lf 123709622509769)) (lf 3383707)) (node (node (lf 18144022470681) (lf 1035951066443415580) (lf 18144022470681) (lf 18144022470681)) (node (lf 1153027620231053472) (lf 1103486373450989606) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 15772475619) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 1008894837821472912) (lf 864785694911365164) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11953940559313576148996) (lf 16443326538) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 61029808136231)) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 131953610063926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175256455500754599946) (lf 7305631306099873546252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 61030076833871)) (node (node (lf 10403111059) (lf 1080973870792310856) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 136354072559706) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353681) (lf 130851950936086) (lf 132506252353681) (lf 132506252353681)) (lf 16712130775)) (node (node (lf 119307280490633) (lf 8855464059666025971736) (lf 119307280490633) (lf 119307280490633)) (node (lf 12013887643) (lf 1103500665357533196) (lf 12013887643) (lf 12013887643)) (node (lf 14698504347) (lf 130853293113386) (lf 14698504347) (lf 14698504347)) (lf 3195157))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 8634103141776224976940) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 1103512763877933126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15504023753)) (node (node (lf 81605370723245044590002182) (lf 10201686040) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458380) (lf 1053942376819408950) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15906463885) (lf 7674737324360576057356) (lf 15906463885) (lf 15906463885)) (lf 1974385)) (node (node (lf 810731505810817156) (lf 16107233392) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187619) (lf 15436071014) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419557713788950) (lf 108861986488346) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2105533)) (node (node (lf 981871590588432522) (lf 1080962874132037660) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956079) (lf 16442900502) (lf 69823350956079) (lf 69823350956079)) (node (lf 123159933730974) (lf 114361960628286) (lf 123159933730974) (lf 123159933730974)) (lf 3178785))) (node (node (node (lf 11074183301) (lf 3424613) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 900818889976905780) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 7969732104954111623176) (lf 40136939708425) (lf 40136939708425)) (lf 1630363545429098570)) (node (node (lf 1187857) (lf 125351036682251) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 9150611986836148224064) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731143) (lf 7674584206371291693076) (lf 7449731143) (lf 7449731143)) (lf 974947)) (node (node (lf 100615985504407) (lf 125352782102539) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387137825643986964) (lf 1080987064327864416) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348809) (lf 130852622024736) (lf 53332287348809) (lf 53332287348809)) (lf 3187075)) (node (node (lf 4228112407) (lf 14362001436) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 1103473179177041956) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214162190496) (lf 130856380121176) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3195179))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 7379562420672666271798) (lf 12282355879) (lf 12282355879)) (node (lf 14027399367) (lf 8781541966586139164680) (lf 14027399367) (lf 14027399367)) (lf 15906726117)) (node (node (lf 11879456905) (lf 100064014286859) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 1053952272424058952) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 8781623037976501747732) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1108019663920054450)) (node (node (lf 48929945346057) (lf 109961363914776) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 16442785800) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043033) (lf 104464745218086) (lf 136903762043033) (lf 136903762043033)) (lf 3260681)) (node (node (lf 35736342732825) (lf 1080990361923141660) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033730115) (lf 1103500667102363686) (lf 5033730115) (lf 5033730115)) (lf 15772442787) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (node (lf 87045020344130017658339344) (lf 7084369473998944649260) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161584323) (lf 16443113520) (lf 14161584323) (lf 14161584323)) (lf 195719848542244)) (node (node (lf 10268844169) (lf 3391859) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 109963377180726) (lf 11208532105) (lf 11208532105)) (node (lf 14027399365) (lf 7305577262904345001996) (lf 14027399365) (lf 14027399365)) (lf 16175177901)) (node (node (lf 7674638256168252833928) (lf 12885426187) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 125358687682646) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 7969714098252183502870) (lf 15101206735) (lf 15101206735)) (lf 8523817079)) (node (node (lf 10330573015638421454868) (lf 123155503644696) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1107989974220161174) (lf 1103496267042521096) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1008925627905540248) (lf 118758396592166) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3244301))) (node (node (node (lf 1335431) (lf 3227975) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 900814491930394668) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 1103490773108179006) (lf 15369543875) (lf 15369543875)) (lf 16040911075)) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 8855401025763917086774) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 93467883945996) (lf 14698504387) (lf 14698504387)) (lf 110621361578709332299202606)) (node (node (lf 7748434236364146507923) (lf 14362402902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 131956428636256) (lf 11879686289) (lf 11879686289)) (node (lf 12470404365078690807826) (lf 7969930271034297679894) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 1117028512710705334)) (node (node (lf 972861642219094152) (lf 900814488306286620) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 104465551409306) (lf 1103478675661520916) (lf 104465551409306) (lf 104465551409306)) (node (lf 794653) (lf 114361021104176) (lf 794653) (lf 794653)) (lf 3211543))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 100067638165556) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 1103512765085892696) (lf 127008023060679) (lf 127008023060679)) (lf 1892553)) (node (node (lf 1695889) (lf 1116976279532273688) (lf 1695889) (lf 1695889)) (node (lf 103915460059301) (lf 119859653066816) (lf 103915460059301) (lf 103915460059301)) (node (lf 129756332376260) (lf 7969669061156398088212) (lf 129756332376260) (lf 129756332376260)) (lf 17248952559)) (node (node (lf 98966248267908) (lf 1106046) (lf 98966248267908) (lf 98966248267908)) (node (lf 12148170915) (lf 16107159664) (lf 12148170915) (lf 12148170915)) (node (lf 16577667287) (lf 7305793443383040573466) (lf 16577667287) (lf 16577667287)) (lf 210015244697710)) (node (node (lf 18143888187405) (lf 1035927976698888220) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 16442933274) (lf 12953575607) (lf 12953575607)) (node (lf 6510223393) (lf 118760409858116) (lf 6510223393) (lf 6510223393)) (lf 3178789))) (node (node (node (lf 73735) (lf 3408231) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 126455917625396) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 107761266884616) (lf 44535120437257) (lf 44535120437257)) (lf 130307900334251)) (node (node (lf 2214731785) (lf 12080021515) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 125357748158536) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 96766955749396) (lf 13893198023) (lf 13893198023)) (lf 1666396739890462770)) (node (node (lf 6715326495144419672198) (lf 94568200896536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098977826827436180) (lf 9150666050922397696102) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882073) (lf 108862657576996) (lf 66526426882073) (lf 66526426882073)) (lf 3318163)) (node (node (lf 10671579287) (lf 15704342556) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 1103490771363348516) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024067) (lf 7969930296323065118788) (lf 6913024067) (lf 6913024067)) (lf 3440941)))) (node (node (node (node (lf 286731) (lf 3440961) (lf 286731) (lf 286731)) (node (lf 123705863954585) (lf 8412535047308448284716) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235342531) (lf 1103492971191943216) (lf 15235342531) (lf 15235342531)) (lf 15369789637)) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 11879620745) (lf 900819989488533558) (lf 11879620745) (lf 11879620745)) (node (lf 13490495625) (lf 7305586270103599759372) (lf 13490495625) (lf 13490495625)) (lf 1957999)) (node (node (lf 3422724115) (lf 1008911878707740736) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 136353804124246) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 7305703369191469744150) (lf 15101206729) (lf 15101206729)) (lf 8523800679)) (node (node (lf 84122774184073) (lf 131951596797976) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819341483) (lf 1103472078054785036) (lf 12819341483) (lf 12819341483)) (node (lf 1117015867454455960) (lf 8781541983078813581350) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162383))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 2886000675) (lf 125355869110316) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 1103492972534120516) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040911015)) (node (node (lf 774698310208405636) (lf 83571943604235) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 8855419040162426601526) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 107761535320076) (lf 129207314768067) (lf 129207314768067)) (lf 131407411994799)) (node (node (lf 29139004497941) (lf 15033491552) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833297) (lf 128658162139236) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 7305631313796454940698) (lf 14698569923) (lf 14698569923)) (lf 206716307161176)) (node (node (lf 10404098780955983101962) (lf 1008900880973791260) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953559221) (lf 1103490770289606676) (lf 12953559221) (lf 12953559221)) (node (lf 15101255887) (lf 7305793455477668479024) (lf 15101255887) (lf 15101255887)) (lf 3326231))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 7379562419573154644020) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 82472499068936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1876169)) (node (node (lf 1302663) (lf 100059182235659) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 128655746220096) (lf 97318390243469) (lf 97318390243469)) (node (lf 129756332327052) (lf 7674539170375017906196) (lf 129756332327052) (lf 129756332327052)) (lf 132507191877809)) (node (node (lf 84022336846697872777953286) (lf 1026940568519524363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 1080981566769725526) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 7674593220167616217120) (lf 14430134471) (lf 14430134471)) (lf 17249018081)) (node (node (lf 10477894764999764770828) (lf 900825483422728220) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691372703) (lf 1103478676466827296) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101272225) (lf 118760544075846) (lf 15101272225) (lf 15101272225)) (lf 3162407))) (node (node (node (lf 1122439) (lf 3441003) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 12080627764) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101460469257547055112) (lf 118756383326216) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 129207851638955)) (node (node (lf 5436088337) (lf 900819990092513334) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 136352864600136) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 114359142055956) (lf 16040714439) (lf 16040714439)) (lf 2007219)) (node (node (lf 7896026205551422750854) (lf 100065759117336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307680279) (lf 1117024657439916144) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426767385) (lf 7674737337554715590692) (lf 66526426767385) (lf 66526426767385)) (lf 3482023)) (node (node (lf 1302679) (lf 981902372551442460) (lf 1302679) (lf 1302679)) (node (lf 1153027620231151792) (lf 1103512761596231716) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15772459235) (lf 8781587036667273412678) (lf 15772459235) (lf 15772459235)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3178821) (lf 548899) (lf 548899)) (node (lf 123708011454617) (lf 105564659515436) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 16443228222) (lf 1613893) (lf 1613893)) (lf 9003074083391570215076)) (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 96768164659336) (lf 125356540198966) (lf 96768164659336) (lf 96768164659336)) (node (lf 14564270217) (lf 7969687071156861091852) (lf 14564270217) (lf 14564270217)) (lf 62129856897071)) (node (node (lf 10403094675) (lf 1026930675263766600) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 126458467762266) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206673) (lf 111060741341206) (lf 15101206673) (lf 15101206673)) (lf 7986798647)) (node (node (lf 119307280507017) (lf 8634040080386325397528) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819259563) (lf 1103490769752735756) (lf 12819259563) (lf 12819259563)) (node (lf 50033349713947) (lf 108863060230186) (lf 50033349713947) (lf 50033349713947)) (lf 3293455))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 136350985551916) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 1103492972668338246) (lf 56630687948871) (lf 56630687948871)) (lf 135805726941383)) (node (node (lf 385055) (lf 900803497418096664) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1026920779055136822) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415693) (lf 130851279847436) (lf 14027415693) (lf 14027415693)) (lf 1080995317913600174)) (node (node (lf 10182836931262867980292) (lf 15436144742) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8855301943827497320592) (lf 128658296356966) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106488855) (lf 7305658335394219212826) (lf 48934106488855) (lf 48934106488855)) (lf 1153058410315284696)) (node (node (lf 120407194820755) (lf 12080021532) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211759) (lf 1103512760522489876) (lf 35738356211759) (lf 35738356211759)) (node (lf 123159933796558) (lf 107764890763326) (lf 123159933796558) (lf 123159933796558)) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 109963242962996) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 90169080578056) (lf 1646665) (lf 1646665)) (lf 1117024664420122824)) (node (node (lf 1695903) (lf 1105948) (lf 1695903) (lf 1695903)) (node (lf 130303739076749) (lf 8634085138372831739968) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 7305631310497920057364) (lf 7449747535) (lf 7449747535)) (lf 17248952497)) (node (node (lf 84023517546408279781031942) (lf 123154363039840) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 8855446081551400173658) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650839) (lf 108862389141536) (lf 16577650839) (lf 16577650839)) (lf 17248821441)) (node (node (lf 4228128799) (lf 13422362652) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1103492970118201376) (lf 1581121) (lf 1581121)) (node (lf 123709622460577) (lf 130855440597066) (lf 123709622460577) (lf 123709622460577)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 981883683269722164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 7969876220142187741192) (lf 13490512069) (lf 13490512069)) (lf 1062978719843958954)) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 8855473093253559795784) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434569) (lf 7969876226739257507860) (lf 62127843434569) (lf 62127843434569)) (lf 1859795)) (node (node (lf 48929945346069) (lf 819738703521300504) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512780695877238806) (lf 1103473177297993736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930391) (lf 93469628776486) (lf 136904298930391) (lf 136904298930391)) (lf 3178761)) (node (node (lf 35736342749213) (lf 1053965465221333020) (lf 35736342749213) (lf 35736342749213)) (node (lf 1153027620096835744) (lf 1103489671985922086) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 15504007363) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079192) (lf 109962706092076) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11953940559313576148996) (lf 16443375696) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13208400242012121219142)) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 11745468587) (lf 136351656640566) (lf 11745468587) (lf 11745468587)) (node (lf 12175328513094792527882) (lf 7969714092754625363980) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 61030076833839)) (node (node (lf 12013723795) (lf 109959619084295) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 14630764634) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906933904) (lf 7305766419586253045782) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16712130743)) (node (node (lf 119307817394313) (lf 8634112137980363456536) (lf 119307817394313) (lf 119307817394313)) (node (lf 104466222563498) (lf 1103512759985618956) (lf 104466222563498) (lf 104466222563498)) (node (lf 120410684874907) (lf 7453376411968333201450) (lf 120410684874907) (lf 120410684874907)) (lf 3227925))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 8855473077860397006892) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 1103496271471706186) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1892581)) (node (node (lf 1187979) (lf 963853892201398296) (lf 1187979) (lf 1187979)) (node (lf 1351104630041640972) (lf 109964048269376) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906513093) (lf 7969885229540465754124) (lf 15906513093) (lf 15906513093)) (lf 62129856716849)) (node (node (lf 83572884127876) (lf 16107044875) (lf 83572884127876) (lf 83572884127876)) (node (lf 3557187603) (lf 131957099724906) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419007622332438) (lf 111061009776666) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2007277)) (node (node (lf 18143888236565) (lf 98964502642716) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956063) (lf 1103489670912180246) (lf 69823350956063) (lf 69823350956063)) (node (lf 123159665295518) (lf 118760007204926) (lf 123159665295518) (lf 123159665295518)) (lf 3211553))) (node (node (node (lf 13221666949) (lf 3457381) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 117659824472116) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 91268592222216) (lf 48933703852103) (lf 48933703852103)) (lf 1630363545429098538)) (node (node (lf 1140957193) (lf 131948911755275) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 1026926276613275712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 91269397528596) (lf 14027448523) (lf 14027448523)) (lf 974899)) (node (node (lf 118208171548823) (lf 1080992560946429963) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347742228) (lf 9150621013826612281444) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769431) (lf 91270471270436) (lf 66526963769431) (lf 66526963769431)) (lf 3195139)) (node (node (lf 10805829787) (lf 14630469660) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 1103478676735262756) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 7453376422963449479230) (lf 1859683) (lf 1859683)) (lf 3244331))) (node (node (node (lf 9740205143286557491204) (lf 3457393) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 105565330604086) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 7969930263337716285448) (lf 114912455614601) (lf 114912455614601)) (lf 1941739)) (node (node (lf 14026940553) (lf 100064887291958) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 1080973870188331080) (lf 12819243183) (lf 12819243183)) (node (lf 12396716465226540187664) (lf 6125012669280108625942) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2040053)) (node (node (lf 18143619751945) (lf 8633977029991542095896) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 1103486371437723656) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 107763280150566) (lf 136904298930377) (lf 136904298930377)) (lf 3293449)) (node (node (lf 53328528777241) (lf 131949851967516) (lf 53328528777241) (lf 53328528777241)) (node (lf 5570601027) (lf 1103512761730449446) (lf 5570601027) (lf 5570601027)) (lf 8634112179769926238370) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p32893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c15b804501451f5e00c8f0f0fad3dbe0f080da9edb05640934f6b880610ba223c4470ab1384e02a8e129ed30c1c35d47959db609ce0358272817b1e5405e4edf81c23b7a7b3c5810bb93d9608284e101b53d8e0828f6189c6036a7afcec7014d3d7619080da9eb70c8c06d47a190ea1e827acc3d9040d3cce2e785588f1f02f4799878e9eaf208c3bb4f4d910e219a3c8c0bd1e9a1e427aac09f09953d4e02f813e9d430bbc7504f51904a20d644f88349e9f027417d80da865f0cbc06d4f4d913e20d424e4f4b8b8613f2765c0bd1d960542258c09f09613d2641e84fc9e8f1de47a2c89f1032106a7a1c46709f902060408ef904153d0635f84fe939f0f644e74eaf86e23aba79fc03b014d3cf63bd87de9e73134c03384011e713cee0338f3988c210ea3ccc79901793cde05e878f113a1ddc03e4f3580ce05e40a84f33913a20f427f4f318ef62102797c78f01793a8e7518272910f228444386e69e4f019c7934f2d8ef61fc2795c0e71e53019c0404f27807e01e2792c0671d813b561ec831a9d5f019c76a88550fae09c400980071d5d3b56033877f0f5a3b5275ac0bd1d6a082a791c7a90f6d3ae600c80bd1d721d7a3f0c8550fc13c8603881ef0a9205a240dc88d103520b6405882c9d8f3b1c05e4f1f8f2202f275dc0bd1d7606ba70ec0bd09fa38743c74f1d901e0f8278dcef9040d3c663bd87868537025414d4f17908e202c3c64eb38fc221543c542cf813203dc1678eb29e2b085c2ee480f9126203a3b3c767108d3c4e5348f11931a04bc4f34f0f90aa1d92449c89511251e5e3cb80bc9cab190c35d47db8fb6395418b4f0d84fa0e12785c4e909953c2674483589e0f145436d4f058e221d2a781c7070e593c061fb8e8f81ea3b12451c8a511463a3a3cec79d113e1de277fc4e501b51f3e07987ce9d2f030c0648e969dfb0a7405e8eb90fb93bee44e87da8fa722343e94ef98f821dee446877a9def06fc1034ee980d63ba277ac069017a3b2c0ab4ef3880a133a778c091056e029a777c3591ddb3a243964eeb8fba3b3c18c4e4b80a2392a774c03d00f13a2e745872c8f0b227c3c24e9d9d3a0c62773cdff10b13b5e04a806b045e3b5c14e87d11dcb227c3ee4ee380d63b5a770c09901f202ba76fc1d3038202f40528ec78f1e22743c14a3f81c60adc18c47cf8132013c057476b8d2628fa3b3c0bd0ed61e623aec7cf0fae1d743b3877710563b1a3c9c79301793b1e763807c9dbb02f421d8793104f22344134edb8fae21544154ed989d2170276bc22f04e53b5603c8005029d3b4e05183171da31e14767c89f0fdd3b3626f80da9d933b2405e47a9911a1ea2765c7a9111a1e4a764c7951c8e053a3fac7670fe93b1e004843a9d8b026474b47a5913a1e92761c069007e039c0bc8ec180f23a6e05e8e9b0eed1ee643a87b89d7f14d42e04eab9d561f3a75ec89d0f9d1ed644f87b4904722744114ebb8f6a3ae644f87909d6f1ef41044eb59d361ef2759c059015d3ac608a81668f571eac43a87d49d5f053c03c8ead8f4a3aae44e87769d531efc753c89f0f39390604f8e409d4b1d9c3eb486d914221b2751c7d7017a1d9c3cb4ea1845e09c274fc3171d3b02f43f68e9b913a1e3a74cc29107ed3a5e02b80ae90ff22ac361876f8ede21fa3bac7070eea1d2274ac4f3098d380e1308e5a900f1c1c70147738ee6201a3bac77511453a4e0b083889d231c243954e8f8e0e1d2a746c72f1d170d6c744c8910ff722843fd4e838e063a0a3b6c8930eda203c1ed47758eea223c3974e87861e0f6a742c715086a14ea741c34306c93a0606c85be9cff1c7c4444e7d8e0e1cba73dc235006d39e6389874a900722944014e778dfe0d141b247f9914622943fc4e7586760d6a739c14b06e922263a887378dfe1cda3d8c8890dcd1dc63b887b09ce31db44028374909b229442647fd912a1ff2737c031006617fa736c23f060e0ab2735c31504060f82734c3030559399e20d8019102e22743ad4e658cfe12ac2634e638e8e1b0445188a510f139861d083a51cbf02741198305055904f61b081190279397604f84e7081612c272dc703075e0d8a72cc18d1caf045409e4e55913a1fb2729c3ad074939461d887449c9f031c06b821c9c9b01d422787210899392e03780fb03320232724c8291c8f21d43d54e45889e18a431886fc846f0eac1a28362846b08d411b86fc9c8701d4273844c9c8313a42584e3f81f607840c9821a9c7b13c406d4e3b89c638e60f285b89c6f134c2804e358066101c204814506c21bf2719c0fb03c2064c10e4e3181f601bc0cf848d011938be0cd858e9c5b0634715c115027d089606080cf0441087e11280c3043d38a62e98e2789c6147a712c0d50441388e08083369c4313f470fc8231c3b227441e4e1b8272095c01b45db8bb61d122e8c5d10e8938660f2821b043a1d5c3a245bb89c201d42398403089d16de2dd80d70b6d383e2708e0e9c2f138c2de4e1580de138423f844e9c2701bc07f848901193846270847f0899383e23f851e9c1b1cb43038e0b9122216e450885a9c131a343a24e078df61bcc13f83889c0b1bec37981e703d20e1a285c50b0a36036a701c72d0e9238064478dff914a228a092c125037937f6593855f161937ee386872e9bf30c4c3624df784720c0c1414df586260aea236c43508d9) (ReplayFast.packedGroup 6 0x17bc338503f8eaa0ccc1fb503d903220fa7c8c7011f2117c620b8604865f17cc2f88036863f0c7c197503b875a1d1281cc80f07b90af618982bca06f0a943395035854a0e7a819c233055940c604b8095205140be449886ea05b0c941f7502b89c6147406d50298bc6198a813c06b1056209c7528793001e09ca812c09709b6215a811c09901ea036a810c40308ea11327a6cf4d0c413bce77984b09f4b040c7d2501f8f0a209280ec43b20373d5c03e4f6183ca040c7b05019838e028a80bc5f50ce1405607180471141404e020845d087640467ab807aa01f00940de500d8b3604927e3c0a31f8e082278dc3d903ae3c6a805c1dd06e2053a79ac0e905de08bc79a500982ce05bc2a481aaa00f100c2aa8fb2a00b039402380a69f7f19f47df4eeb856208ac77550038bb21d127c7c03f00f918de2fe8f8e8c6b00cc08c811b08aa18d431b86fca00316442e04fff8bfe1bf27b8c0d504353aee17f8336881b103c20686fc9d4302541788eba9b770dc40858ea10f56053a1f5cf711b750fa61f583e90e893ff6270844e9ff711ec2294ff9822a063c09f4ff786860d8a7fac4ed08a9375e26b84d51bae372c3168477089d3fce03881ed01b53fc601d84671fdf38d403d4fed838202927f5c67f0ced3fa616880ae9d6f1e9475b4fe7831a086a7b7c0711edd3f9606f803b00f13f8e1e580da9fc30bfc0f88f629fbf1a143a24fdd83e238f27edc13f028e04641b14fd98d721adc7ebc5f50ced3f562e484fc9fa70fec21c4fd18d52036a7e7c11502dd3bfe0f680711dfd3f3630c844e9f9705a4019844c9f9308240528fc78f0a1efa7e2ced5085d3f0e2788fa09f3713b47cd4e3d861a38f27e0c4ed0aaa114a7dfc5ef0ced3ef63cf87869f7719ec33b4fb99e6213f27dbcef904113ed630a8f7a9f6713b42264fb18f3e04ca759c0ed038e010c7594faf9c6a01e2759c2b31d653eb6270844c9f570d643fd880d07b53ea62e4820887173e9c07a838a9f4f1b5436887449f4b174c11042d785ae0b543a2479b8f4a1e6a7d1c8571d6d3e8618686b89f3f04cc7cec7a10ec53cd6159803b1e693e6e2aa84549f3308d41344f9780fa3aac7504f958ef601f27c9c403089d3b0e074846b1d853e161fd843a85bb04540b342d985ba1d0c16c4eeb85ce3bac14e4f7b880611dc2174f6585aa02ba7afc67f0e893d0e018811f06ca09a2428c615085d1b9e42886e69e7f1dec7944f3b8ef601e279ac29d1e7a01e2759c0a31d660a723edc095056208ac3ed4f2f9e7a01f276bc81307b93b5620484070df93b4e15780ae9d871afc26b84fe9d470c341ea4e4581c6011415b88a49c6b1de43c280a487173e1428f438387061bd41c5408180ce02023edc2e70fb5386e0118f7a914b024476948a181223d7a44fc06b1d45227603a8e44912b017c71a475d80da1d72446c1d51d85222e09d8e1a910b03ac7a1488185d63b5243bc0751ec921d60ea8f3490e7135479d487181223cfa435c2ef1dad01f6033807c80f3019c03c407f80ce01fa03dc06700f509c60358270814f0244053429d812a0a720d8c093036106ce04981b2887b01b421e443b80da10ea051c0910145127e04b849e887301b421c444180da110221fc06d087d09de035827684eb01ac13a415780d2055a0a8c06902a1054e034815282ab01a40aa414f80d2053a24ec0970939128604b84a0814b024405247b1912a1ec2434c89510d1213e44a884e900b2254402485d912a21723f2c8a10fc91eee45087ba8ec322343b047cb911a1f2a3cfc88d0f3d215e44e8f2e8eb722743ad4833913a21ca40ac89d1065204e40a88129003205440047eb902a1faa428c85710a120c642b883090cb2204438485f910221aa417c881105d2156440885e909322944244847914a2192405c80b108d2086405882090a7215443b47cd90aa1f32293c8750a4d212e43a88528f8721d43e14769913e1da23afc89f0ebd206644f88188f93227c3e446e791161b9a424c8850dcd149e42585268ed3212429340198ed200623b2c76500311d8e3b180188ec31d8400c475f8ebe00623adc75b00313c6e07380671e350f060ed82f107813a860358ea0835f074c0d74e77875639da736c09d1cd939a604e8e68827b017409e4e1180ea3842707c0ff1c1d38a60818e2886cf1c0c1b343698e060da2141c07305050ab604e82ac889f01d4227416780e2059a0b6c07102d905be038816e811b01bc04640af813202ba0b5c07102d505a603881688c2f1c0430b43658e060d921b5c70306d50d8e3818362824b026c09241bd813606f2228c07508a1114e03a8452889b01d422642378e0608da721c40b1c8538c602a8e309bef01cc6fb4eff861a3bfa3edc7db05393e4634487449e373c6c03c4eb183c201c40c68eb0835f024c08681bf035d02062e4846b01013e3e2fd80369f0f01c47c34f8d857e3e2e3ff87e991021fa27c4c057027d3e1e0f781669dd303a47744f858986176a7c1c3b105b53e061d98f7f8d1a0b6a767c2eb01da0f6418b47dd9d9e1f72704c757076238227bec68d098d38ee2e98e3a9c3338641d8821a9ef700cc0a24f798bae087a7bbc5d70a3d3dd60f285cf0439115603a84549ee716f42df88098a5216821fac85510110fb61fa873d07d93dc66c183711a2d20ee405883a8f6722743d94f0f8122)) (q (ReplayFast.packedGroup 6 0x75437e8d671e4e1ddc3d2887502aa044c1b88d3d073236e26cbc075127a01bc63480711a2a01cc6c084fb09f2033c09481750216464c3bb87790efe1e943c287f5201636e46cb8cb1232a464489981a0a32324f4037807518d201c48c88d14a32b01d40398d810182006c6d28ed385d23b4c18c4d9780de01d4634803d0252033c03880a510e2071c0e18d571a7a0e6c8998d97056636928c9c06f00ea31a401e80711a2a05d403c4d2f838e3ef264ed1931a5e070c64e5193838e06fc64a519182ea22e28c7c7070e8d46362558670a31715a44a051858b3a403a49ec4f9230a24f28c4c2292295432e20090cb1ea212728c2c45908c201bc8c28c66a30f100424e50c983b24322807c0cf201d4616014801b08ae460e325842ea3031fec1ac517d8bc218128bdc2470c193ef60528fbd02651b2e17b82e918e21b2c6315151918645f422b807500de00a400d917b18d245448bc517b88ae01bc014801b08c211648bd517fa2f231a28bec6551225407600b800720391076020807b083a20643bc517ba2a2319a8b2c07100de45928bcc46108ce370a8bbc777104610e28bad01f014945ce014801b0c2610ba8b8c68b0e893eae19d8faaa0270fec809516fa0be41ca8b6cf2d063145ae38786951cc5458e8b1807100de45a6637817b189d45968af9165189601c4037916782e6313a8b2c07122be458e0378c54a2c3009400d813ea2bf457c0bc817f1985457e66981751a09055e13b87ab02ad1ee63dc81b08da3034c06086d0a2bb033c060821ca2b73e9c28f515987b6455e40988aca2ab05e40bf8cc4a2a70eac3a248e591ca22e2461c65522a522de46188b7086a22fa82ed05d06c5454e014801b0ca2193421780d30182147c03a806f1b9a31b46e2845d12254546326842ea1f3034c06090f8a29f1df441484610872002403d514d86520ab2813c2e9204d452e174889e8ebb1d7413951498696451e1d683a0a28b079c8a1c54b032e05a28a0c3fb08b610e289fc229227b0bdc1394f9589fa3e54420513b809e03cc046513989a6127420d881b106d44de277844ea26b031c06286baa26704041f282210436173c0d35131821a070c0d8512f85da038c3c94839893e1a944298838a25b03d4057512b8a5644a620986fc831b06340b45127a0721cc2892cb1b0b4a27a283ac3a920e9448e53289e3025e2622890c753223f14542ee48e591ae04bc472511d80e205a401580daa2370ea43a251198e4a1bf2728c7571ca10d76371835ca22f178c302511583c6426a889c4ab0999444634885e50cb9443e1dd83dc9faf027c04e8fd6a21b0fbc885c30f0d8544266e48c7108ba3742883cc5f1afe11746c051059aee360c32d8d88a207217443e51018bc6181c82fd05f10c543fe04c809d0d16099417050fd909a14f2653c2b7194d43ee2008eb8a1f31b2428f50f7899a1b46368851ea1eb15dc86b50f3842e0692878c21707ed43be6ff8748a1db1a0c3a250eb8cee19e433d86b89993334c66481c1190923a634288e8a1d3181c873c8550ffd43861d88099013a0cb487050e5867604bc1ad50e38e42111a353c4db0d4e214c3cb48e9813e026428a84ca917b236c45e812f11d139ce38c8e728c4f189c37e50d987664362870c68705bd437e2f18606a1b309641704809a1b220223b9c70d0ee52026064802b02de20244964e719ce222a286ec099013634ac64881c719911dce1ba872f0ee6226a86dc28f07ed413e381904ea1b3169446d4809813e026c404508f8076423c03d50d78e3a1cda3d8c7b1115141b61d8906ca1ab1c742be8888993f070c64f50d39d5a053a29dc6dd0dc214ea11fc23d047e1bf2868c09505ce1e5a867c5cf0b7d433603582290eb5432e26d84010c3a1102864c1131d95431e09d836aa18b196415650c38e1e1d22860c101217f078c06d50bd820242ee0f280daa173371c2338dd8a16f33bc2338ce8a16b13bc22950b380a60232451c8a3111d42c6705872ca15f14ac2a9840f0df942b684d80db01360e92855d02f0cbd42a6361876f112d429e81c8dfaa023404421c50a589aa118480d843e9dd7196c7754d2188d6119c69050a38cb6127a3dcc7b90f120292850c0e50d7e3b460228ed0a13f3c64051509d809604ca84dc09d060a036a84cc67f0ce5425e07480788f3b11a43ce807aa12b0bfc1ea479d8f3a04ca849c75f0ef142460f183d4a11f1de43c288709d9701a47654f3d9e7a0a6a846c22f0535422e0308036a11303ec0cf808ca10f17dc39186fc86570cac1d8868d01560b7a842c3fd07f636c23eec2e7062e1f7414d429d85ce08ac158829c9da30adc0538ed10631420e35f831aa103079c08e816ea0ff151483ec4ed08a541862739060a0f71c7c39b50798cbe41de1da8299073d41d61e3834b073d21fe43f8748a0e7178430350718c4241be4238858a0db0c941fb506b84b20d8a0a3c7510e8905060a3801f028141a63498748a0cf0c141ea4fdf8dfe1d347ef50658cf61d12831c4f10d714186205844e8c171b8c305505f90020d6282ec6f90c2d416e1a283a4a0a71c1c2f784ab20a619c282cc725070d415e1d7826106d541563a98744a0a71a3c3a3505186760eec1ba504f875e1d12826c34306cd412e1d78364a09312ac2d050478e4a05841c35045854a394a330c6930cc1410e05584caa083) (ReplayFast.packedGroup 6 0x1d417482f505de36b41cd8d92991f07540bf80e7007a019476048c1837e01d469e42d5916633643688075018201cc038801b192a23040df8ca908ce323c64e8d371a8e02bc25d82cb05aa352469c8d33012e134c68082ef111932a603a919f197932960ea8fb691833364368817f118222cc2e180e7007a01d40388c8f00f21df43e1820903aa074c6804c8f8e86403c8cf8c8e992b1b440e388d6991f167426548c191663364368817f025201d4038806f1b9a068427d88c0916701d40388c8f03aa074c0eb8d011a3e0e4464781d500e23364368817f00de04a464a85cb1976068c4594c9580e201d45e0845701a603048ad4c8f99b21b440bf80e7007a115c06980c1191e147c64a8ca519523e9c03a807117822e5c0858d2e9953034c06084570a3e05fc03a807100ca130425b8fa70dfe2f046168c3708d2025c61d85850db21b2429a8c0d187a136c6cb4ca581a6030422b851f00ea01cc5fc8fa6992b115c06980c1191e147c66c86d1194a1b6435e817f01ce00f403a80790eee1de43bf87b30f0a1fd48cd8cad110232e41c881af1929329606980c108ae323c28f8cd90da205fc073803d0036130425b80790eee1dfc3fa8f650db21af4073803d00ea01cc03286c9194a32a46c58d8f05da4092654c0e70182006c7694ca580ea36c404b807500e601c46bd8d0f1b5e358c08590852199323e66c86d102fe039c01e8c8f1e761f02647c5c319b21b440bf80e700ea01cc0388209038e46846528c9d191e32ec1c88395197236ec6544cbb80ea1b4466c91a1038e468c25f8cbb08d2172c65f51a380ea2e5c2e851a180ea1304261919f234230b42e851a180ea11a48d085cb1875468626185d0a33f030400d83ad015d466e0e3919aa33b0254117875ea33703840525199815e132a8cbc043038604ca8cac79f0f6d3f260e38fc8a327010c0708d2e9f6f05e47db8078a323225c39851838bae35523b3c7670a0145ce1148270a2c71a5430f51558d2a0eec86148c79896231c67551339c0231a42348dc29c03118c22d8c669b2f03a417488571d961ddc002807899cb01d46728cc7998e118c670c4611bb1331e67d8dce916f30e42338c2c8da3338445b846308c2331c3688dd8916f331c67080750da222dc67dc46b1b9922de03a8dce8da31b4445b8cc70ba601c403781a922c133de7008e7899c3331c6708ce499eb228c7814ce580ea01bc6348c6f08be31b2670c6d1198e01c403785d30352458c45c4cdd8e1a3bb473a4ccf804a006c0a240298052006c380842e998f1b442e588b70da2331c66e845700de1734670845916fa319c8b98cce99c3331c0378c6c8a7714ec30f4cdd998e3366037807518d1331e3688cc708ce105c2e580751ac9331e36888b708ae01d4014801b0b961734663842f22e61c04667cd970e89331e8bc8dc4998b35642308d569913172c6e246d18da224ba4a8c7fb1ce922de45b807519d522de89986d108ae22dc46380d3018201cc28f90f919e6337c30e864312a1231e2308cee916f115c899845d118e118c23086d1018201cc03880290036460c45b8cc519c233d467d85cf0b9a336407381d522aa21448b9842f19ba1d14300803f04523c9c3bc877d0f921f0c1268209055e02bc64481c1056a333c1ca8ce4916f01c403785cb0ba633dc6638cdb034605e445b80290036462e31f842ea30714d403885a92306331467a8cfb10a2173c66e900f19b2333c073915502263c9c7568874a30701bc03885cb0ba633dc6638cdb034605e4260900f191633440e088b2a26701bc62550278e56212444748bf82f614dc45f4edf9052209c7238793001a0542368c5c30da201d40378c6909f61b4422b80d3018201cc0378c6d18be147c87c8edf18e13c1637b86f10ab13b7e30e8643126d34a60498ede99db20d43e84ce38eaa446a650c7fb06bd231e014801b0e0210bc5d6483983aa34a236ac03b1d811b4627d845701a60344060807500e6009c3688cef19d62ea466f851f08ba1af467484b321f233b47d38cf309b2100417b861d1072196432d8ce3075a0ab2368c8c70da2066c65046d189f6115c06980cf01823c146108dd90a3e1b4436a874507523e92782d1512315328622b91510b1d231e22b915100e2231c0b8856b0b1e346c0bc8d5a918f13ec22b915101a6030403a807300e201bc0328ca10352231c45785691b9e346c6c38dd91ab611740ea851f01ce371c39886bd0d921b64259888f1bba36a46ea8dff09ba0bdc30e84010d4e3abc8138f0508813286650845722a216126b2cdcd195f11746e24ca189f6115c03980710052006c29a913308ba328460f8d851a3235646e285470a82039c0ea842f10a2183c6b486fd1e4e1ddc3d2887502aa044c1b88d41073236f2650c45d08ae034c060851f194232ba428c02900362142657c45701a6030428f845d0a6a00a400d918301a6030428f807300e201946bf8d131aaa43e436c80e703aa37246d1807909ba0bdc30e877b0f26409c00884409943030400d803b007e328460c8caf1aca1b5416b80ae994300a400d842f09821854650513380ea37346cb80d30182147c03a8c1b1f4d365e012801b0756051227dc45722a201d4039807100de00a400d84fb127a306c6348d811a2a11ac8bc8dcf1b2e33ac2c785851c5e10bc0b885350a8e15046ab860f0c2a))) (q (q (ReplayFast.packedGroup 6 0x36a663c4ed0a8a4082662c247057d32fe1a58384997b0eac1cf4cbb803e00cc2174cb9a05e1cba658ceab00f132b637d838899530d141d583a0887b0fec21e4ca582da3f3c0d54c9f85623b3a64bc4eb060e19b435a475da03a1d7264ac8411e81323e2788c8d83e216f2644c05d0289034e0698c9f1a6131ae38a870b0e222da2631c9850b4a258a630cc5715f21a4457e4c578d2a1a4c57a4c538e4a15541c448b3807622ca624d1030d85255e03780f31c79255623585c90a051eae3d5815492a708a417a8270927b01447fc490f8bf200da47bc4031f59230e3aa86da91830ff424e48bf8c5a44da11cc2391cd122ce06f909f00f122be0f080f51fcd2146274859d0b7920ce33f85fb095219c23e5c03d212d1ace0f683d48d631ac406c86b28f5f0a9416d43738d2a1d24454880510d20dcc37186208daf1784839869520e106ce79181b28da7016c057456188ca011c26a83fb0ac24504368cf4510491586232804701ca158420d903d09f91b2e2b085671651163602a848f011913ee011844c8973187489e43eb8f0e1f2c12643e980863f221efc7d104e10b560ea80ed1d95089614d87e121a1034e0e381bf192d019606780c1043500a6368806f00520194069817502ee31ba069c06505aa01c40378c4f08c6346a032c06500521b4409485cf22c9019601486d1025245940b8915c805313ec014806f05aa01946368ce500e601c42e7893d22a2255411288f707060ed40694225a2a225540378071189e01cc62f837101a733d44ab406580de01c401482d50da204a41ef8e0118de08943d78e47105a0fa40d08c55115e172c0378071189e075416a807318be115c06980c100ea019428f90f90d961b648848c6309ba03b405e43e985aa01bc63383fb1c0231bc0398c5f08ae034c06780750bae43e488484dd0c3a110429a90ce844b0b5403783df0052115c7008c6f044a175c06980c10a3e01cc62f8071189e1b44085900b18ca2df40678fa707c60882112c06f00520b541ef8e0118de1b440388c4f021604a422b81a118aa07540a88535044a45442c643df8da201bc0388029189e042c0398c5f16fa0b5422b80d3018213046248043096631ac26c840107be147c1f587a720160fa463281d918a60e447d343eb812201cc0378c5f01a2019401388350f0a1d7c8ce849f0452318432c8c57055a0abc16180a701c6318a1f4c02900de1b440388c4f08ae0b541ef84f30216054429a8537118231ba1efc6d100de00a42608c49008601c4627810b0ba6315411281d5233614d43c387a902a1089603780710052313c16a86d10252068462a88bf0b9631ba014c02901d2037c16a846108ba08946d38da3098232aa112c02901ce037c16a845d08c6115c06980c1044a1b6428f83df0982460c6e343df9932175c65a42258052037c16a84610182006c60f8cb3044a1b4c36b8fe90e890896672807505aa11846b2802901be32cc0738cc5183e034406084c507d20cdc1689003044902d63e6824c80531b4401e80790eee1e9416a84610da201cc03883df09f602d46728d191b0a042c8058dbd07d6173c22b8029097208941f3c3e722350fae36882d508c201c468c810b00e636143bb803d08ae374c04b8401219a21446b440b587be13ec3bc87850eee20cc368803d05aa118c22b80d301a203040398071004e130405a8d091a3632342eb851f21f212cc35e86d91a3a029c68b8d0d09ba187417686a50cb60abc32c82ad1a1502d622b80290eee1e94368803d05aa034c060807300e2042c45985d70a3e12cc7d388c302a2054c05a80b903b2243c69f839107d5243e3bb881510461de4039806508021274220875f0b2209b48078d3491870b5423084570a6a23064618584916701bc368812900e222ca27dc06f0da204a403881a111710f7e16a846108ba118c6e38c8905aa11740398d7f08c237143bf87f50eee20cc75e845701a60344060807500de009c28f90f90d7a1b648848da309ba187417683191dc61a9415790c51b290b56368845701a6033c060807500e601c466c82d51b0234540ba88c107be45e46e685d70a3e43e435e86d91ba2369417680e91dd21dfc3fa831b07ae08821efc2d51182173c03a845719b21b4401e82d500e234540ba88c112a637342ad80731b02454427d8955191e0f7c1da8371070623da1efc0751b4a07cc6dc83e5121e0f7c4078730991f115c039806f061e214414b495380ea034c06780c10bae130428f90f919621af436c8dd101be01e46d282ed0efe1fd418d83d71f49230666c86d100e201d416a806f0252331c459c1a70ba6457227ac31307c10b5603a8d5705aa336407386d1007a01d403884f51166329468a48b38b8613ea27ac8b300ea373216ac8b319b21b440bf80e7018201d403980710036071c0df82d51b1a348c65e8d4b03aa02bc15784f5059e0b146b78da11e4e08a41778f3c89eb01c403a8d2300e636346d98c951dd23abc3bb8de11df60e6c8468da085ab01d403882d51a2907de0fb831685ab01d40398d810da223040e3807519620b544598cd900de1b44094807109ea0b3c1b581a111c913d68c284f489ef16740de44f5992a030400d80af0d1a0754235817f01ce01d422b84c700521d146548c8f09ea135c26984f71bd637a42e686c712a532a604a80971b3e0e6c7578dde992b) (ReplayFast.packedGroup 6 0x492618991589de713a4779524787763b5c8295245906a20fa921c5070bb9490606385c09ecf143c7b3523f8a2e141c06d523d8abe2c1a82fd05f0c0d48ee39086fd121f17dc48752399dce47528e3d1c7006d48de79191d491471c1c4515191a322181a8c1c755230548d62af8a28a1fb43f44475233862637e42e383e0a3fb0cec8fe523184a6097c01b4e938e4a3a4a917c685099d48b63f2880ca45714ac8435229902a1e0a8c8c8552321089617382249d3b03c435f82ed1d39409e3869026a38b136c24e42bb85320aea705c72b1c16437a877d0ef10f145461dd869322a12d761a591c5197d2d6e144838896b32d645ad8b5ca44f3b9c86f52258b4628aa8fec24723f93cf679e90028a6700d40188532a007178c32f476b8d361daa15fc24720060afa873d10921ce437a911c33b2203091c8805221862637e490fd21907b5421627485b88a0b1414842521d80ae050a8f5c70b23d5486e06385be8ad715ac57752198ede204290bc4f10b7148561da829919793a5624d8e94a42714ac37e52118d264742907c49b082e131a906c69320a5419e1d290670741482e18986c2a4131bcc2d04b5b8d222d6a17dc2fb073d481e34987130e8d4816349831323a1480e44b885f0c414806189876ca3ff109c30b50aba1561cb28fecf8d06b147ee595856915e147e6595856d13250dce3898372a3eb47d456451f794da298c2b48a56a3eb15a455f51f389c6128c26351ed89d216fa8f5c5e50d221cba7f8d1ed1fe247aa8f8d1df073d009e0138241054e036a8f7c6cb161d47b65828b290ac62b928f5cb0f0aba2bba55dc7070e1a1c2455d51e98bca1a4432f51e787061c9a8f2c3a1074602748ef51e3813602741d151e1818e16e28efc35106a600da8eec4cd01f2147a8edc31307b5476617d82ac8cd70e7c33586fc9d5304cc7548208a3af1c1c74651d58d26463a83cc5e50d3641e486151378e4644da8acd1590e91474e1e38cbea3a342a478151cf9e06223c6ff91a8a007400c3f351cd964a169c4f35139a0ea0f1c89c51cb848e1c1c8c28f02a0bf1b7c82f51c98d0e40ea5afc5e516bd471e39185f90df9471611c839ea34f0d2c8d38117074929d61d283a113770c1415649b9937226ec2d28a749373168c2d389b8a38746f430351c18f9e133a8dfc6f9073d46f6705872aa3771c8437e51b984f617e4120518986960f441cf4cf781da46222e2c3bb19ee17141ee91571cf133de1dd8cf71bf546de58c85a513cd46d62d28a60a3671bfc1a5871f0df93b8e3438ee28edb1db43964ac7958e16944e851b1963a16944f551af8d1e0c3c36d51ad962a16944f14b13962616942d189e09f570eec7d54b139626169c4ef50b1a162445a8d5c061085d46a634d870f0e8d409e19d9026a19f09fc86751a786960e9486281bca3471c7c1c2472f886a158c8d1872ea34b211c44751a3912e217c30f51a1848e1784874d0e92211467e2f087091c1946762f2869b1ec9466e2d38b28a32f169c5924e87876a3a1a8c2c8910ff60d643718e0ca3070ccc1f75163a1ce0d7a8aec5a714c5456e2d38b2aa2a34564829514f869645163918388a27b1a8c350810b05a93c267848dfaa27308e465f48c38666230a7adc3351eb544de13f8384a25f1c243965129848e442619d8358a1ff104489450f98752051a87ac5e50d361972868c3a906960f1c1d050cf8e4632fa477c02911dd104e20985fea19b0d2c8434ed79dae22b2862c34b07a60e7a784c33b1e11430605682dea1731c6c31c4c578762315a7f4cfe90e5d429e06b83d492cb08044b250a58762051a490c0291241427e1dd90a6a12f00cc0118142a10b144c06d50838dfe1d3c3a250718a5600da78ecf1d0e55414e38983bb0e9132e63848cb92221410680c8f239e4622a2296c52d006d40f61c3902183ce04740de501d8206147a80cc70f0d2a1d1a804d009167d403e67986bf19dd403685b8c4aa0131a5459b50038ffa0d7a57bc6930d362bda5acc6930d362d627fcc6930d362ce27f8c55f0ad22b827f4cca111213f9e29686fc9f9303c43c74fc7a17231ba7dbc6e90e893e9665281a8828f1bfc0a34f958d222cf2451c8a30e5d3d9621a861e98af0c941714afb98ae2bea7a1c6930ee920064008e749e7b219445587489e7710b413386169e47224c7814ef18d2a430a774c1df01b53b8e19688c29da71c1c7064eb3a05e1982489c02912253abe2ae8b0a9d47045c0a24ea18abe260a736c1df044139a619382e29cab0c1c72a4e3d860e1ada700c0eb1f2937a60708fc69bc307bc8044ddf8cfe414a6ddc1db1d41020607580809b6704547a148a581c622926d8c04b02692556075895487d303841f44daf8e1e458a6d6c0eb229d36861fe91389b3f02448974d9781e2420a6cac0eb214918d627786349b270b9c75949578132255a3d7c6810f5d363e08691969b1b01147784d8b80d646726bdc0e50149359617f90c09ac707948674d4b808640626a4c0e51fe1220607688809183134c460485183d621426a3c1eb09ed34f6021919a831b07840c64d39823a451269bc3bb1cf134ce0f88ea29a6315f486b4d2f83ca3e92438c0df10e132f61a28cbc9a4719f48204d1d876643fa68bc74f21e9343e0f5900c8cd719ac7364d0b80b209a2680c6430ca6113a3aec61d0eb933962788cd9860e)) (q (ReplayFast.packedGroup 6 0x21c2ad81290e721bfc39f8ff1265e4a740d181f302061b6c34786ff23ea491c8fd41a38e061bfc8fb81290ab6021c7f8932f253a0cec3a0935723ea068c0a48e70a6b31c0c37f91f7253a0cec8fa8e719ce247ea9abc213207d4d5602a8f6aa6a71c047b55351964615b44c5534f8dfe1c0c9a6ca6d132204bc4f5534b8e0622f29a4c15f03ca068a738c3bb1ce14d1e37486ed00e201d42ac4f558e7e3d529a2c7390a364d0e10a85dca5cb012c972438d8e460e32913d22720d142ae34085f50ce5343e2f28691215519ae1ce8d0f0cd54d0618792aaa67f15147214599882216642584d6f848e1b7262dcc5b08c635ba99ec0e91e4d4cee07d821ca51b4a3401b52c789e24b1a958c1eb25614ce619e835aa66f0f641758e44a66b4c8c79353338e4a05842ac4ea982160754754532f82c2069a695c6930cbd335e278932e9923335c6958c90a5df135c9774d2d8fa21e146c64cdb8a2a131a66bc1c71921335625384148ebb13743ae4cd181be01f23ccc1d701de1e6264dc4f10d69326627084529927324c0e181bf1935324e64981c71a59321e64c8c86999b1d5c14a93309917322c66881c119b5332e66581c119a9326666b81c11999324664c81bf192134ae0e18d2aa6630ea41fb43eb808a0adc1f58d8ca65f0c3435b47f38f861fca8b4d169030a05e468d532d8076028a995c11302a14ca640584fca64f16440de53258c2a4c0a991cf2d062d4c8623988f6a63f100426c843aa63b00ec03d531b83de05b23eec22b05621f7274fc09505ce0ac474f53199b020dc46dc531790421e3298ac74f0bb9385e0f78e169f5303bc7d441e7823a079a989c0510285088e07d8222a62305b40b580c3003e0232987c4e7081611527eac45f1fa94b8e33e92e2a61b01a40358376a61744ec14b4f838d0e3e0a984c11502d54c1e0f6816ca30b0ea47f18cbd1e9e0fba82fc16103511b768c286dd20bd46168c2872ca2db03a48b6807ca60b134c27f530380c209a2980d28b006e04e41b252ff8e121a6c3a347b18f621d2a97ed269146d421e3819086a5f719fc0a351038d82440c302510d8d2a41cc96d885b076a21ec8864c498d2a312483943cf879e0fb297cc3b504d60e1297bc85f11554bd61d78ff6a5e709847fb52db9de23b9c83952ab8bc6215443292db0c0d0fce34992ab07e60c3c8e852f187620cb43aa83f29cf301849524e718e2639c473c4ecd83be026c0818ecca5df03c47a04f3780ce3cda3fbc0f1063213fc40587f6a5db135429b91408607027418180daa5d713642008438a5d311cc80352e7823a351a3cec03d0f394b961fd845b083538f63368e3ca5c717bc33952e19b0e0dc46df52df81d201f2497c5f5206d14f608585250a79242e137862091eb242c1dd88f491af24bc2d388d69df3039c1038ef900f54b7603980710df21bc41c45093a12601f296dd00304860a6416d5035875a40d281bc681206d4b661d98e828faf08a43eb89528daf1c3c36b4dad89aa36b26cbc2ed1b2d4b560b992d49e771a3479d495783e2255a3d7c3ad0f5d36360718d8ca22719fc8894d4b81c2352a954c3ab2551063608a818ca5971c7c3a792caa5af05dc7d846a7812e1a9a764c0691d91375e2698dd69dbf01a476f52d583aa4a8a808c467008201ea43ac1791b5a11847238875002a001480850c981264322969c0531cf527260fe89c8a5a3162c61052cf80a20232835c3b320d54b361d98744a597160c39b52c98d0a1b6a81cd0390e593a360978e8ca58f0c0485e52c5811605842bd81a6a58733c463781751a354b0604c809f09994afe04d809f0b414af60b18f04a577058c94d8558a51b4a1c94652b98136027c0648f728be705641c442558be6095413c834d04814ade13c8240a53b4a7454f52b580be050a93dc34b1d25484e392921298d731ac93d52b3a26a1b6a843c343210d459e3558672a2bf457c62a916718953f9e21a8b509b231c847f34d61813602741d24ca79b22329c6b052a5813e4a92958c1f107414abe9439118a55b138c2df51198a524462955c3b5100d079e0f381689af7011c6bd52a9868a0d92953c1e7023a059a952c405006d4a8e0858150a5430cb4171529f87120e140f68168a53b2a542b48a86a483030c92051eda3da168235dc30d0d754a6e276844ea0a31c4c8285299894e131a94bc723250e1bf294ac10b03aa3b2a949cde103414a461c4928f82421bf2946c7251fcd4a2e1a38349006d4a1e1a69286a51307bc0d45287869e00da594c97d0ada2b922b5c9910ad62ca2938d27115a514862908e84a3f747ec5a451f5a3ea2b4a942cdbf1b520f646ad52838a621682940c11902361bf293fc34f070949f60f285bea4f71c245a652799e46463a93bc3bb0ee93f8e1e48fe2a4eb2c444c9856515e141de83b9068a4e7159c4c75271958a159c4bc4ef39de6132a937ca1f0ade259a936caeb0ade2632935c56f130549a6514856712cd499e5148563143d499657585631615498e55f856315894986585898d0aca2baa92fcb0f13221594577525da06632f292dcf870ab12d3e383870b169d22ce15b88b2a4b3031406183d4a4af100c22852558bc61972929c14b1a3541de83b9002a4a348c41b1524f87760f6a7b2c693215239f253cc6911ec9290e521824714f1492e1dd924aa49b0ccc36d524b8d26) (q (ReplayFast.packedGroup 6 0x3fce16287ce9eaf13ac7d04f0b9e3221c2776c49b24a93b6e37f8b449ce303ec8594e39a0e61884121826b052d383e2308be69b2b09ac3104ccd8c72195a305c85b0c164602495c59d1c7124a607580e918212496796831a82a7042c0a94231845208c41ac48e58e1a202677691088f2b1b8c1ac443f9eae4baa1bfc2a520e9068e0d1837f02ee06040c1934f0ade10fc09789d70c8e194c4f289ed208227a221fc70311ca4d2c21f437f8346258c1bf87698b4e261a1bfc1a308320dfa3a5c32107dd11262d780da887f295c3a087390e062ef45e88b7d051a0a5432384851c7e03ec5f983ef14ce306c7ee861d184510662d48c62879b091c8b7437f8e06260c4ee812f14bd068e2ad8129083210fc04581a70356084c1e681a306fe1d0439c873f0c8e0a2c1448df707de0b6c1848ff308920a0a1bfc3cd03461064094855b087e022c0d387410e720dfc22ac28b07dd0f36094855b087e022c0d38809258a24aa0d1c43f0832022c32381a30e821ce422a832107de0a5c1da83cd04861c0437f874b16662d1459d92db16911d2e3a5870119ea2cd23a5cabb0e96467c59e474b9e461d2a22ac43f0ab6106404581291ce206ac0d381e10426085c06d845509462c4a22ac419087e022c094855b0356084c73881a703c2036c37486ed08aa16cc2d08603a3a6420222ac43f0116156c09484190356085c589444983c21cfc0108031015e05bc9238f0a887f10640d187010e821ce437f873f087e01d42248087010a4d4c22a8ff11c1e195c149829508960fdc1f7820d21360b6c8e04455842e3332224c55b02521bfc0d381ab042e15547f8443f8832068c2ad81290e021bfc60d86570c32112421f81ab16fa36547148c1e88931d0439c8449052a0fda224c55b0dd21bfc3768217032615647f844198f2a1154042841926a61c04217840507f2068c37f865705260a3414a861917c22fcc6038c1b183a08a417484d904e63b6c22044198dfe11540d18795010e021430187010cae0a4c146829517c218642248c1900921c043818b071252297c4928419048a2fcc60382e904e627743e8812d0ebd1126024861900de1bac377873f1832116c2328c1b183e2fcc603844b0892383c035822905d216c496082730fa23a943c28d8d172612dc60e809707fa1d940848027006d180e60c879508aa068c0b887010dde1bfc3818ae115de295c57386dd048a180c1ab8657051a0a5430c8bf31d26301c54382e90e1a09cc39687d10faa224442588870ae2168c08883ff0ed147de234846b186145d6114916785d209ca88fc77919631e1469e479596fa068c22a843f02e21e546584f7b89aa13f2658c7010dfe306432b86191962306c2318d9500fe307c3bb84b3223d32c630c93530c5a18cc02d806118462fcc5c98be1227e037c65847958252156c0d581f316fa068c22a843f02e21c0437f870308d22b845778a57157e2b9c03f932f0eee195c54386dd10463af430c924d048a10f41db8c1b04e618cc5f9443f8e021bfc01c8007007a010c025804917022dc45ba86571ef612ec14482910c3213045c18b8516ee2dec5c384d905d2117c3ca843e88ab022c2ad8455025206aa7aacf5700fd388626a8e2125d53c366b78a2c978f35bc4d444558116115c0b8855b02521ba437684551e1a4d247aa855918362df401e807f0eee1de44118ea725d630748b38b931b1e4b9c5e3516781ea08828a6c0e522ea4baa88fc82325d63072815c1dd25453d5604581290ab640ac786c4550dfe2c1438087410e7e1c0c0f28b0f160e297c6b786dd246a090c11080f502020b8a22ac08b08ae05c42ad87010e06170c78680d90ba63d5424c86470ae2212c88f8455161247dc5838a5f13ba24a449283f90e121784098812d0ec60914706511f81161264094902b8aaa069a808c0eb20213d5623b8f551096022c2e981711836307c6d68b7c9eab170c22b81710ae13c362ad8e711e1a083c045873f0ba612642769023099d3c362ad8e71041e1c0437586ff0e7e105c78690230976191c2d784f1161219c45878b0716161c248584f0da68a083c738873f0ba63d5478580da9ce34d1c49341a38e8239c4786865303453c3610b903e922b169458f43238dd61cfc8b341a38ab60c8c9a3911f1ce2068c37787410e721cfc6b0839f0b6216bc06d8f4f060e3c1a191d11f0dde1d041d081eb0ab639c43778741074224541cf8d61034604a437587390e7e0c8c06d902b0b5613a427881bd0ce21b6c018914c86471ce439f83231e1a0c1c84093570db53c3637486ef1e19447e2ad911f122a39c40f881a30dde1d0439f8d6107a2036c27484f12686336a48ac029268e24529abc5d303494d0e39c873f0a2a132c36d805b065202ba94ecc1908b6306a88fce710ab61ce488f820f0e721cfc1ea8323061a174c36d51f78dfe2c3a738c1a30ab604a437486ff0dda194c7f89347268639c42ac84ed034a07948fb80daa49b1c3481c51f78e8247dc8fac1e5044139c637f8ff10292058473887390e7e13c4271924d26b139c60d1855b0dfe3fc49a186ff1fe2057c2ad934701b61d0473891f523ef0f248c14e718dfe3fc40b0929d02920f5c37f91f50e0647dc19d8e70a6871ba4376802f019a34042ac81611011491e9a38f608347156c92386530345491e39c851d2685068e3a09357066a) (ReplayFast.packedGroup 6 0x2d8a5b4cb6916de1a445b646d58122019c06f86d49d5b1394756543f83ae228aa1ec5e1203250ee97b8daea87319dc3389437860e1ae2a1ac757209d43be87786c0a8671a547c5526ba866158c935543392fa159c5704efd812a3bf2a18c05f085d50be1558240a2c7458c839542d9a9a34240bc8c5ea8570a5c1848282a85307a41ea5427875e50961b186f50e6d28862d28a20a847169c4d45421878e507e1a59046a83b084ca0a53af8cfa4eba71cc5e1114e22a442d88691c7115a62b48a1f0caa28dc3238a31208228e22b4c56909f228dc322864d146228bc51c85e10d2a1b047c5887d08b621a46d7541b89aa13fa98bc04708364c5c052435d848e0d723cac24710b61fec3ca8606a8334f5437b90489f7718dc7dd54178a92079aa0ac33107ed21d626a8874a7a7075410451138bde4f5434493af222608cc02c82c927a53bbe3848eee8a771c5442688470a75428e26d90a2a827017c84b842e994f02841598ca6a8231034226540f804200c409f4f71818a3dc2a06c05f1f89502e4f2898b025e299aa04c05b1f89501e3ab911aa80b1a4c80140b3904a1de421c80b300f5500e086879ca037117480d5177a76e13548bb501ba0364baa87dc09721f5500603382e91d8141c608d9070a38f0d0c84391c6a7ff0cbc13292e2a7fb045c9fdc1df03794fe62068450888f15ec22353f78cee12ec170518d8cfe4632704c6e91c114fd62fe93d48f73011c07081c10f714fce34082a5075a0b821aec85b0ff60d7430350558d0a41523fcd1090ff2414a7e8c6ab1fa14fc61d9928b06d14fbe1d7836aa7db0ebc97a805d1d050d9e1a1813b06cd4fae0fe9126a7d31cc40c3877111314f9e1a18e92a7cb1c1c58f521fa43e1b0a9f1c68d25994f861d982591fed47be4f4812f14d52c164ef812f14c11b2e36591ef0ada2c1285dc09f09d242ea9efc73b0e860fba9eec50f099d4cee68c8cef02ea31b2961c1df26753a867508990a10b07ac84251a3a586468c6618183189d468e0be817718953a8675089869c9f393c2df51698de61bec1c34625886a1892881c32d07dd31ee63b846718f511563a8845523453e2e2f0910298ab45a462a4e8d86763a3215cc2b91f160d62966c70325994f6e34886c0a5c71a2c30b510b8d1e4b8a855c68121560b6c347910aa7b307c42df53d78d020a9433b53d589563faa9e9c0af018a03e473282aca337466c4f553d18e76131c77084cca79f077c9e692a8a17f0c3485f53cd822e06f29d8c0ed27614cde0e39336a797042c1b887d68d9f0c043678336a7930ebc74150a387fa428a9e3c05b25494f1635886b909d619da9e1c4a5202d4f061a283669257173c49553bf880611329dec04108ce01f29ddc62d21694ee60ca8168a71f0b9c9c753b788c201f29dac24d0f9a1dfa9d9c07501b600bc22753b185da1e4a7c2c4d503aa05ec22f85371f0a00449bb4f8582f6117c0ea85371dbd0df626a84591f0908ee11d837d05054ebe2f78616a75b075c9d6415782061b24272815698ff100c63f53ad87b2082a9d5c3011ec524ae274892aa753138c2e585b884ef09dc0a853a786e209c29d2d1470559405e33f9016a7471e0440588849fab13547ea53a18c5a41fa9cfc0e7030a01ea9cec7d91d7a20b43bb843b001201fa76fcedf08714e6e3a985dc9eef008c0464ef588b23f4a756c6cf0a3d09de7568f2882af12447bb401383da05ba007c4d307fa127a006c1dd00d20dc400687931dea1f4c0098276801b003400781569f931afc7e4528f823e4a3a9ccc6bf06314e5e0eb82eb10ad4e5604a82f10f253aae1388eab1e51422e76a908aa72707bc0b45391802609c26f3cde70c3a20ac752913e80fb03ac03e538f85620c622ccc4e90b3121ae158886aa71b167472e538b8aaa11326f3c61d07f61374220462b81e2135c35f85008c4f18ac3134c7f88ee22fa63bcc7f18ee11846f34c7f88b2117463f456b8ad62ca6594856f0ad2261a9c4c3631d06017409f4cc98ada2c82648cc911991341602c84ce98ab356c62a817d1a094e1e6fd8ab69ca70eb4729538592ce26a40978a02a707075429b8154a6c702549b1508f81be423a9c0c05702894dfe982865b107e20d424f537d80be05129b3d36705c14dee075846b0a063cc403d535380b64d4a9bcc1b919514dde7658edf002a10e2729ce5303d20e7a9bac2430f5d42e62fa90b8a6e74ae406d537181fe4b3a9b7c45b12f94db60108035085d395e02f8e56a1b3027c04e8fba9917027c04e809b074e1bec2d049318132027434390d881a7034c64548db91b6169c4748930a6d717d47f55367803a00b49b3536981e21f729b3c32904d14ae606692b8a6cb026404e873b0e7a0b829b1c2f11d914d861d48d609faf1a047eb535f8d1a40ea9aecfd90ce943ee26c90fa993b027404d834b1ca5321e64e8c86a413027c04d9208a6b7067409f53598eaa413a875c0cd0196027c04e90eaa6af0704104534f905a1e62816c3b120590e8e04e809b075a0e8a9a5c3a90745416e04e809b0756416a9a4c09f0132143c2654ffda0c23ff426553479592169c4e851bda37a445a9a1c3ad058a0bfc1d281e901b54cbe2d389e2a48f0eb491a82a123e148d601b81bb23c9470604e809f1f7d46061d9825905b50cfe19f812d06b545be38086eb0dd21bfc32b828b0c71))))) (q (q (q (ReplayFast.packedGroup 6 0x22e40148025003604fc060807100de468c7ba916480e7159c9f4402991ae01cc1488237199e00a2683c3af12831d5c10b83f0926f1a24a1a49338cfe50d2039c91300de2504039864f0c8e0a5c49989370486467a4a6cdcf1b0e18746ee4029805201c403782170341251e3429358924f04bc74549218d22482a482c1131209247626a843892370c44478491980763802482c591036123ee2b381fd27d123c638486912151033e34682e280eb35441b88d0680cb02c403d402980ca22e446b80750052249ca3e80ce80eb01bc03889130b0206a40f98905005201cc4a3807511e20e0c1da880e91eb04fc95440cf92261604a3b80cf00de01c40d488fb123223d44a64919876a16a49fe8ca891f707cc482880f249a23ea068c0e701d23c72067c071265500a6014894080eb241406880cf06da0eec1ea8074922f4b8468d406582e201948b0916480cb05c403248ef8ea64b3203ac0711a3e344429b8dbe805300a4038807318e64b748d940298ca219344778655120a01bc49087130052247448b807520a622ac3b786c3061e191471c891880eb01d4039868f0d2a1a4c48c90b91235347e03a807300e2347a490c655124123be32a88eea8ff090c11b4d1fa632347aa3ec07324f54b3634392cca4071784901547b8df614c415583a4a8f30e7437e547780de01c40d3547585123332a39c5090a324dcaa38cf7d0f9d3ba604d8ee8995751c465980f1195551c607180e51b4d4dde39c874107ed3b7e9318ad280234ddc0088ede9c0b026c702944d279940560ea9014992b135c64a536382164d8aa37c3ad073d365e3858d96a51b134c27e8f17014d3a86909928c8d971b2c7504edd80da137476e441f8096107a686cd1107b23432a26c6fd0a6314c4a26452d888e14ac296544d8a5e00da6a9d44d1aa5421e6ee86bf1b5110462089086a8db1a349ee546b83c608826f5c4d509ae134c6f5546989ae1afc281536383ba4d8aa33c1e50bb95196644937d0c2d197e396889110da42a4158865e8fbb1c24348912f1a1e467c85488970fba1dbc07886c09a1f1c2468744eba7ae13ac81b5463861e4dd295bc5ef256d518610a8106a8bf147436d4d0387b21f6a67fc47520c120e641c81d303b2340a41cc83919fd09de0be8276a8bb05d436a501f9dea407c80247ab83ba0dc43d592d299cb02746724ec181d2019c17684dd1d81516e06180d70a3d40be1d4839e9d233a4481791e8a8b3158c51446798bf612bc33c545792de2a442b38a9ea8ab135c7e45453a3be419aa28c4252531513e7248caca84f00f4073817f00f14ee604a82e70f252da6082851e83f737746b58dd91b9e07ec6c34b6396c62da2971d1871ea24baa76bced71de11b4e26586d3098d4ade12e92e285470a8c2fe92b6a74f021c14b505f8956405a7b6c34f1ed92d4e045857b20bd27d64fa85a516a54e4604c82d8901f0f744078f0294ef264c4f6812f14dd26fe53b89bea7071d043a180fb1c314cae00d802500de4caa9abc05102894d1694d8f04a63b4c743e04fb580c23ed2996c3b11a5d4cae0a281a684b7094412d80368fe703b418b87f304154c763d48cac960b2c144c24a778b4a29da48ac91513d945768ae89b6a2b7456c4f64ad7959a1a6c56749f79bfe34da4cdc10b23250bc617a82f11aed07fe0ff8ad713ee07f44cd52d7823e004a6cbc70d0e0e2aaa390c1d31b2d111e3908446a5a70bd49d34f8581de3e12950c17b2705461e26c91869d5b041475651718ea245c277ac4d51de91b3e08286cea52307849dc4cdb8d0a336a935c0df26393e0e1968f8299a300ec668525f8b024d1271ec4eb1c790c0e039830298d71ca4635500b8d0e402a64ac0ed1929465603792d2804f0d44013517f82164b5a898c34f25213a7626b8e9ca10b1c2c3974ed181c63b426ebc4d11bad02060c280809b67007c6d94c6b8e0e31aa805c3b125413366935925e91ef390c47b84ca8cef19c433b84ef19b139ee89891951b1d37962ce90849bc7017473d4d9781c24d5a656c1d9265531ee2ee8c798e76131a439c7a90fa64e44805462b85664cb21bec06903ba1e5a0fdc22909721f64416861d09ba0df46e38873196a07ec22b843b080218aa439c22909723af43bb8045276e31bc69682951b5107ee11484b90fb220b430e837d1b8e07ec315c4bb1ba907ee11484b90fb220b430e8c7b0fa61fc440587d105ee137403684011e7221cc6378da9227603c46cb862b18f2227c0fd8d5a98f708a425c87d9105a18740488097196a375425b8dd906fa12ec6e34c799c96064c6788d1b0092042c3af48738c3a44fc3ec882d10e60a546374c778b3a390263ac3070cda40ca639c6f3195927564ea8c7708c6117c22d8c7493ab2754639846908ca31e2639cde308d631ca4eacc7b1bc925ee8bf8dcc92cb1a242878429098d08163a8942683ff25940ff820513a925964b2897aa7d3052c9f450c18d1a0e7486091dea1db1c04876453b886a14eaa26c6bf1ab9393e0f28e4ea8971a3c93c544982d24b2c0b750a9a1521cb2a23c695100d51160b89412a88711646ce544184fe0e0a929c6950e1e43ba8b8c71b0e6d440e38091709bdb159c9294d9d8bc2187a63dcc7b1bd92dbe1d8875522052db6217805b09952dae27c846c96cf367465b82b31b552d8e5b18b670d362daa5b1c6930d2a) (ReplayFast.packedGroup 6 0x48145504f658e1a1cac44b876f112221b470585e30d263d94695d48d1a55536e56790c115a9514e4f69453147149de92786bf24ed5366585814b13194abe79484d31f7109ee94392ae848309ec1204cd5825617aa424d4d5166917ae401814b1ce60ddc11482f504e61f443af85eb0a462122221c5f7088610942978cd4a9af427c59a54d58d2649da957d2af0062244aa69c73b0e7a0b6aa68c69b24ed257e4af903112b54c1e0b6930703c20fc253cc3ab14f24aa2a67c2171a0e53367d281ed03514fbe12f813b27dd090615082409e2b1d5c78a4f678eae085c7b35273a4e62c3254aca950ada25baa65c217035553261d8832521e12a9e385870d154d531e0d58115035153161d690668d6f139435b549b85d245b28f2d48f0df64ac20dac3ad0066007c8f891e5053e06d406d4aa58e122a92664ccc9131150a61a283ab046e4f1ca148e60a78f0d141d5823720660e7a1e5c0d5055a0f2a1a3c347278d0f2e1e58cbca9170ea4a454aa58e161c345524b23a9362c8a8abc3bb249e455c83454c3877641a2a60ca950b4e270a92ec0d507964972a5fc563160d2bce3818345046e4aa4129825f0272243c57954bd8ade2622a5dc115272548969128a2ca4274a0409f432f806e0cbc90954b9878e0fb2a5bd30f098d52d61a59078a967085c87883f11fc21772a58c20f034152be0ae83d3070552b6595855f162152ae98784c8a5771c9495d54a998de33c40bf8d5aa94f13a436954a58a32142406d54a3818e035c1104e6f9cde4a0296cd2d9160d528658485671315527e19487aea93b486c369549b8b4e2792a4cc3a9078e460aa4bd123048e4e1291ec0c3018e16f290dc0c324352c8691e8b20a92b0f441e980daa9270d0c0b4811506c952462df948f83d61682a44cd1902f231b2a04c4c72812132aa3ec96d0ace297aa31cb11286b159c4c95415828233c2a02c1f101b54eae59385a713d14d2e28593ab01b540f61a583c7207a4342997c425098d086610c833107d94b662b389888be71c8c13f834f0e060d9c8e3434f869e17ca94fc3c7219d48ee0ac81a6a37744c494f436784be0d9a8d7d32f1641222e1d9834325b2222c1b1502fa0a646bc9274e5ba5520d1472d825304be46fc381907115e648ec2fa81391fb12bce83891ba87e71d5c10b83f28a5714ac91d49d995e62bc44ec8ae7143e472c52b4af395e651f44488ae7205e52228c2c5ab0eae416c1a283a91cb639840dc9185242b0864a0a50c1911e37fc448886d280a4854834502f868a216c72d824321be2baa7ecc3450752396c12f8e6125523f5e08b813e95e7522433f943515c927665768af128fa225c573948907522764346948115d5276644b876f0d02518c7eb948f13b2501c2d38af29faf0a941958681075224bc7eb868f0d5a1abc7ec86c31fc612a4187902f21824d2aa31c8970ede224442d869520e6518c361548f854a0ea437786eb073e13ac81b83c90d7152369b486c0a9173f8c8f85489950e2bc455f89f79e0627dc4474a219442269a754c1731d51521e0f89066a90b085c8905483842e0fb2878c75721e14f562fa93d4a9031a4c688547d8e5a3c0c3868a8ea8f70c4c92754778d5a1abc06d4a598b4e2962a39c30f0f5d514e0fe84f4a89b0c7419380da9c4b0314712540f83c205b29ffc0c701ae086a9f8c58d052d4fa605784c8a78f503c1b44f5d86623d729d5c2190bb9006e00d947a99cb006c6724ee980363ba2702c01b1c094dce00d944c8a63006c2984ea180363a82296c01b0a59378e00d8de284b7006c12d53438036514a33bc01b0ced430600d90c09eb7006c7ad4fbb80363eea995c01b27e14c0600d93fea177006c85d5071803641c2487c01b121d48ee00d923aa38f006c8e34fd180363f42970c01b278d422e00d908a9cf3006c73c52dd80364eaa85fc01b217d4b3600d93428893006c22452478036491a94bc01b252d48d600d9234865f006c19752c780364dca7aec01b1eb947c600d91f09d9b006c766518580364612957c01b26014a9600d92c6a51f006c952528b80364aba7f1c01b1fc54a1e00d928aa47f006c91f525180364a1a282c01b0a0948c600d9230a3bf006c8ef51e58036479288ac01b22293d3e00d8f4ea17b006c85e509b8036426a856c01b2159359600d8d64863f006c18f50238036408a7b0c01b1ec13f7600d8fdc9fc3006c7f04f6380363d8a445c01b1115036e00d80da8a17006c2854037803600da90cc3ab0e0641528dfc34520d546ce6b78a56a2cb36843604ae595ca169c4eb4eed8d1e3bb2720c6d31c8202ba8b0c5150d0a177477980f5225a1b4c720c0231c81429634690a495c72b8c2d289d69a231dbc9a086c28d8f17bc380918d22c21bcc3638d10a2c3006c25585ef1fd60aac824910b22c20e5421684272469458600d9049037212ac33d8cdb1cca1464a398fd1055219d2885c01b209206ec255867b07363eec33a8fdd0a3242e605484ca9c730a948df93d69aa335441cd90489aa319fc25593d50cea17d47e14d11803647042f78f5f1a22444a68fc87b241534469ea842d05560e4ca264637803618da667c77b106d29e609c89138036494246bc01b04a648c42fd944c917313d490c920a81830a6488540718cfe132a037c11502d100a694781688037244c32a801a804b179453c401b8052)) (q (ReplayFast.packedGroup 6 0x3e046fd88970ede217c386872900e6162c03e80d1028204ac6788657281649b42f289210d22287c3978a2881a31ca42c5898f0d3a2c3203ec72900e6162c7c08dfb111e200c44b885f112221b438686bd0c86192c03e8e0b0bc646f4818804d028233c4a058af312160cec1228d6f204e525c98683ff02220ca43b28da90fea0c6451f80d1196a44ec637407d8e52162c4c4869d160d01ce7c0807d069e2a94395889b1026225c3b7807312de2a644e181fd07c20c3c3298a9d1242343c5048299150101f6039807d1521061e3588cf280fb1c2c3298f810e62226c40988990ee2225c3b7885f11221fec0398a9d12de291c4798e6b0256270c54c812f03fa4fac21b891b1242343c99c829b030e1f841be407380e6260c0398f811bf6225c3b7807d069e194c0c4424b8d2234420e2c24b0f9a20aa0c4cb0d1612248468788f1031228a203ec0731bf622443fd8a5f21ca2772039cf811bf6225c3b7807d069e01cc329818b9316263c4908d0f11e2259c0c4c299061e2a0209bd3a5074d01ce7c0807d069e115c329864f00e61c340a590fd1bf501ce1aa8dfb111e200c38686e50a4a4c340398939165a382c51e91bc80e71c340a58dfb111e200c37283770a46149444c877100e609b409b893f166248d4705803f01a2424a09bc07316621c340a58dfb111e200c372837704da225c42f84371ce60edc98685230a4a22643b8889110da382c8de9031009a06243b187a1026d01f63238f811bf6225c42f889110da1fec38684570ca601f44c5898f12da17944858691222223c419d91091cea409c310861f062a08a402485250a7243ec1dc877280fb37ec44887fb0e1a49dc0398939038a299a039c14b1bf622643b888970ede217c38685e5121610dc4908d0f0d2223c49ed8621062a01ac1368225053607e43ef807303161dec01e807ca4ef29ac8f78e749f0329fc56289791f021ca42c5869c9bdb2b345688025157d1a7634e93111bd93e0632386530c9e2b3456887dd15952a0612c8f808d3b37b40b6930903c252a2101c5a5150106260a58073031207e41018f36886f179434e84370c3d242e2f2869f121549b612e922a838b22443fd888f2212071473a524b85b60b8c6fb930aa48f072427a4eed9dda1b6a91ac1fd27d60dc40c5522b8bca343c34888f10532188418782d904d64c2a902c69128864f6a53cc34514f106d601581b4a3e31d4ca2f51e381e251a2315c0df0c553f560778fd490eb039c43a51c78a2a48ba71cc3ad1c71470e3a8902ca3230dec96b466b873619aa8c2c06b279545fe269937e8faf01ac3eb509380ce424a87dc06d21f545de0749400a2af1c0c8e350c186864e2280dc2ed28a900b604c92cc804f00b40134f1b807a45fa746c46122ed39a6020901a9cb700fc78d4db38e1a3a32653c30f194d350e0c1940299ab03b49cb400d85ea0032645cc8b24692d3ea508b3a91ab03a499a475d85ee1d723cec1830f3917ae68e930087470e8c9234357a3c647c2012c71500490716024880306764c3466a412b8c8e0d3c0a087290c32162c678863f22463c4c2f1814119e21cc48c88891111e21b48188af3025607240e681c51ab632d46a18f7127fe077c811412b86ae01244b189dd13862354095870b0bd52bce0a08cf1136e25b45238a5f038a37b49538d4295b71d4c8e44ab380be3f6a1a4d30902d60d248254aa792f215bc55f4a858d1a02ac734434fa37e0d3a507c13f0066045ca43924692eb07f488743f39e06520444b434f8c7e190c1a743cb8e5249c4a3189f728ad0d3e1e5834f07e50f2e1e58975154e2cc459f89f98bc62676a3f8e0c92eb2bcc1f9c3f30e460d0c13f838912ea0fcc1a1872304fe0e141c481ed076a0f2c3818a0f02d246ec08a85df209a090c9398b4f23862b6c4ce93eb13f10fce1e583f31fb249cc5418ad087e70fcc4ecd05b1cb50fce1e58ad10c8e27641f98a8393d22a74508ca1107762d1a51ec04d0bd528469f5898e8be72abc2d18ab287e715bc4c743cb87960fcc1a7c23720b60eac741825306861c8c13f834f06ce1c0c2f9890f1c0a29d24cbc99715e10fce1f983ca941f0d0c391827f07121c0c0b189c9a456416ca6e4975875e4bd46d9938887e70d0c391827f070a0e240f6905b075608dca4983430e4609fc1c4870302c648ac91843cb8c8e27648ab8d9712ea272450783af20b64fbc13d803500660d141e58a75037a0fcc3959185235e43048e643f3875e538c1f99264941f27246cb8a0f0e56223c6ff91d524ee2a6a507c56324c65164932924b152127266cb82370486265c395889110b62d0c86f8b34932f158c5884975a2ae191c4ec8997240a3f646cb872b147a226c4098a0f150a25d450889c909e9283e44b876f0d264304541920b141d48164ec89971fb249b24cbcd970ac615bc4cc8995132e43047814ab18b4a2ac28abcaf30c8e276482d8e5b22ae49b49028a3d9cfa1c1c51e90c124ef39f444d8813112e1dbc5678a3324ee37e251ece7d1136204ca468a3d28f62b62936caa10e1a1cac44d88131326514c56a51578ade49bc936899312f225bc189870722ad539e2d48b1ea40b2a6c9028a08a9cb27742d28b02a9c71ca47f854e1952616944e14af3a0b62bcaa6fc3450e063f14a06825f278128364d185a7141953761d58912a91b5354565520594fe) (ReplayFast.packedGroup 6 0x10de8ae81ff00e605c48d7814d91ca1c3439688910ff639d4024888f10060cec9868897105e21b42f191bd20620dd49118245204e169c19f85a50392164c2918a2d224e3c740a6875b0ec21a341db830f0eee205c3ef8837075a4aac3e5841b05363a74238918720510dd63868e0b237a0134396889110da40c42f1888f10061fec19d8e75048a409c98687e10a4614947cf414d877205341ba44199eb61b6a1d9ca5913690aee05f80cb066d07fe15d81ff0c9e18fc386872d112e217c6f68ac48577192c0ffcacb05764d1c1d992190e1a178c7068ad1142e197c34881fe87974c3c24c43b38e1a4d1c15d88ef07661cb444b8ad10d1a520456a42bba68e2b2c1e582bb24c61c34858872d1122105c43683ff15a23d9456a43ff8d1a1d4c1948cdb0a2a3bb21e5c70d0e5a22443fd87cc8577115c386872d11220aec528870d21621cb4448885b21be013443690310bc6223c401833b048a4c344438ac50222148c73342bb92a229420e2c59d03d63b62039c073153601cc56789f7168501ce0e280730e52515c0688a94838b1c340e282bb0e5a223c6ff8d3713250aee4bc81c5838a01cc15d83cb0ee21c34396889b1026223c6ff8d372432514c5a343cb8e1a1cb444d88130ada28b459489e103fa13d43298b26857701cc2b681c50e1a2a9c564872d05762244565886d12ca18f456a849b21ea2b3215dca1724462944386872d24320aea0ffc34f159907160e2876908320f2c03941c583fe0714039856f0e1a1cb44478dff07fe0d3c325864f15d22bb48aa8af087ff01cc3278aa6838b01cc2b7870d0e5a226c4098437038a275c4ba8af0838b01cc21b870d0e5a226c40983ff0ace07fc0e281fd221e2cd438683b30bc642c47068417048616944a58b1f28da0d149e080ad141d071639688970ede217c1aa82af13c6178c8588e0d069e194c4f281c513d110de1ff81ff086e2b2a1ffc0730ada2b242b689e103fa49341dd8b2a83ff01cc3ee88f112f225b4386872d111e37fc44887fb1cea0064891870115b61dca00cc70d0e5a22443fd8e7511ca0124447880306764c3443685e3206242c412281ff110e0cfc2d283ff0ec6006429388210ac6106a478c7dd0ed31da44b147dd80e61f743b8c70d0e5a226c40987710e1a1cb4447880311221fec19d8e8b21ca05dc82889ec8fbb1c3452889d10676249a3b9c9932986263a21bc70d0e5a1c0c56d82bba9b62b420ffc0490e5a224443685e3206242c4122888702220ffc7ce909c825708dc65e8243057501f627a81c91ce901d648f93290f3101ce03a807d00e603462d494e080fb530403ac0d100fa01d4095834f0e1a1cac4478dff167e226c4098b4322aa27ec4cf897516c9062e1fd8e8c80eb04ac90c818b00fa0344095870d0e56226c409872903fe087c1ee83b5197a32a411c92a70ca6163c03a412b8e1a01f4095872a831701f41d680d103161c0c82a84368d3b39bc09f443783fe427c5a1418b875a1c3403e872b11221fec53491090486190c0c540d1959e01f6386869d069e10dc39588970ede01f43ee890b0ee501f621b869d069e034434587dd0ee6535459e8e9100fa23c23b9ca110ee51f7638684370e56223c6ff87dc8d3b034434e88fb086e18fc386872b112e1dbc415890ba9aa226247dc69d0e1a1cac44b885f11221fec068825d0c7e0eb40c588fb29aa2cf4327922a91f723cc73a8a6a91e747bc4c748999472248459e482b968e534459c47dd95aa4754568472f8c7e2b3221bc64b01a1071602686911a1e4f6c30f822b038a3bd20c5c653086d0346397834f01a21f746fd889b1026225c3b7882b2432062a415cb2329a2456a0c5c18b15065354a2947dd95962b3438183ab0fba2b4482a934681a31cbc1a7870d113237ec44b885f0ede23ec8de88f31056034454194d5240a2cf247dc98913c607f4a6b48f39bf6225c1d9834f0ca62a0c34694d51f2a344244cc72f069e1c345658acd13a21cac448889710b6217c3b7911711322afc479920515a123ce34683b306524aac56b8ad49133224442d90df222e013444b876f159a115c3298ad119724f6c2d28da090572ba4a688af08ee727fca6889fc8e5f1c34039872b11221fec3b987cd0e5e1c34395888f1006224443687fb10b614d488b90df0fc225b44db81fd213e29ba3f0d1290b251f365658a17225229423b9c70d0e5622443fd80730d3a1cbc157870d0e56226c409888f1006224443687fb10b614d488b90df0b2625b43b8c9b703fa443c5374593809a40c42f1870d067639d41229027261a0ffc08887650ec61f84293859324aa40a4179829a8e5f29948918e748d3b1c3439588910ff629444bc90e513a110de1948687249501ce0398a9b086e1cbc1308073131a2b3c34e8b0a8e5f10dc1a78aa500e61cac448885b165e26345678b0b166e41cc121869da782279c09488fa886f01cc54d80730e6204ae44887fb14d23c4473a407d861e0a648c0407380fa01cc095863f0c960dde5438a91153247ac54e4189948e2a5c6b78a0882571ca4039807d031204ac32b41898e52162c3218a8715222a6421a907d1b9d01f67c08dfb112e1dbc39480730b1601f41a7837703121a740c543778c9601f4386826d243246ba136d47f1c1503461d982590d0e0ca449882e3015a1c0c1d9905516260d1450793c080fb))) (q (q (ReplayFast.packedGroup 6 0x271a0a3c1470a450ffe1ff8dc68a4746fc7ec43658d1a3862147caf715fd08160f2821c828f051c14782051a0e0ebc87883b5061e2c3c5a486930e2221fa147cb45040b0ebc87887572596160ca12828f299d051e8cd83af0ea217ac444820522e21bd435883650abe051c5ac8ddd18e22b9423484631b92495c6e84147875e1d442f5820511121bd41b2855f22e21ac4382863b028e31846ee813b075e507412c8291015e15a41f78e5f16cd051e10283af09f2051c2ae8b0916221a4473141478a46376425f81468c770ebc3a8820511121bd41b2855f02762bb40b883af0cbe507412c8291051202bc31d465f8aba2c3231dcddd18de36a46c38cb505ee03a44928fe48bd71d441d78e77046e066c74c45afa2f211646334375813e13221b4ca6906ea0da21b1c36306ca0174715437786021ad21bac65516810da6567836906ea2d042ad83af0ea243544448e7f040a1bd41b2855f299e2bac7578b2486eb2d041ba83768a47371c2918fc68abf066486d4523852632641ffcc6f08ba373a1bbc3af11121bd41b2813b040a1d440b8941d20d60a44144829304a602bc6d483ef1b0e31bc65a8f351376366a1bac58323990da65678b4104cb09948e6434995660daa136cafb15f909963228d1704ca0d2454d8aeb1616536459b843520fa3452132c3af25ea4f241a1871f218204545ad41b5a34a1cb203ec08b0a1e01f20c4c647261d04ae8da89b681a3216c4369117241e4952039c7070d26197a00cc0191536006403980d1003204ac0c4864f0c7e0dda0c4c0190256192431d8a9115422a6454385e50d364212095c01900e6034400c8a970bc604ac6cb899c825704ac00c8a968257006403980d1003204ac0c4414d9d1e02bc28b85dc82570064095870b152104ae00c80730e5a42c44488897082e21b43468aa107fe2a741d6948080fb12643468647296d01ce00c94c080c7090c36e4019829a006403e806300e61c34396889b102622443f28a3324322cfc18983db076a04aa0a6d1bf00c501f600c91970032279a039c019159d018e00c8acf13ce29a419d870d1d161c34396889b102607248878b42803301cc031826d029a06d400c81710b261c34396889b1026223c6ff88910ff609949068769147201f453742658a6a148c4f4401980e609b40a681b500321c34396888f1bfe225c3b78265241a0d3c44c42658e1a1cb4448885b06d22cc200cc70d0e5a223c6ff8265241a1da400c8a6e84cb2cc45358d6f146906d603983ad036a0994039817100c609b40a681b506ea1c34396888f1bfe14d43b48523241a1694a7345238e1a1cb444d8813111e200c6ff88910ff624fc5a38a6b0776493c407905320a21a8c19f86a105a90dd638087290eb24d7a0dad1bf0d1a018c1d6814d0e1a09b439688970a6a01cc0b881b500322994535948114dd0066386872d1136204c44887fb02e239d41ba81c90032443c59a414d8c960532214c09d01320b820dac70d0e5a226c409888f100637fc44887fb11b226dc4f68e750776493c4079053227a41420a6c26d00c601cc0da8523029a1c34396889110b60da48d741b580e6018c34284290af22b6c89087530a2a16a437785b1065216bc10a86db1a6653140da81bc885346fc039826d029b05c48ae91af00320532136c4290b2609b2291c5790ea616a48b0442995961c344fc826c86d351fc86f42659a3a099409d81390bd6109c13d426584ca1a341b484290df247fa214c2651a3a0da499586f91e7509b6136870d0e5a223c6ff8ad1240e2b52136c26d0d0a018c03993470af2448428a85a9042a3904779426d8c96018c1d6868500e607fc9a3857922421d4c28a820f0b5e0c7c36d868f24f22b520ffc687013a02649b382de80c701cc0ff806304da157c29191bf08521a24386872d1136204c4478dff0ee2149c3a985150ec51dc6386872d111e37fc3b8452383fe018c13685230abd1da64f4920d13d9148e386872d1136204c4478dff0ed215b459a8523077641a459847698e1a27e22afc7290abe1c344fc8b2084db09b42c98062886f03bc27e426d83fe018c21b87690e1a09b221bc4372432018a3b4c849166110de03184370b27098411b44378e1a09b48d74063886e018c38681ff0e5a226c409888f1bfe164c3b4864f0a4e1dc690689968ed31a243a985150c921d8e81789968b271ca42afc64f1fe1149e586856315d910de03181ff086e149a214c6890b0218f421489650a1e4f7498787cf0931149e327863f0e1a1cb444b885f1056535459e8af1004a2c42292c9dd13ca10d44eb44378c96018e0ff8073086e018c386872d0a4a226c409888f1bfe297c2b18a570a1e149c535920d14dd149e29287530a4d149652f855f14c5018e0b88019164215b4386872d11221fec73a812911ca090c44d8813111e37fc4f1850f0a462cc429285a503921a3458a924d28a20ed41d1808b015a10ac03145238a1e1d4c291456da97e2b9a21bc1ff00e610dc1ba870d0e5a226c409888f1bfe15b453594d514dd15b63a985150a4f1a148178a6e8a4b278c9238a2e8a471a148178b3486eb1c340b883750e5a22443fd8e7513c60724a6b43758e1a1cb444887fb1cea2394024888f10060cec986886d0bc646f4818837524460914813833f0b4a07242c98523224e1d841db87df106e0a6c80191c52051) (ReplayFast.packedGroup 6 0x28aa4e8c6f7257d0f2e1e584c6938f29d49e689bb81aa0ab44c649b7a6d21b0a4cfc39f07aa26361cf81e9074925ee06c8282866f041475d82fb066d251e02a808c80e30eac03849198242246a424d28f0995203e21a85651b9d1d2e9448fa48e4f13c4a1c45f79c9617da318d2ad293917de9b885dc8b67036485345538bc2187c83786068a0b2cb459a86951661105637986f108290a3e06280c70d710966180833680e3066c381874b128e416c8df8a79109201c420193d104b23d7ca1480c5015e1324287863084b30d14381905b0e9629e4038840d237e066c12c8833285203542a9850484b301c482d874b14f20d1438184ef256242bc2df40719092416c3a58a79006608dc1a28947033601c490c897b0b660a3c0b7898d133a267c41985f70a1e09622fbc593237e066c4ce80af20b629e429785c3046e090c2fb874f0c8a1cdc14986f10e0a06a420a8d2f082e1c9c3e6c7cd168e3e545a147cd9ff24022393c7270f9a203c43d88a70e8e2bf457c8ac3144e248457f480f90b6183457347cd8f9a117c2358c7c8f9b32042318dee8e4f37cc6f88c83198237ac23089188bef066c00c85930cae416c53c852f046e090c01a85930bee1f3420a8705082e1c9c453880f12a325445a0499f9a6633941cf499d810e08540d4498d80e221243a5819b243208dc1218593237e251c38185810b06172c2e68f5f003250a406280af0992105ca6f8b410e0a1c9c4538951101f1d1c5a4472790b6183459945b383361d2c1a2905b14f221240389219255246fc38180d501ae3a5ca14867f106617ec2669439080e189a038d05b0e9629e48df8345033601c495885058b7e03642788833285101c6424905b0e9629e401a92a9128e066c83880710caa109420a85fb101d01c682d874b128e29e40198345237e066c39386f10e3a01c404392b1051e16cc963880f05521412038c19b0e96251c8df905b14f21c9c424898d0aae06a4712912d1a5e01c4a14498da0b61d2c53c819b128e46fc2a387269093416c3a58a79006646fc1a28947033609ec253942901aa0a3a393d05b255200d483883450e0643fc76a86fd27a217eca1480c50e8a02bc3428e27109118c61a2870320b61d2c53c840d0066066c31887271a2e114c95885ab051d1c9e393897b8b6216a41474975862631224a8cb450d262d224a3c25f218d1d2e0cd8345046e097c958874a926f143c33f84ce901f00648cd474b868a4aa47eb90668cf31d3c39b44438ca2163a1d7c0d501860cda147c1bd20cd09662128924833709640cd8f670275066e12c813b033646fc9f783af20b629e411b92a924ba00cc1a28e61037a129c212828f27a20f243a54285a5b6489c59b419b84b24fbc09d808b075e1c0c82d91bf14f208dc954880f08860f1c83a90d10552066c14284af26f20a3a142d3cf204206a20cdc19b03220a141f64443a0b6096453c85fb006a4fbc09d86550cf22c4c3e684430e4d19e682d825914f200d495493ef13b241c458984af126e19e41cd85a0851f10941474937868a0ebc11b839f07420aa414883ed042616cc774490b8bf61412142c2850705096611b890b04b224cc7ec4931a4aa2d7c32e490b92164aa2493ce4f07d919e67e18678924b0a4c24c491fa1d63a8248dd1ed0b6d14162548fea851f4f44282828f0991242e11b825f027e045c1b08259075e2c4c73081170236412247dccc9233e4d4247acabb0e59212689584c886c70d0c1b1413b827621243a890d5075e1c0c7af93e31fb123c62548fbe91df18cc14b4849928e21241a28e030cad21264ec813a86c70d8c5ad48219a3236f41b88d848a5717d46c8852b006d1f869378a368fbf069489d46a19a4e3484628462fa27e09cc1748db48bd743441e3836b83ce0e0a1a4c62f052d0d1e2f587e0859f1f7c62f428f859e3c02136c28f04d904ee11b8293027509ee04f84a904f509862178405099504ee09d83af0e06203c410836b02760ebc424826125ea0d1c1a486a1275e195a130c13b04c221241d792fb0cad22266c3817d1a110ffe89983fe9093212411b4887885e00cc47a4849827624cc12f836b027617d438192a9242604fc3798117105741242db4821852208da1b5c36b046d1a863a886450d410dae09d83af0e060dac407c75520c90dae13093ef02760ebc148880f0cae0dac109820d20b609eca3b8832901f04ec3a8867f209d200e4ea8ae48fc3373c6708c6e8fbf36042308d8486d752e41b547dda78a19ca3b8cc5d1aea11846b8413b82761a149ac813a86d3038475a42b59abe328c15a8d76863703a418d8f2d00f109969328b40827704ec3f08265126e1dc45a0426586d204ec1324369875e0da482d93ef04f61f743ef47e1827647323efc7710fbd0da61eb8355027609843b883688fbf0d5409d83d706d1051e0198023027d04ee0a3813b075e1dc413090571fb6017c344905c8ee718c4a08436b875e43c41f68585299904ee1d7877306d604ec0a3877120b609ec3eec689084e41723e6c70320b60d149b9477384c2051c3b8c729069e195a0a3c3d7028d1da62708b688ec700f401d8c84851f318414746a381ce082a350d42b07dd1a1e3ab92148cbf1a4c87745af92f616bc6578c6c8c77376c6e9865b1b3117ae2f58c6d08be31a22f5c46319f515a66d4855f845234b48b345238b4e)) (q (ReplayFast.packedGroup 6 0x28f65328e75152d1b1e8e086c68bf317f4a1742418bf20902439c37110e528ee37d8e048cd70e543354a1180e23e62507c049230927fe1fe917e84830d4412049d1a21635424e4c4571dbd21ce17a88728f73074c3dc402d81ee00b24e3c45d186526ee0e885b8933b3b8c34792aa92eb459492a491f9ade29ba489d34f0871146e28d808928c1243e072928c84f309e4a17436b8e4a0daa46bc1450355235694094648c070d2c1d483c720ea08e41b5438d8c060e3244ac5bf255a13c436d453b9476290429d8a26910f0bac46a47f38fe60a5a415d27f27260e0a3f9c3ed03260e0a393c3ed0706085c10885a902d11aa652f843514ad199e1f681f10b8118c60af81a88bff12ac393918c881b0eb415293f687573c2c7f2436385d60f643f9434f8356069c0f0816e850b12ac8c69439051e1394369427b96722c3421a8aec84bf36a46e78d5b1b8e37546c38cb51a360ba403684d92029094e11a8ffe828f142c2ee413982722aa438a8ab882731c5c38c8b4a80e304e40a3905b07560d14038827f228a3a0c7fb811504a6097c8ab88870c8a46c20a3c14704f61c74381905b068a08dc954825304be41c4038836314f215f4142427b828e01c438f823704be094c1a2906b25520eac82d8703081a09ec73089bb138e045c1a784a72116272213dc14700e21c7c328823704be0d1483592a90756416c381867f06c629e413d85fb10662254a1c828f09ca4fa21b1c14700e208dc1d58362881b051c03882370756235a1a7c1470c9a1c0c129825f0a6217fc94386fc842b10bc9604147a0b60eac0388ff704be094c3818345042a3a8474192f3069e17fc0a3828924f50d3e038905b07563fdc12f8253042a3a0c8388139069e3f5c4ba43d1a47e132a10ac07127c20854342921907563fdc1298e83068a416c1e889c71cc226ec08b863112250f4603882152432416c1e88a7910661aa4333840d0b7d199e10a92190b6d0f46038821524320eac7fb8e8304be04fc7eb811b1055085609c919b13a20eac0388ff704a63a0c9f08345121e271c82d8e61022e244c25389bb25e61c0c2d5866707a2525491f8215123e06441c0889518f5247e48f899c8ccf2744038834520b60eac74193e11fee243c73081171226097c97993c7018a09f405783830322199c32b49d1875601c47fb8e8327c20d14487905b1cc2045c0a389129393486c95693e8921f01c409c83ab27c23fdc12f8e8320b619fc4e48a7904f617ec48749c9827e3f5c08d8975a09246c2492cfe71601247e2c086568c2f10b430b48fb804202ba46bd2cb06c5154e21a8552910f416c2984803961e2cec21a8aee86c71c7c1b1469d818647822c9cc931996321209cd1bf0b2604e2257c03f276d04e609c864302721c0c0388343095e416c1d5823725523984129825f022e00dc4dd869d0e4a44ac5ae908b07a21a14a5284c68d3b12bc0388343075608dc12989bb2552398408b905b04be00dc09c86852432271c318c4a70c6117c62ef85f0895f08dc038869d0e5204e490c84af046e01c42c4921925520eac82d825f0686194c144829306d60f4c1e894a5028e221c22888028d3b0a2434e436b86d60e8234ec25f04a60d0c3818725123e0e242fd816320b648c2257c071069e08dc09c905b14f2486441986a9051252bc2df44459fa219ca1a7c34f20b600cc53c440d87a64de21b3c653085d0d3e1b383430e064f9c82d82790c6e3a820f6c9d121b1066e01b84af1f7505369d380da827301c41a1870302721c8c13f834f0bea44c40a689c9237505361a7827f0e461c0c2fa913106860e148a281ed06ce3a4c82d82372462235c2068639248251da09cc13900e2066c3818445029a23ec39282372552097c34e46d7a5b64be436b48fba8fe25d20a6c4450272156c03883430e060d9c82d83ab046e4aa453c8253138e14c40a68725050b1034999414d888a01c41a183ab046e094c4dd83672552271c82d824314f204e42ad8285094e05342b69265132e149c91c90de829b10949e8814d0ccd0a166358237048652b45908dfd050a0ed474093c68ccf143c21294ab1249111609c855b00e20d0c0cd870320b60eac11b92a90486094c12f89ff11f625d4392891f20e217ec31b8163257a4aec8d39059071211143378667191a0a1c2e884cb1d1e315463149758e52518c96c927125fa49cc4ba8b4e91f727fc09c83ab046e4aa4129825f048623ec3948147191616a41da946325b249cc96d8b4e93ff416c1d5823704be29e42fd867f04f6243e4199439051e13948cc460da8ee426209cc19b027201c41a183ab046e4aa486082530236045c1d08a75076a412456389d9224a245438392008a0b4f6c74a8cb8827301c41a1870306ce416c1d58237255229e412981390a0a1c8c866827f219e0d3c487840d1c0a006c1da86390d1e1dd448a4505833601c41b392a9046e094c121905b14f20eac1a187030a0a469c4e382990bf63a84635872b11221f9456389d91bea4492282c07106ce416c11b819b255204e41218a7907560d0c38185050e4a16a446b8b23235e47343848e0a8a0b1c0c635872b1122216c2828b3120e62ce2282cc6b0e56225c3b7860d0a0a2b2a306c72b1122216c8398e0b0c1a105c25393d11ebe2cda282c505241628ba4fcc6952415278636089dd89e603424ecc9a90b4a) (q (ReplayFast.packedGroup 6 0x33bc2788b450d7e33ca10cc21904fa0f3c06d8757205a26cc393812b122a46b41ae89d88eeb050428688770c8e0a5428686550b121b2c67889191186195436583b50caa4d3453b87750ca60bba461cc2111860fb41c181e703c2246a48cc28d10ef17ac145887691871bcc4d64877878e143432a88770d9616246df8da91a3607740a08d1b18de0db48d18cf10f96042c869487787da079c0f0891902d118e643b86388a1b0f1c493875708aa296428683ed06660c842ee8f6303de510432b450d924e0844286872304fe510493f81688a1b249c10882190a1a023400f8169051a0e0a286c9270422115428683330cad14363ab902d04324f7c2868383052e05a4018801f04d1143613e80db09e2195c28688c294b311542c5492788aa0f1c94f86570666249a52accef19d2116467545938516173c1f642ef91e629dc34a940a845f01ac11782ef1df9034e2c980d308b6321a519d30f1932495c2634a2d8e02283634494068a0b1cac44b876f0a0928163888a04940f52942654a05a3524bdc8ce49e18d1e27762f7918c93a35294917442d884e10b492849cda55a4a624e5c0ab020d271ea118a2c937f091c8864603a2721c94301445586960f1c1d48454937b1cec3a183f685470d3415147278eae40b410c80710b56036c7ae827d27be0fb43938031003e02bc13485d327e2133a4dcc1e723d926ce33f80c7094a141c3694553848e154a4d7c4f309363df24d6c6f70df646ea4d2c0591dc123de72188f70999268e3888f3c933f3b9c8be45fb8bf64d1212cc28f04b105760ae820f03510a8e12882a2933b19fc2ff467b827e41321aece7d11221c1c123835d1c163c42296c27f2289111e81081a927fa069a140c161088e14b41408c7284f30d2c13c44458cf611121e7c211079d0856056842b28d900be34989e0803b00740178214923f0574a58490ba57e16ac06d48ed813a4e42254c4a9265d23ae02a842e91d33d4498f48d1895200da2f9cf1919a117c665a908f18dd17162408638866b1a4c834865f13ba229a196c0f101d231b2191c9c718750b463ab94b2850b42fc88a9098840701c416882850032080c1918d6f065a2394121802d14710cb6142801905a2080c191870d050a1cb46b7889b102600644728cdd048600b419681c9221e285a016c3ad054a1ebc9f9890b013202b48ef83570b6600b2196cd6f0e1a1cb44478dff065a2692191c70d064629ec4758a55066a281429189be866b1cb444b876f1122216c33f920b066a37e434784ab09e646342f884c686471c34396888f1bfe34dc5284203850a00645238d6f0646080c50988ff0a462ac2101c285148e35bc191820300323c0c448889b0ff6204c50485c50dba0724121947307c117161ad835f0672090c54a42038032281c476852304050c8e1428d6f003227044d189cd11a20a9478186dd1216226c121881306450cb669b89b286474fcc54a80ad23bd0b461688b13050a0b4400c89b906590b461428019065a1d4c1d682a523920c8c377899e836f23a428a87530cfe12ac4ce8e650996016c05582d105961b6ca0c8fbb036e3f42196c32d0a77247c51c432d865a14ec1429347298226b42e289ae8a77472c8ae43359ade26fa196c6530c860a1400c8a590a2a19fc30085a90956399426586d3082e2db402d8335225a47c42fd91210d1e2ae42ad87311122223c42d853b22f629ba142c071065a0a148ad40d18d1e0342196c32d0be626f414294c914ee33724dec285154126e695c8522933b1a342558f5f0dda1bac2d0918d03d61aac7e894a5208517ce142832d1ade28e2196ca6f050b01c478188970be60a14448885b21be090c19683b10d1a52049d582850be60ec478188970d1a52044ce889110b6437c121832d153a1fec53590e52992263a4cecf03050a17cc1d888970d1a5204448885b21be090c196899d27550cb61d8868d21c20cb47c1900b25560a7c055868f1dc614247d38fe30dde4bc477483a0933b0a142f983b11e06225c346948111221fec4ce94c9137926761d8868d065a14544ce428580e20a148e6828514d217cc78188910ff62a6c73a94c91e2124ce40a8f488be701c41eb85f31372272c781889110b6437c2f188970ede21b44998a34939726e41428a3293730a142f98f031122216c8e58a690bc6437c0398a6a92671a4c69592108be701c42f98933135b169c786915c926717cc5e3915c8be71a14554452389564f5c71c86f713a10cae152903509d60cac7f1428580e20a144d68523137235bc4728243244a0c943d74523935a24cc1428f03112e1dbc4e583b10be626e436e82432082148c15290aa93eb37fc80c45238a4627d24e5ca0d239626e24d6c4ab135a512c80b49ad92660a14781888f1bfe4eac80c8b22926701c43aa828512660ec45898f5f0dd62ae2499c28522ba35bc49985a7145924ce3aa82850cfe26bc2d189ad15721bac88d42858cfe0a1472886eb157224cc19294e102564dd447249bd937a272c4798e74850b2acc14285f51266296455cd44b23190a16499867f280e1bac1428a5994b204aa559c67f15531454a2588c28d5f0a9449786af133d2a9e3bc807e8bf30d442fc4aa586962a5681a8e870f5d2a0e2fa9296950329446b78a1694f3527c50b47f78d7e1fda531c695210929666b789d8948349a496c8d6f28f9) (ReplayFast.packedGroup 6 0x1524a5d8cde846b15346c084dd020a35e417680ff18be019c07c8ca30122040c6a680dd0eee08d442b81d31a6915362998d87020a35e417680ff18be019c07c8ca30076040c6a6854508f615347218d8309b634a469a82351fc9153607f8103018e030c0b8942d0a963f2a299c0dd01fe03e465181031a9a07dc6bf8c5f007611a49cf87790f0a08d47f68d34846b1de43c28777020a35e407f8c5f00ce03e4651803b0122040c6a680dd046a33546be8513814e0acc18bc39b1aed08d608280f91946040c6a682350ef21e1406380c3018a02fc5f984dd09b636046c1840b0b3a48fc2898d3d0d3a41847268cdf0a9e18a49408de2846b1de43c28d791b1a357a0fbc1051af20bb407f8c5f00ce03e4651803b0122040c6a680dd17e6271c6c084dd062e361c231939f0eee1de43bf882319aa215c3c287f51afa074c0ea8d351a1208d46af8f0f056e07da11ac11d01fe040c05f8235035637840f3872506f624648454235823a02fc11a85350aae154421c83f91bc508d608e80ff0206030c05f8ca523220e0484582350b3614ca18bc3170b96486a18bc1031a9a0c5c0ea83618a92342218bc9c71b0213740828d7905da03fc62f806701f2328c01d80910206353406e80c3017e2fcc6cf8f1f10ae1dec3c287ed1e4a509c0b8942d130e0c5c66f85430a9a058c6af823521160d8495a49c7998e11cc0828d7905da03fc62f80f9194600ec04881031a9a361c0c290071a12271c26d84b31b05271e0ea80dd1e49261e6a68c5f285a05fc16e8cde8403261c1008962924333b48c348db91b624849d548db91b61a3c8ad8b130d2a1a4c591905f2399236e46d8ab1235e080c8cd89e1268e456c85289c721f21a149d583a90ea201c4322915d137e2c8a4f0d15b11b6530482989e1138e0eb48ad88db2982414c4f089c70e262ac48d78ab3239a0eec79e829900e245743fc915904860c3c7bf4ab391b62ac48d782032336456c58992b9298219fc29189c721f24d1c82989e1914e1fec55891af11b6530489489e095631c043448ab11566466c3a8911a95672ac4344870122b62c4c67193ab15661a3c34989dd23992ace8ad918f1e46456a558d15b11b653045899347077619348cd801913ba1a3c4034a5986263eaa490cab111b6080c328919a91b7456c4908a591fbe466c46d89c700e245748e58ab18c9646ba46dcb1314b2236c8ad8523239a29644908fdf23363c0c4478dff25fe2c8c3218a59a75629648cd8ab1164641048ad4ab180e2457449093ab14b2466c31f91af1ade271c34686dd048610a455891cd07e6456a558c5231625296632691af275601c48ae864514b211549a34a5996461c7c95c915b0d2a29044e3868d0e1e17844908b130a464734a4088ab14b1248649089e180e24572490cab306962ac459189212336193438f8651235e4eac12386d722b5248655c8ab116461c243968d6f112e46bc3b789210c964eaa490cb131242482c4f091cc95730ea49a34ab195622ace1d689c6956301c4322915d233635bc31f91ae955325f44eb812f14ad049e9ff8f711dd23dbc0934a9b8d161c0481d4a83886a373a4dbc175075523c6479934d2816343c789471183ae215a350d06911561dbc79e9227136e197a0cdc1bb033519be38886930e8d19a689182032699167e358830b1bee1f72285c4e3280912b60ce92b482d7115c393925708a23264019816b0d4112963849203225d005e26e861d273a12e400b80071eaa10ea1bfc29518e218741458c5e86d716442db414d9eba053210cc3c7094a4f7c1f6821906964d8483a82a906fe3d8426580f506d51296198821907520d2c9b0907505520dfc9588f6306d719fc369421984320a2c10c834b26c243441e3836a843343441a5936100e241d415483c707da12b41c190590432084c2528ee8895b19a43ab873920ea19bc1a582a921a2408488c859f095a142c1098ee886d70dac1c194af204212b47ae4669878e0ea41f890d107de0d2c9b081df1eba12b483a86691f6e40f21b5c3c707520d2c1b591d28d5f07c484d432f8e020cba195c5ef1e761c041d68523054a40dc9eb88f106ae477c7ab90450656394c3578125150529ee1da91c2881b1a2c2f7840d275d29661a5869b20d241e41da886f197e21a46ca4a418f2a347a3b8c77118b611ac22f8c588ec71d8c03d49b9a3be0e9a4d7c6fd046a048c73c49ad8c3a13748a549a180da025c26c8792933f0ba48b9431781da0adc78781fd062d19ee08a8ed51bc5192633d92b48a531564294923c88571a142888649130210ac68249998a9e22724c0c23300e209a2493c99f2031034628a87530d0a034436d48638eae3e4232ec6c1135e1972404c63f0bff17bc34485fe90032004431470d8e1a090c40449198aa2155c11a48c390ee4914460488581c64ee243bc4d311091dd622c941a8e57010403d901101ce353a393c45308a2031c7bb467981b63dbc0f191688bd71c7c33c4593a01e339a1aec2e906b914364c089a1086a2662285c1e113710f3e2f582198282086432782190c9a162c66c8cf1079e08643448701280e09fca0587090c961cac4478dff05de29dc2db8ddd1bbe1ac21e7c64d26990d766969172843317ac3ba850d02820f1c2c9835d05161d5c8168a4104310d7613e8655269a0a2c3ab8655079e339c285934b0ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cf42cd801a8d6b18a46bf80c70d47100c23b844c8c5307dc6c3800918be153c65180f51a9a06140538d850b9203dc6bc84b1051e1cac3be87810f86202c8f188771b12360c205876701721a8c1eb83d91afa4964629862d1fe9153e0048c5f03ee361c0538d85018618a46bf854f02e222240c1856119be36042aa806e8a9f18a46bf80bf018e03142a78d4d217a35e40048c5f03ee361c25880a71b0a49ac84787770f020abc15b82b3102a202c6af8d771d8640cc6c486590cda003c6c14629817e031c062854f1a9a42f46bc800918be12c4314908f055e0adc1598d5f1aee018444a464989a6360a314c0bf018e03142a78d4d217a002462f81f71b0e029c6c280c317e605c4444818319be01bc08a85570aaa154476a8de30d9a36022a7c00918be00ec0fb8d870962029c6c285c9273e1de43c08785101612c40538d8501ba030c69e80a509fa337c269862889ef13dc66f400983ee361c25880a71b0a037406180f301f6328c6a685c90a9e35fc00481c70382337c69a84f7279a360c2c884d312662302004c0f31946029c6c2854f1afe00246c081f71b0e03ec6a685c901fa35e425880dd1af61e243c687c3101613f497780b91b123ea40bd848527761554684454f801236040638bf3080611e44cc844c8013029c6c284d501f635340798ca303ee361c25880c31faa210441f8827106a1e1469e8cdf0a8e002421c85350a6e34240c7806e8a8f03cc65180fb1a9a34f466f80dd0186029435a81c10b2215069e68d3483ef19246c0854f194624642a08d7f014e361407e8d790962151c6c492ef107e1e140fb454780da029c6c284d5107235f425880dd0a8e323c92085c30a6a13f470f8ef4907303ec6a680fd1af2024466a878303ed151e2588591107234d42ce8d8325c614d42a3483981f635343dc8109021a337c028935a8a83246407e8d790a9e328c0538d850c92360425885411abe36343c6880b25de040e0818d888a8324642a78ca30c9236045f985410a8f03ec6a680a71b0a135425880dd0186486c92085c30b2213f441f87b5106a1e1435a91871a7a00146c18cdf0b3a13dc0ce94bb1a6a20e40d84541891a01542a385410dfa18447e249198a9e328c3248d8118be029c6c284d50962037448c8cd0923b14d477a491980761de43c08785101602942d384fc8d9b35e46af84af1e3236322a1cca318be029c6c284d5096203742a1884109fa029c2e38d848d6b03740618d3d014a461c366454f896203cc07a8c5f1a9a153c79580a71b0a19246c084d5096203743bb878110161ad427f49038a6a152443a8d088d6b208c32480f301ea153c1478d7f1a9a03dc6bc8c5f014e36146c084d500da12c435e86bf1b12122c35a8d7d1f86186479c87738976360a35ac3b507b233541f68902851f03d46a680f71af203cc62f80a71b0a360426a806d0962037406380c50082404c03d86190eee1e043bd881510160a3c35e86bf1b123f0c35a8d7d0cb2075c9ca800f1aee19b46c1428f814e36144118ef50a6a03d46a680f71af2135403684b101ba2fcc98285031b06170c6f28d350126074c66a93b1277235f46c4828f1aed153e6a6854f18bd19260638bf30a8a12043b9907c8be712c42f988708a8700ec03b81f30962029c6c280c3017e2fcc413877b24d64e7c0b8942d02fe261c6c38cdf022a01bc29a87250a863bd448e8d7f07f2017c6f18648912b18544c044af98be12bc6af48858ef633423b3c4b1014e361406e84fc8963029c6c284b11b0e11ac62f80fd1af2117c6c084651afe31fc6c482ed09ae115c07d8d4d0b9203cc65180910d7e03748038d0900d207543b346cd99be18a627b8d82896312c422b93a10c523622332c1c71d6e4b52314c0a71b0a135c258845701ba031c0618cc7267e15146bf8d83089a119c04b80330046317c84480fd01e6450c6a68d79194634240fb82ed00d2075476344b1814e361406e82cf1b0203f407980fb00da135422c8d79194635346bf809103ee1e140818d8905da0b9e78f823583a6075469a8d09032e505a081c0fd1af201b40538d8509aa03ec6a680f3194602440fb878319aa35f43c6880b102a03740818d830802461c24f85910cb2323c66b85c30d7a38da081c0fd1af203ec6a680f31946024466a8d7d17e610141478d77046a040a147c66d072e16643139134846b011477d80c705ce0a7469486591a6a167425841f79b1a040e1498d5e814f03e407f8ca318be08d47f281f71b1203fc0818d4d01f2328c0828d7901ba1de43c2828f223e337c62f803b0c52441c02f8d8d014e357c15782b30c2a26046bb46298a9a361c22b93a08a9b11a42318d7f0a2731fc6c0428f8ef21e1407f8c5f01f2328c01d81031a9a04146bc80dd051e075c0e98d7d0a2634d2147c7790f0a08d40fb8d8901fe317c07c8ca3020a35e428e828e89ef070469a811709ed14768478d8d055e0acc6af8c751aed0a3e6c1851d051e360228ec77710461dec0fb8d8901fe317c03380f9194602440818d4d020a35e406184d925d64c7c66a88850a6a18646be8d77226a3f0c33286cd0a3a2252147c1f71b121b24316828e8a670644037423581fe317c0818d4d018605c40c2942d02fe361c66f854900dd07de07f8c5f01f2328c01d81031a9a03740fb85331b0e1534883823500f6153e0b8942d02fe) (ReplayFast.packedGroup 6 0x360c08184d3121e0e740008007044a35da00dc01b0012317c0018005027a35341a680a71b0a3ea43e2880b014a031c2018fd51b0102960538d85003604f46a68003000a0d347d487bf0f0a002462f80f319460374052434d83ae07546be8213a3223422063c0f31946000c37a86fb017e2fcc02280431abe337c08c9194803704f46a6800500061be437a80c317e605c40bd80291a11002609e8d4d000a029c6c280c7042634240048d8700361a8c6c0423d838e13da00dc53710e9002609e8d4d042634240ea807703b6019c00180a71b0a03746638d8109aa150c07b8d7900121dec9dc8d77047a006c04b80931b0634d409192e08037000c03b813d1a9a331c6c0854301ee35e403382131a1207540538d8509aa03740ed80090ef64ee46bb801b072e35f200dc077027a35346638d810a8603dc6bc80a71b0a13540ed806719aa1ddc00d421380ee076c033813d1a9a001400184b1014e361406e80c32322047c9c9816f1afa0d341098cdf035600f4663807b1b021ddc26a854301ee4b846bc82d99b06025c66a421380060014061811f02de0d0c9be41db827a001400186f90dea030c5f98171005250b209ec00500061be437a80c317e603ec62f813d1afe076c0b880291112173c245858683b704f46bf80bf018e031485e8d790186408c65180fb18be12c493587790f0a00ec00180dd017e423c6c680a50206357c69a80610386477c1a28e1b19bd04f605f80c7018a42f46bc80c32046328c07d8c5f00061bd437d84b1014e361406e8bf303b634d409e8d49211e070c15782b719be357c08c805d1bc628441fc8601083904f606180c5018e408c65180fb18be02fc85e8d79000a000c37c86f517e605c40148d0902ea337c2f982b7027a357a0edc0c3018a031c8118ca3014e361405f90bd1af203ec62f8005000612c40818871211e1e0c0ed88150b9e1a746f281f78b2212b20edc1f71111040e00186f90dea1bec5f982b30205001600180a71b0a14d40028d7f04260b6462f90110eee1e0441187a5102a202c77a8d810a8a15546c38d0903b632b46be8d352056048c66f83691a9a4ff42c8859d095b23046c143698b9221dc6a38d8285b3084c0028d7f0a6a000c25880a71b0a037407e80f301f60b646bc8ca31a9a360404885450aaa361c68485c900d20754332901b19be362402883690f0e1ea46568d3506f70d14751436980061bd40538d8517e635ec80281c1055e0acc69a866b1aed084e10980fb1a9a0b646c085450aaa361c0bd8d0885b300146bf80f31946011c0538d850a6a3bd441288350f0a151a109c535000a35fc0538d8518be084c6c080410315084e2a28555111100160538d85000a135c26a85131b11040ea3c8d768037317c004c4b11e55001629a8003014e361400280091b0e15142a48d811a1202040818c5f1b5a391c00d41038102360425880dd01fa03ec6bc8d4d03aa004417681028103000c10980fb01023532109c1710006317c0ba8cdf02323d4a004c0050006156c1098c5f0012061444481831a9a0dec7588cde8427156c00186f50df602fc02a82130ab2100c8ef421381f635340798ca301fa35e402a853500061bd437d84b1014e361405f8bf306f6047c2aa925b1b0202240c78cdf038e010c8a68d83080a4a3c8ca823d194e0b644d34009800a000c62f8009042634241bd811f1bc20b7602f827780e20512109c0091a9a12c40ed8e470efa3caa0edc5350036000a004c535000612c406380c3018a408c651926b0eee1e940048d09003732b41cc8d348013000c1bd811f1f0e084c92c40058a6a000c37c86f50df612c40538d85018e031405f8bf31afa002465180051a9a03ec85e8c5f1af20bac00d81db03ba34d468485551b0207dc935877710464bac6c189af0d9907de0b8834b254d006e62f803b012212c406e8f36800b35f429a8003096203740f981d7000a317c07e80551af20fb4175801b1b0e15142a48d811a120044040c17319be01c408c84ac8037001462f80fd1af20f6417581d70012328c0488535000612c40538d85018602fc2e4801b02e206040bd8cdf1a12155416e8d8124a201b41fc8912803702441b4890d1202146c45a400583ae00246518091000612c40538d8501ba019c01d80051b0e17240c2939f0eee1df442b87c305e21c841ce8d348013029c6c280f301ee03d462f8d791a9a0f640eb80050102361a002c54512063602001c0a71b0a153c65186291afe000c26987728007153c65181f71b0e002462f80f51a9a029c6c285c9096203740018fb9273d000e00185350c5235fc2a78ca301ea35340048c5f014e361405f8bf3000a00f401f8cdf1abe006c6c088751a12155c2a8867a8037000c29a854f194603d46a6800918be07dc6c384b101ba155468481d504ed000e3148d7f03ee361c0048c5f0a9e328c07a8d4d030a029c6c285c901ee35e403384b101ba030c05f8bf30d6a360426a801b1b120bb435f91e31f0a4dec41e8d09000600f401f8cd510ae329466f8d5f1afa074c08a83811a6a3b546f1859b2799006e2a78ca303ee361c0048c5f01ea35340c284b11e56029c6c286b51b0213542a78ca30c5235fc02d81f71b0e002462f80f51a9a06142e480f71af203745f9877d0f021f0c40589550d7a006c9d68d7c8037031c05f924127b23e8466b85dd0c4e)) (q (ReplayFast.packedGroup 6 0x4762823303b63df42e6933f27c616040a041db846611d40ed82dc8467236c21c8c5f0b8636042578d85059e135407584fd04662102257c5cb11b512b646d85810009123646d85c3000e4e8c8084439833a001220ed29b073318fc7b543978976192427e438383aa4f4c29b82d30f790dee6c482ed1af10dd6023800708d20da693580df1c690d9635e86d90d9235e46c482ed147d0d1608a807127010b5e62f800700fd0b4e41187a5087200540a842cd81de001c159c4bb255e360a147c0ef000e00ec7f7423398be001c79f4225a89e3bd2109c5b70b22001c62f90110eee20544608d8309d249f494485be840b10044d0931f093e0b9434b8659193636220fbc26d0d6236220edc11b0232100c5f984ed113905a6882897e828714d47d940c3800e40443c0880b0efa212c2b888770a6a030a09ec53701fa063c6844103a8e2132207ec53729763422061ce431b0502c61fe841a80a7063c709400988c610fc9354007800e353407e805318be22246c3818319be0024000817103c202c410d40098012361428780c281fb001c6a6817100023dd2058c13b0281029e03883cf02d9014e0048d85000e35340b8800100a6022624985d7043a110ca2d40538012361424a80531b0e00246c280071a9a05c40009371011a337c00f807102ee2aa4684856f03c205a468b934c80a700246c2817100a6337c24a937080a7001c6a68d8702ee38cc68440098112360426a805309e6001c6a6817100022fcc06185c30012086c06380a718be0b3c05880fd02e200040038d4d0186002410d80a7016202dc3ab83d717e6014c06380891b020abc70c82d705a635e499184ae8013014c0038d4d02e2078c0f08383020644ec32a864f00e219a40044103800e35340f08d0900a605c462f888902ea176466f8e8f27c60502053c0c30b8602246c084d500a613cc0038d4d02e200045f98211018e317c16780eb014e03f6747912d19be007c02d817509fa35fc684884107f605a441385350871029e5f9800102e2001c6a68053018608440638c5f01d61d5c1eb80891b02135403682d71c32357c16682d3014d031e1b287ce8187001c6a6817100020812053cd791d3e35da052c4972275022602981710112121489d408980a6001c6a681710002317c0448cdf014a029c7ba8888814f015c457813b1cb1029602980071a9a022466f80571c5a317c24088888113317c0038d4d02e205d40c18d091b0e07842a5848109da3f2a029c00102e2014c6bf80891a12163462f8175000a337a044c0531afe022405380c718be030c27982cf000e353465181710149031e0b880010b1902960f08169005600a400080a48187001c6a680a7031a337c0298d7f200e11d423c8d870306317a053c0531afe029c66f81710002163462f81830a92361a05fc1e10149029e0298d7f02e201c472b408980a635fc0b880010b1a014c6bf8071000e353462f829700c202246c388890306396466f408980a635fc14b861500c2317c04480711946001c6a681710002122ca098cdf02ea34240f08f6b1b021354052c03b1c02170c10e408989e605c4000858d059e3ed414b4053994603940b8800100a6115c22c84671b02317c149808d052a357c0118d79056e363445f878b1b121fd4176939880a7328c20b84f300a602241ba8c5f008e001c6a68029277a38043bc87850b4e35ea044c05318be35e465188850f0e20dc42088711b1a4bbc15782b31abe36246bb823318ea0c1c1568d830cb2003a029cca3014a008c0298d5f01ca05c404482951af236343c3878d104e202c9778d89117e360426a85611dea13f46c385350b86161a052cca302e200040468089892e12146c385611b0100a626b92a51b1100260a08cde800f0024684817102e6337c0038c5f00a200040bd80291b0d0206000858d1afe079c29a8d39092e0a4c14a8d812276357c6bc8ca3056e407a004c00718be05c4000800919be06046c38f21003e00a624b808c8013001c62f8171022a01c4989400782fe337c0b8800580e20502001c0710285000600184b1014e361406e8005027a35341a680011afe001c62f81db0e5601043bb87790efa1ecc3c287c3005234d40048d7b1df2082465185c301ee1a746bc859107b206c46be81130425002600292410012328c09e8d4d005234d40df8cdf00ae000c08c80011afe001c0ed828f0962029c62f872b0eee20546c280bf0b2223046c1840b250e4e02014c0011afe12c4053813d000e076c62f872b0eee20540018d850186048c0de8d4703ed00260008d7f0962029c09e800703b6317c3958777102a35340018d850186070411e8d351b06048c0de85911181001e09e8d4d000603cc65180070382071c69a8cdf02460d149ab4007800235fc0538d8501e6328c0018005027a35341a68d7b0f061ecc00391910732490468489051a69001e0538d8501e6328c0008d7f1af61e243e180fd1af2000c002813d1a9a0d3437c86f5096203740618bf31afa0fb400d83d90112274c1038029105634240a589c0800304f46a6800918be01540798ca30002361c003848d01fa001400184b1003646446848081010e258200dcd791a9a35f41f689ce800f000c0e081c71a6a0dec66f40018012317c0798ca301fa35e40018005027a35341a684b1014e361406e80c30b92006c0e0823d1a6a) (ReplayFast.packedGroup 6 0x342478281a509d242ec17280112192077469a8d7d050a31da11ec00319be001c71881971a9a342469e81d505a61e0a11bc4f30a6a36040018cdf0002117c1678d87097638c42c68ca31a9a065c69e8d090f0e1ea496a423388ae1014830823318be01548c5423388ae4cfc6c3846b056508960018cdf038e010c0038d0902163ec40018cdf0f0e34f2105c00319be4b5465887a683ef12cc25b81f71afe328c3c387890f521f0c112820b1a6908960018cdf000e043439085a30f71082e0018cdf03d616749d485350a924b5468442098006337c0df810d000e42740c441f78006337c25b81db9a7a328a0d4c00319be1edc0d74189896635fa0a8c0ed1eb104fe0018cdf000e4cdc1ec8ca3041612ec16c87bc8237361414a8d7901e20a4c6af805500a6360426a85c3023604fc0a886190c7e10bc1fc84fd1c3e10ea0a8c5c309aa357c6bc81510d7a3f0c6be94371af203c46af84d51aee08ac15884fd05d620fc772829a82a303c40008503108a210c3fa87c3271e01746728d76827f35e46c28d890d7e2bb43a992c8823735e46c284f11b121afc1768aed1da21d4c65184c50db5014e029840308ee3eca08ccfb900f501760018cdf000e07bc0f281eb1a12353469a81bf27a5014e2e18d850006337c0038d7f00a601740e8811918be4044075877d0f86173c0f58d4d1a6a06fc104411983a2035c2e1800319be001c2418e43089a008c84481191a99017602985cf00b904661f48117a8e2328a02ec0531afe170c6c2800709da0174684811718be03f40618d82822f120c0cb8fca81fb4044798887680bb13b46c28d4d01de000c66f8d7f0096000403481d51d52071c0df8ca321ba036c17280c31b060174233947118bd030e240933e80bb025c2698e1c80a735fc6c28d8708ca170c0038053090a390c08140579afe36146c384650b86001c029cc5f2022030c3c0880b10ee06246c14029890a275a001c00103b6014c6bf80fd1b02000c684811500ba361449e8c5f0052123465184d30132015c76293811b0638b409f85550816222c3a5405d81fa36042708005059a000c68480fd27163602002c50f11b5000e07e8d8100a635fc46d8007000600cc08b8d3500ba001462f80410232361416b87770f4a32b428781428233001462f8003022e34d407e8d8100a635fc0038bf3091a404426b87771b121e9431a85351959001600180050236022c07e8d8111b6014c27681190066007c015803117e64a6c226852b0b523974081411b8006046c08c803301fa36045f984e108fe227202ec11b023200cc07e8d8100a635fc0ed8d8717e6115c23282328007014c6bf81db1b0e000c23481a88007052402e8d35000605440d4c1f718bd05466a680531afe076c6c388db0b86001c03b813d03521df43e187211f12328a001c8db000217542e98d850006317c01481511945000e02881990005054676293e3270101760a481db03d6351c9e68d830b2201740a881a903ef014413b415180a635fc46d85c30ba606646c288c318bd01760a0813f00ba08da09ec041273d03f607e8ca3027a0d14684413d800203f46518ec50d1a236c0ed8d8700a635fc22d80070a6e04f4570850f1b0a131c1128d35022e351a09ec1db1b0e14dc00080fd19463b1434680531afe236c0038bf30b5216c41d693cd0ba234d41128d8481fb076c6c380531afe116c46d85c3000e03f46c2850f027a342429b8ae10b5216c42e993cd1a9a054469a413d91b603f46c2850f00a602848e381db1b0e35fc22d8007127a04f462f8d83099a037c26c867f202618640fb4151a63a1c8209ec0fd1b0a076c6c380531afe236c49e8c5f0ba607bc6a6823d06e903f60ed8d8700a635fc22d88db0b861354072848d09fa317c420893d104e4bb4684405383b6361c46d85c3000e00040a88d8100da04f46c284c11946024416e8d8309b210740298c5f24d6037c00487770efa14d429b80fd0f86342427185d303de35343a587211a6a026c06d949505ca1c446be4053883a05446c082dd1b06136409e8d850982328c0ed8d8711b6170c003848900a6392c6848d4d0a6e03841c18ae1038216a42d88540883b05446c0813d1b0a1304651805f03b6361c46d85c3000e115c2318c5f00a6392c14982951a1201c46a68d5f1af2075402282b71bd207047518d3485bb04f4159c4b31b0904f60a88d8103b6361c00384d508be0acc420883d0ef604f46c184bb194649ac62f893d000a06646848d4d0a6e075416942b382a236040ed8d8708be135446d85c305ba0acc62f42dd82a236040ed8d87000a06647ea8d4c859b01c470d42b381d613f209ec1db1b0e117c46d85c3000e209c3bd92eb0a6a14dc09e8d0918be06349358d4d059a328a014c00703b6361c235926b0f02202c3be87c30ef21e1406f88db0b8613f426b84d31b12360c6a3809f0a3a34d46bc8721005235320a8c2dd0806017c46d85c302a2328c2608d85083a001c22b847918be03ac1594151880611dc08a8d09022e34d40ec811b023204240ed8d8711b6170c0038bf3028605443d48e470f821df43908d4d1c96317c935846b04673614270889c83b72fcc11981db095a10e46bf805f08060b747b581190d1223dc7fe85ed1b2110e646d8475095a08cc21c8c5f091a134c99f8d8283b7236c0ed84758b9636120edc4f311b6))) (q (q (ReplayFast.packedGroup 6 0x20fc3bc8123087601b40f98097000e361439580ef260a317c17386bd0c320b9434b90631b11045e6bf80111b0600a46c084d90006337c00385c30b96361407780fd09fa317c41f87851a7a045a091c0a50022360c0148d810802136441288271082030c2e185cb086e3612061c8350022360c1b5849c817f20d41b588c0814b00a46c080111b06000c0528cde817300a46c080111b06000c66f8457091602fc05c80a58a6a152497580a51a1102fe2458d7f0022360c00385c30b96361407e849718bd02e62488d7f08ae00446c180291b02100426c80071b0a03bc24b8c5f2022404c3bb87810ef6186441188151016230424f87750b221af43488d8909e226ec102402989020004014854500a641fc3228056811352442db40578a8a1612014c4ed0b9611ec28f864320fd00460088ca3011235340018cdf038e00540fb8028802300446c080c3005100460448d4d096e36140018cdf000e004469a809303a606fc02b84e9013e000417280db03e235f417c82f105d636246bc866d058a23ec156405789aa01b407785c71f4500462748001013e07ac06d82e50b3a12dc6c280571afe116426a80891a9a03bc00392e71a12075475f8010814b392496a40898112328c25b8d85014a00a42748d62814b015c6bf8029000e02e43bb901118be067c05240b98a6a015c6bf802910463bd42a28d80814b022465180a50051022602b8d7f0052000c66f80890a6a02e40cf80bf1b02048c6c2801501ca3bd426a84590386209c69a88411e964b0a091c19f09be175c2498443203902e604480a10052317c06f854518be14d402b8d7f0052000c66f80071b02441c3b1877710461e947e980b925460d8205fc0890a8a00a2044c0570052000c66f8001017e34d40e180150112048c22b8e43220d048e00080030052015c66f80bf1a6a070c00a808918be35fc025823c8113067c04440bf925600a202bc0290006337c25d8ca3017e12cc00a81c7038635344958d348053000c66f81231a6a04340928ca31b0e001c0008bf3096e12ec25e8d851afe06240148c5f202203ac3bc879d103206fc9728d4d1b02079470c81a70aaa015c1094029824a328c25d8d7f096e36146c3809f0006337c0148d8125ca205c40d882310824bb477a8fd51a1214d46a681ef0326029c71f4029824a328c0c48d87097635fc25b8d8508ca12f40918d35081600a46bf8d871b0a1194049800319be00045f981bf1a9a079470c81931a1201a40ec8485052a22fc6bc901b1b1106260018cdf024a328c25d8d7f096e36140918d35021a0004057800319be361c0258465000e008c027805918be357c808877910323a9c97284231b6236041238967143e069c3238f9a824704946518d87013e00040c48d8509d207ac06d84bb05ca35fc2328d47003e00cc09180af18ee40d41578fdd05fe36246bc84d70fed06a640d88411fa9062609284b7194504960018cdf000e04946a681891a6a4b9c4cd8d08831304946a6800319be071c00a81a90f3e0822092cd870006337c14d8c5f01be049469a81c31a86062400a41258536317c0038d87024a3604231926b0efa212c3bc88190eee208c0018cdf0b3a0b5c2598e3b1afe14d41fd9141087a15cc20f84dd0949049614d81e5000242ec2748c5f1b0e027c001840b046634d42ce938d024a06f4973801f02460aa40d3948b024d08ce06f800319be070c6a18277046635fa14dc00319be001c00082d908160a6c23f8e111c2a0b3416985351a120b7469a8d8f0f3632b216ece5d0bea027c0ef8ecd0552183214dc2d90536139c050800319be2fcc00a81c31a6a077c16e938d0b3a24dc2de42dd9a8e4184721809f0062007c091852b27190a6e23c805505350b6616c8d7f09660b5a16ccd811b0e0b741a28d090a6e000c66f83fb08b60b6416b91411c5213743648d88868b361c00380010326023402a936f1afd0b7624a82d685b3010c36842d78006337c0e6801485a707840c98d87000e00045f99061011a42cc02a8d5f00e218fc3228d7f0ad625f44b6898908ca091c6c284b512ce4e0c2ed42cd9c8616440018cdf000e15542ce8d091a6a076473d42b3852a35e2147c43f00f502de6af82b7016e35e2142c197044902de0018cdf0086001c14a8c5f01be3eba00ac2b305260acc6af800319be0a3c0868d350136042c68480151b0a0394021800700020a542c68d79032e064c15b8f0f1b0e35343c585c91bd24cdc3fa80b71afa0c647ee82848567317c0018cdf1b0a039402180071f5d0a6e1cc9060851f3614072800319be010c0038fbc850b1afc6c440159b0a000c66f8043000e35fc6a48d7b18be1e1c413879f002a11946c38285026500566c28d7f000e000c00a8cde850b000c66f810b021a342469a81971a72079c48e8d80802b35ec3c3879f01ca427400a931684ef000c66f8043047b001c1b4423798be357c00388b31af102fe245933f056602fc11e8c5e817f08dc13b80bf1a9909de0018cdf038e0a3a05fc5351b0208dc07280070006337c021807b0f02202c13b8d09032a360426a8001017d09de0038dad1c8e135404f800319be000443a902b1a9a35f485d8fdd05fe36247a08d78847b12ec65180e5046e10146c084d50a6a000c66f800100aa023411e8d8704ee064c6a68d3d1e2e3f5213bc5351b02027c00180070002) (ReplayFast.packedGroup 6 0x3ea42e18d791b0a3ab424481111afd02de0eb800319be001c0e381231a96054410382af1af20f5c36740a5814635f40eb801b1b0e07cc0088d83012e000c66f80070d1e0be40528d7f0172328c02180e1038e048c05b813318be384c0d292e91b0201b42008edd204a0dfc3de81511af104ce0338132816f000c66f80b91946071c07080a51afe028c6be82f903ae006c6c380111b06025c22b80b718be019c23187931b023c6c092d0071a1102de22b80b91946048c0018cdf038e03840528d7f014635f417c81d7003607cc0088d83012e000402a808d034a4ba46c0806d1e3e1e1414980b71a9502e60528d7f0036361c0f980b9027a317c0148124827b11ac09240b9814635f417c81d70036361c0088d83012e000c66f80b918be019c01e80e702673a6c9cf40b9814a35fc0518d7d05f2006c6c381f30006043c6c0806d017204962608d84817300446c1809701de172405c8798821f11e480387de814b028c6be82f903ae006c6c380111b06025c0018cdf000e029462f810f00d2002c0368d091b02464c651811b023b00446c183fd0006337c02580070836205c40e88150f4212740998591037e408469a410f8022360c04b801b1b0e028c6be81d705f2029462f800319be043c22d8d810236328c0708cb11e3d046e22b8d7d0036361c0f9800322760a540d28d7907da15547e083d90c8a2722087c0111b06025c00d8d87014635f40eb82f9014a317c087811781da0aca088c0111b060ff40018cdf0096106a087c0111b06025c0eb82f907fa000c66f804b0f26206c20d40a580ce11a40738e9b0279028e00d8d870022360c0018cdf014635fc02583fd014a317c2348f47027902960018cdf000e00040528d8912ae3f74651809b2326043469a40a58006337c0518d7f009607c400080a509c6426c6bb81f305e6043c7f0809b013234d46488ca3116234a2087c0111b0635dc32d8d7f1af20a4c6af829d0fc620ec85140a3814a028c62f81f10002138c84d8d7700220a4c14a8d5f1af2043c6c486c9061a1adc9b58fc2821f08ac0088d830006337c32d8d930982328a051c1f100020294271909b1aee006c6c380111b06025c0018cdf000e039c05184630a9a36046c4932125d20bcc29a92951a11028e073800319be00f40f88001014a138c84d8d770036361c9cf87790f0a130465181c7014618ac15a82911af1029600d8d870022360c0018cdf000e361409180ef0b92328c0528c5f007a03f4235939f1afe1e0405cc80b072d02960918ca30036361c6c285c901de07cc0018cdf005202946c080b91afe06a497240b9891e0a540f9801b0246328c6c280ef1b0e172401480a51b02000404c8fdd1b1200446c18d790d7e325457688270ca24bac29a939b1fe1029600080991fba36240f880111b0613b408780db21360b9417f8d771af2478c35f884513fe214c6bf86a5080611e47e640299b0e000c22b846508be44ec6bf8d81200e069200dc0111b06025c0018cdf000e00a46c0806d09b2100405c801b014a361409182cf01de116465182351afe44ec14a8293032e35e46af8d090092042c0888d7d12ae362417686bf1d920b5475c8719086a14e41a0822d0f621a9a088c0ef0022360c04b813f09f2030a087c0110002255c0f8909b2209030e4408cd50fd9029600d80b90022360c0148d810802136403680970006337c0008bf309c6172c28f80a5220e08d436c86c91af2362407682ed1e3e20d43c2849f1a7a4414651804f1f4e0b2c05740a589c602e42e580010a3e00446c180291b02100426c800319be130465181c71a7a1e0c40a849f014a0a142c640a580222fcc36c86c91f4e08dc88280610c2a0b1c4c0401b8006337c00380c30036317c01e80e700f61de43c280a50982076a052c0070006337c00d8c5f007a039c03d878110161ddc3d980291b0236140918ca3014a34240ea811703d606bc69a40a58186048c651805b0132361405c80a515c200a46c080111b06136420080070006337c00d8c5f007a039c03d8777104610ec38a8781101601b42ad809700022fcc0f7811703a60d340eb8d351afa04748408fdd0702362476a861b006e089c3ad810f02221b9c29e4117813200446c184d90802208c21d806d012e000442b82e501b613c46c4869709fd006e06180a5017200a46c0800319be01dc11a81171b0a046c00d81bf1a6a07ac0088d830b6e16fc2c884f1230e0494474401b822e048c6518d8501de02e40618235014a00446c180291b02136403681f3012e006c69a81eb029e13c46c482b305da3f220a7c09901de00446c1840109b201b404b80010b72036c2c882e50f21006e000858d032e36140018cdf1a12042c03b80111b061364036814f024a255c6be801b1b763fcc6bb414fa63e20943da836b036104960088d8300da025c6c4837f203635e2091c00319be071c00a41178002030c2c681970982089465140c3817200446c180291b02100426c81230876045c09280c301ce03b46bc8ead06fd030e09284e30022360c0148d8109b210040528d7f022e030c3df87a70ef2000c66f804b00da025c003800100f6317c11a8f1f05ca0624684810b029e07dc04c80db0a1607ac6be8d35076e3bda0fbc001024a138c00880b9022e43da0c4c1ef032e4472092c0111b0600a46c084d9080202946bf81170186)) (q (ReplayFast.packedGroup 6 0x36140758011001231fc6c484030006337c01e800b1a9a001c000802b1b0e11ac03d878110164bbc6bc81e50aaa13b494d81a71e9e405c0b4402b998e002200ac01500363614004800f18be495c570846b1b0e19142c2401580360024029801b00163534008800319be16a40158ca30996005430981c319764fec69a402b803636140088d83001231fc6c484db00b63dac2e1800f18be002c6a6912d00ba0eb423591030bb2361a00dc009024a00240088d8318fe362426d800f18be002c6a685d30035003e004802b08f2100c0058d4d0002015404681931a12050c0018cdf021600446c1800f1b0a134c04b800718fe0a4c14a8d891abe35e417680f10d7e3b2c77581dd1aee35f4276911480570044081800f801211fc00785bb00aa0e62007c00908fe13840058d4d0006337c003800f1a1207840c98e331f9644ec2d48ca312c640840e18d34801f35fc004847f09c2002c6a68bf30526357c0078ca30f9e4cb41c5400f8006337c08580690022360c1fe804b0016353404b802b001e1d92015c0111b060ff40018cdf009600ac210810b001635340038245026a003c3d1402b8016353440f800f8fea0d9471440098056003c6c0800b1a9a00446c1800319be001c0048d85009e38cc62f82cf007a03ac147404f80123614015800b1a9a003c0f08d810022360c0018cdf00022fcc2e1804f0326031c651801501ca38840e184571a6a02041a2404f801236140088d831b02136462f82cf00b900260058d4d0ba600ac0058d4d001e07840088d831b0210040018cdf000e0004719821d18be065401e8d870012118c65180b3098220649728d7e8057002c6a6800f03c214d4027802b255a3612015cd810056361c007800b1a9a013c7198c5f08c600446c180070006337c01e80eb00f61ddc40a853506d6461a027cd810056361c29a800b1a9a003c0088d8309b2170c2e98d8508be017462f8193009d01760018cdf000e00f40758118809f002c6a681e10002086c0b681e721a100ae29a800b1a9a003c0f0800300024a440ca802b0242047c0538126801f36040058d4d00023424007804f0a6e361c0cf8f74809f36040088d8308021364684805d0882013c3d38835093e179432c91870b221eb41fa861925d6002c6a6800103ca01946728d77014602946be80b11a6a06f400f803307520d5a058c3d70d1e00446c1859707821c5c1b78f4c814b13c435d40659b0200446c1840109b2342402e8441009e1e9c41a849f230e1eb41fa92eb1b12441434f869b00ca165469a40a3801635340f28001014501960058d4d03ca00041cd8d7d03ba0194051c2211a5e173c6c2845f1b0d01961eb83c2809f00446c18d811a12100426c800f0006337c085806d012e001c656902b1a6a35f41498d5f0092013c24f88370ec208ac18b404f8002026c7ee8011009d01760018cdf0022360c20084d9000e00044128829106a391c24f8cad205634d46be809b1fba013e1cd9104801f34246c080111b06000c66f800718be00f402e800f009e4baa007c05d001e317c68480111b06360426c800b1a9a115c16784631b0e175c00dc00319be042c0058d4d0022360c04b800700022fcc71484c1097e006c65180df1d9643240ee8d351afa0f9c736405d801e317c6848d810016353429a85371b0e07942e7805d255a0b3a02ec00b1a9a173c0f2800319be00f40088d831b02100426c800700ba3614075807b0eee1e04411881510164c7c8c3849f00ca13fa02ecd81001635340088d83000e38ec2c884c1230e328c41b877b24d5003e0018cdf18be00f468480111b06360426c800b1a9a001c6bf910700ba14d429b8d870b9e003c6c28e3b0b22461c41b877b00fd003e0058d4d03ca00446c184d9000e404407587770f02404c40a880b001e230498280658d22164490b8d8880bb012c7e9804f905220b4723878100ca4a8a014c46912f9006e36c86c906f5002e0f980111b06000c66f801b1b0e002c26c84d309b636046c28d890052013c62f803d273e1ddc3d2805d1afe11cc80384031a12050c96a405d83e6006c0088d83001613646c084db1b1200a46c3800319be013c62f803d273e1de440c80b0809f006c0088d83001613646c084d31b0a136c6c4847f009e15549dd404f8006337c0f980071a120694085913b2326328a014cd870006000422b854d18be4eec45f855500460694046400b8036361c0f980a51b12002c2a68c5f009e361409180291945013e0528d890036361c005854d18be045c22b80a31afa075c0f980111b06025c0018001009e35fc70981a503de401c6728d811aee0bc403687970fea0a4c14a8d5f193e35e2027c0a51b12006c6c3800b0a9a317c22b80a308b6360408d93bb194614d42aa820b1a11002e0528d89014635f40eb801b1b0e00446c180970006337c000800b18be00f4073939f02661de43be82f10f0a1f0c67280b700ba07ac65185c91a6a36140df8d43098235fa005c0a31afa045c005804f05d60aca005c01b03e6000c034800b00da34246c080b90246328c087811d1afd02e60368d8108fe2442027c0a51b1213c40518d7d03ae006c6c380111b06025c0018cdf00023c7c3cb88570f0a1fd43de80b71946026402780b9037e02bc69a82af03d6036c1808ecf1af102e60eb80111b06025c42b87bd0f26206c0038fa302a2) (q (ReplayFast.packedGroup 6 0x834318413d8f2a203443d923282730ca4068413592fa19144c9898b0267030480c412781823bc2092c64d15cd048e84188da82431944576401b8486006a08fc1d702a10476203842e8237086430141198bea17ea08bc5fd04f1044686c8444821f005c6a8401f8e12007a081c251048103f635693c280eb248c03a40f78dda28ea07ac2290c5d01f62c0807c81cb115c3f040e195ce037e32680c795e22bbc31f864b1e06223c6ff8ae31bbe09b493c407581de01d2062cae7151e192c326863f15da2a348208a888183178434a88a7115222ac42d88690ede45f46d784590d8102fe38b86950776492205cc72d1122225c3f2876f016f37d4060920a816702cc1238313058202dc0e6835e816f1fec40681cb09e902ce12387e70fd21ff4408924706bd02c619283b1015343c446d401b864a23b43d783b107ae0abc22a90d1253e52641e386b127be0fbc1f68c570eae03d40ef821d02e21fcc00d808b0f9a35b46d58dc1110e31c200dd421253e43442c2865700360a3422340a793ea2162052ca4316c102363a788da810308641014069875a52d202ecfe3292a006201ccaa9281610d44c140218b021d2a00fc70f0e2a2d4200bc05d002e1a1401c801f010212ac03486c70856002c01040818d0a007c00b80390c9602041a888db1a164c0c8e340818d0a007c00b80390c96002c0528c77014e1d0414886430b32128c129808d0101029e3a286ef1cc1029600f864b002e1a1401c800b0ca6008634280212356131a010c6850a2246ac4d284cc802f192c00b80690041028e0c88e5680f71d14377839e80d31a1425581ed28324fd433a819b03721aac7e894a5217100863218021003e1a1403284cb0da603dc9594021802e1a1404f84a3094e1674040807b00420d448dc89b9014a07c47ad80688103027c34286f5074e07c47ad8643014a01a203dc0170b3a0204321807a81031d0437783a480f7104c34285990946027c24d8ce30dfa0d2c03d85a911b501ee00c865102722cec329868511b614542d68f5b0db61a3c5a085e5126221bc43288691156187c3a38924802f007c00b84ab0946166403d8741071e0204321808d894612ac3428f6900d102063288643047202748ec8f5b047e07bc2da91e680f71a1400b84ab003e16743a284a30dde29d4153809d256252943428e55083100e63819152802f1a1400b80650995005e00f8685002e1d141ca838f072600e405786d30042145428486c90b421bdc8c693a501aa3dca01cc685002e1d141ca85a10de60e4c28c86532811005e04e86850b221bb4a4780170996133428a85090a3252941818f4f19ca0b9495685350d7a190c2dd803917be30546078bf1181a08a449084b8807300e45fd8b9117f22f748c392291b1900e601c807b1da22e5a03dc22900f61f443f784b9147e2e7a03dc8350f0a461c6c68b9880732fbc5f48be709ba432a00bc6ed0b420e6c0dd948f0e821c0c00f87cf270201ec28a85090a323b8426083031e9e33940118039255a005c8c18220802f14d4680801717b62f4c5e58bd51bce2f3200bc6bd1a0202040468c0b182a2dec5f88c0d08ba05fc00b408d811a309c5c18c3d186e2fe40eb817f012e136c8bb408d81da028c0468b751cd22fa2051cb81186a30bc6128bf702fe137404b81d722ed0236076808d188639a45c5408d80da379c26e8bfb17ea025c0614081976e2eb45d18baf1bce2e9203dc6ed0e0616840dd9381003e1f3c1cd809d0d0a1af42c886d3098e031406e80f701ea02a436d8c7f00f61964155803707f2020404680a300ce509c5d38bb117562ecc5d7846105d6025c26981d70f1d028e5c38b7b16fe2e145c1809709a601b4061408d8eee1dfc40a87f50942303c4408c2881032e845b98bd717b22f5401e93b7199e128203dc2ad006a0d9a00fc685075a007c8f2805d21da4f8c0ff832900f60b8c16d80ab053e3394a5286da80f7007c34283ad00ba1d1487693e303fe479403d829f0592281a03dc3290dde0eb40ff868505be51bc0558fdd00d31b6c032c51511b501763a988da803f0eb4342859d0946007c02e80650e8901761d686ef06524ac48a383a5213602ac28c805c80cb0ca400f84a7013e1a1412d8031875a0b8ca6980ad054200da00fc4ab0b32129c251859d013e0eb43428031003e0d4c64592b1074a426c18f829f0156146417189d100d21ce43aa8753268601949ec928b0e4a058c083861104a60a1c8a7406586a64ac400f875526861d4c10f80651ed901a68768653235501961a992b1003e1ce43aa9343043e49f494587250c22094c140940c80bb0eb434282df05c648bc1508e7880a71a0c3808ce2809f1a4c350404b80aa03ec046402b825e291a014c25d0819006e3808689280e0d2c8689075078e06ec0dc82a100360e8c19784271399006e3448267015a315a00ac21914d100462e188da801f1c240da8620801700d40118268801303a414e803f1e5d001e3a690d6800711dc92b40018002002400184771afd000e00084570006337c0078c5f007a001c553800319be003c62f80111b060ff4000803d08ae3d12000c00b000235fc0078c5f0012000c00385550a8a069c0148d868017002c6a680151b0a07942e992ac802b00446c180011afe003c62f8007202203f43bc85c3017d00060048403028600540078c5f0036) (ReplayFast.packedGroup 6 0x256a0b5c2bd245a13d20b4c8db128605a485288e082d3004c2bf813b0b06024404a88e71176236409782bf145a24d20b1c07114a105460a086690189049e3428f06813f027404f80cb019a4d72069c09f11a1033e6d28db907b2355a062cba90e890306217805b019d00ae4b7802b138502a605783ad1efd004e3288071002639fc0548151018a004c73f80a9149a058c3a890d7149219545228435287902a632a8013018225b406281630ea2435c06980a915c20ea409383b51282236a093c1270c9a29c2054c0d3002603044b68169018a1d4400981630d2a1cdc38283a902d60ed43a488ab0ede1b0c18780a882d725041d9416982c6004c060896d11b628140b68a6881a7004c53740c18026058c06991710ea2435c73f8655018229cc0b58a5c818339fc3a890d722e2034c0b180c50caa05a4060816b0026295a060c1630d2a1d4439b870521ae2b84060874682d319540b8801302c6034c3a8917121ae39fc3268a7102d22b9a0b5c17102d3052c21a856502d634949848cf8818b01c453580138ea2435c0098651161a0314328801302c61d4439b870522e219543268aed1662236ca64816d146a1f342a940c5802619443a886550c9a058c86b80c524ea2bb44c7856502d103161aa80d32829004e0b180d30312105c0628013100245f2009c1af02c606a480c88a70ff60314009875121ae19344ca90e513e106be0b181a9203222a4434884f018a1a540c486bd0ea21cdc382917121ae1954326925715ce189421a826b1b5e1b8429f93191f863742062c6550352062420b8163124e1d4486b91710312495c00981631cfe03143268971101e2a8a009c1af052a02a43a890d7031219543268cbb035e0a540d88e7f00260d541f181b5a6fa06920d8d48311b506be3a890d71cfe0624326865519760d3c1aa937c8353195446d875101a606bc0d4829503620ea487841b18bee33c20d4c1af0ea2435c8b8818924ae06a40698e7f036233c49848dcf0a1a315468d814b15c2174c1a341b18ea2435c73f82170e9506be0c483550ea2435c73f864d035e085c3a58cbb052a01540a29483002606920d7c75121ae49d20d4c64d0ea2435c73f8aab0312105c0b18ab70bc2181443088310caa2a3c0d48ab50aba2daa0d4c1631cfe2adc2f08189082e1d443028859108e1cdc38290d71556195454784350c4609ac6ce868f004a2af435e8861106223fc0d781a909e611b41d4856505a225da0d7c1630ea2435c73f8aab086a01dc0b6846f0aca25da0d4ce7f156e06bc1d481a8835f090c1238297064a284a0d4c6871cfe2a3c3a890d722e2495c39b86f10dea1dc4148903707ee0fbc4d981e3079242b20c4ce7f03122a8432681890ea2435c73f8a911cfe062432a8a97150e058c34a81890ea21cdc3828e7f024e154c1da902d1411062632a91710ea2435c0c481a9035e0ffc64c90b51f8e31c42348dc8835f193419d8ae702c60f348528a1e835306240b183550d2a2bc4069875122e2435c1ff84511932386c806419b88a2114c01a897a83131d4435e917102c60d540698295051a0a4c000826f035206240cd87cc8353034c3a890d71cfe4eec9988e4b19d233c4675845b15c214dc6618193281d066e19d80d306b6058c34a87ff105e2bc40b187510d7a0a34000861d0d2a1a3c14a807721ae066c93a816d11b5066e843847083130f5c6798dab1ada392c028906d1aba1f3c7518cb71a8a0704722416391b619340b1416d8ea2435c73f82170e961cdc37891711c1226744d982950ccd058e8b88b2d02c645c473f8a9906760ea43a887370dfe3d7c7048b37220228c20b1c07122e2299a069c16d02c604a43a887370e0a1bcc8b890d71cfe2cf446d8f67290a085c87994cb1c123c549219081052a1f3c2798c990cce520c2d084ab076a12cc0c480d315d106264fe865f13f505b60b187510e6e1bd4094904b22e2502a0b1c6510ea2435c0b186550e6e1bd4094904b0ea2297c588864d02d32c345708b07024e0ed48168a29075226fa0b1c7510e6e1bd4094904b0ca21954326816314ae1d4439b86f5209610d45378a6b287a29920b1c8db02521d4439b864d0caa194437a904b0e0a45c4704816305de2aa489185532709058e3a887371c121bcc328917121ae39fc10b90f329963c549219081010e0a543e786670b5a0fb464892090b4212ac84d8eff13521f345b341518c9a292a039c8db00e60544a7285670e16158c6318ae3236e42c420b8071025635bc03e89d882a301cca7280730ac62b8c32791ac80e71ca40a8826502a2058c2f189971e063b4c44888970ede005c293802f00e61a34933416382a2265c2b6864b246e149a0a8c1510e16236c2ad816328c6252c5a18f6715aa1cb444888970ede05a459a90b1082e191c5a185e310da143c0b687530d0a471c068946723e60f2c18f87ce82db2d0c5a387cd0cba22620b4c86d0c96259431e8b470936444459e416382c605a48e7816d165a48dc3208b3082db192c31e9237167105a6597864b0c7a2cfc8208b3682c705440b18647166e410400b8b3e82c73c0c4478dff112e1dbc448886d10b61c2c22b85912162437c8d4804d002e058c349897482c7191c59c415191b6193c5838b110e0e3c0c448886d161642c491b8417161a336c320849b21ea2c220a7c20112f1050e0388a66827f))))) (q (q (q (ReplayFast.packedGroup 6 0x1d452e413980ea04e403a8a45009e01d45278a5d22a20c4c3468a00827319fc53440758482031c090868d0272289c0278ac3062604f43ca8a41101a21ec27a83db1bf20be426b807482731a34027874302722854123867f0d0a2b0457686932202437c19c86df10ba08fa09cc0c70e8604e47ef8aec82731a3450f8a4101661a4c33f89da809f1a3402780c702761d0c09c92fb14d104e63a18139018e1914027868915ce4bec5458a2523422bd2120c68915cd06de32280c6809f013c0db41258ca2031a027c04f027204ec06f8ae714ba2a3c19d91010d1a289a027c0c7024a04e4120813b07ae031c3228a8914b61c4c19d9101009e29ec51142418d260f5c3a1873b0e1e09041da83ef061e1b0c43c8dff0e8d0906387804e836f0484063413988aa031e0388a5715de06dc46d80c715ce2bc41018d6f037a225c3b78891143e2bac346802f02722bb20dbc24115ce06dc57780710cfe027c57185232366287a0dbc24115ce2bbc101824115de091446d8a1f036e2b8a122c1bd112201c4573879514ad090632585ef0c7e2674571423f90de22a483b423d84c6185a11cc071035f27640958d6f235902d62f485e7016a06ba11bd349003908d62d289e484671874000422da98e235a112c29911e108865988b2d23d22cba060d1ab0181084e10191ac8267078c84a411f837a23d2088c11104262b2a088c1630d1a047c0998ad3037a225c3b7889102222b444848ad5005e2b1c2918ace826704cc3228acc82c704cc566864504262b2c50b8ad31ade058a109c72f0267084c0998ad284272b54088904115a104ce099864d159504ce56a811115a2410456981330caa2afa105c70f0d2a178442a885f20e6267c3104133822204cc568411f94fe047c56681db15a61bfc1058acb11b61d3c9af8a1700e24684528420b83b6193456941db8032080c56585ef0222047c4ce8ac6823f1914569863f04062b2a088c8db0c862b343258acb0bc2047c3288ad300e229440ed8eef067629fc10583ad1122216c30490df082e2b3c82a91c7054a1bac05590c50221076e3258acb0486047c194865115a60abc105889101a229e4567411f8c96047c3288ad2823f01c45408aca817b075c175811f0f8602f2087c6470c7e1c8c0ed867f01fa4f542559137021e0f4c1c786ed0b7e1744a0441db8426005c86783b50c7e01cc13f81bd1122186444d88130002076c11091db044a1e54528422595be3d0c56c422194d608766b78b3083b701ac0de889b1026223c6ff836d043a0f6c89380ed05d209d43e987f1063228e4403943f0d32076a10eca1b143a475450c42138e46086486883c720ea08e41c6420996321a4c58d41bd8e623c0c0de89970e5a1c2c3848647169906f639687091e062cf478182090e62156c781872923f6084c8fc40ef83ae135c07783c507ea06f2109c1611c0e438a105c72d0e121c2c781820b0c862d32105cf0311b608262d48914840f1c0446a420583860f7a061c6eb0e02333200ac0150185080600a89ac83ff005476041f7802a33da0f6c01506f907ae00a8cd483b700549d841d3802a283a0e6c0150fad072e00a8f36838700543af40bd802a02f20e0c01510ad06fe00a8792837b00543cb41af802a1d920d4c0150ec1062600a889e82db0054446416b812230820b4c57711b503de12390e8812f01c4530409580e204aa048c1a31751023e316865680a7447ca13401b8762218a00ac169002a224400d401580a6025c0478091002a24d4325832a802b024444d8813035205a4031809702d200545528202812305ac3f28091012a03dc49a416b91c2024400a87e5012a0af4325893e81ef238466281a8812f025c0b4893b01ee40c204bc93b02d2025c07bc86f1126006a04bc097127205b40b580f682db24fc3258934812f025c04a85e50cc503de31f895c802b0054029c16900373c0c4a44015920e224443680150036014c0b489352932080a029c16912b602044af401b80a624fa00ac907002a006a049c32b0d61006e0b48203112221b404b8095003619844ae886d012a47a40c4401b927605a4101801b012605a410189350d7a2022049c1af129d006e2d288d8802b05a4448886d120e05b4818801b1ade01c400a401b920e224442d816d10da40c40de809302d20864534801b0db9024e0478093012e1c0c9f6834325ea4f2412b824320e6181c49c85df0e461bf40df80f71a7d06fe39187032502104401b41bd82d20204471416d82da06be1d4886311b5062631f893882db08644ac895d02d705a404b80951d663c0a0b4c1af02d20624470416991b6250c0d4816902d622ec0488095057a1fac44192cb0c8a193449c920b0d2a23f40de895c82d705ac0b681bd812202548fe416b82d6194447c416b8ca24b2c4624169835205a44a18091012a07f4097816b057e05b20d8c8db259625b20b4c071119606244648943037a06fc467809102d2234c0c488c9012a250c32888df057a07043f4881107b60ed486789390fce217483981b0838305a446981891192250c189865111bd06fe03888cb02d2234c0c488c9012202540df81c11f1a44220e0c31311be091c32588dc837f0624464807111960cec4a18091012a0ae40dec2470363193446e41af82d2241a0d4c07111cd06261d689430d1a048a0b5c091012a05aa0b6c6510c9a) (ReplayFast.packedGroup 6 0x2e145b884d9008a038c15b88a103ae38a45b940c7809e00343a086ff0e7e11a42318c2d181a13041718b97056e0eac0b880e4815f2dd45f3846317d9023e0068b7b08d2302a03dc07b000902365d2855f190901fe5fb855f172901ee006800b11dd01be37f8469267a30d42b78950800b1c0437f80050cad01061238a52807703ac5c0804d16e9002e144800a80471c042398f6a8017008c60c8b7d00ce003460380e90e021c0c00082e9090e3ed4020804f2356306c25980e108c6002c60e803b18420abc26c8157075622845e881f503f22292011cb7d00461bfc1448001008211f40278469184215142e585848083003460380e918461c0437586e90dfe51d460d84570eb9008e006828900421ba43778703180e2df40008c1b01d20104174845d07f6013c96f864709221de47e18385182e008c64b8c011f2e362c1b88109177a07bc0b78535191205aa011cc2116fa1174020800d180e03a43768c1d09b239a40e5853503a214dc5de8ca52102168471d40218e021bfc23e808e801b0234010804f00fe11a403d800d0e7e23dc9a98e43015e1c0c03784c709c251347d6803300460514194876900ee031c107891f024608b2057c07b0042003439f8e4311ee4d4c05784c680ff01ec010800d0e7e23dc9a98c1880f7306c010804f08c2307c010804f08ba01dc03f806f0db245bc96e807b0756038660c84c11725031e010800d0dfe4b4203dc171018e01ea03fc291055e01fc057c0e1001a00847d68023020a1cfc05788f681d7010401f8be481c3041403780210e821ce436c916f25ba1b3c2728ead04223f8c1f8407f983e0a5403f81710042013c38086ff051603ac07086568247173c949407f8042003437f8cd925a101be01087010e7e0072010c1c9024601bc045807f001a236c39c8581004205740a3407f824a01bc0b88457001a1ba437787410ca6022c323828b05222df40008be1045200fc03f87771d7a04cc60b838525a62ef484083a0826704043758d6502663aec1b684eb22e61ac417b8c22824b01bc10b820d0dd20f940b88457001a1bbc3768c1701922df41458291070a00045f08229007e01fc3bb8ebd25a62ef4840891a8193064c242849703322ef460d8c210a6e05aa037c00d0e0601bc06483cf02a1032608080c7043501be046828b0e0605043a087390dfe1cfc037899112da0324062830f0e021bac37487390dfe1c0c334912314ee06f48e58897270a1dbc19488f323a21b1434782ef09e617142ee40c98dfe00342c486cb184101be03b87030282457c00681ef00dd01ee5be8bd10e821ce439f870302fe06da037cbd10e821ce439f8b7d00f605fc03780c4818f1ba437781e303c20e1c0a8408d852a2df2006c00d011a058406385350e06062a063c549011b023400686e90dde0e22046c00d04fe023203dc1b1177900361458295001a0c840468647009e01ec06680d7089604fc063407b801a1bbc3a0807b1ac23d7203dc08d0c8e013c14a807b001a03240a88171024a516c09e8c1e82a31c043a087390dfe1cfc381815082cb068c5d1407b8666003604686430dde1d0403d83370019053670d9430827b0a44075c61916fa00045f080eb08c23c9c60d87770c5a3af489f8c22801b0234323804f052a0a2c03d813d0c3214d460f8b7d000203ac230846b029a306c6108c170c5a152c6118bbd09ae00320a6c3af212901ee03d813d03e20c741ea407b811a305c15787410e721cfc03d82c3058a2e4c14a828b16fa2f8430c800105ea08a413987d10f0a21c209ec13d02ca0234377852c827b1ba4377813d05fe0bf41c2413d811a1bbc09e810104fe3a4c10d413d811a09fc323814d11b61ce409e85dc829b1c0439f801d027f1bac37492dd0c7104f604686ef0a9214b2046c123011a236a09cc6b116c6308a091c6ef0e820bfc17d408d8dfe1c040918291027e023432b85750b6204f409c413f8dfe1c0409182950522195c29a8703027e2f845be803f029a062e0a0816a829b12442458481031504fe37f870102460cc41928321052a0a2c14886570e7e15ec09f81c9029a3d8ca5341c98dde1d046b0418b9836307c0c58c18836f050406241b196fa05e45e8413d864e0c7422441398e72388c0a341258e8215e41684123852a0382090c535127a152c0b540e18e7e2df436c8653183e013c235846708c2308460c8c1b19fe4d4c26540c796fa029e60f8461183502363a0873f08520aea027c1b7009e2ba203ac071079d013e578804f00ea01c40538a00809f023419d8075009e031c05390f901c2285457683bb22aa3b5c45387fb06b607244d340a7809e031c1d68122811b01d402780c70dfe43e40708aed014e2854046903a81c3031c37f874d2392005c51040a781c204840928139014e41ca09cc139077a0efc035869512a61f4c0df83150d8627d443c4139a87a13548b541258bc21a548618ed7243e494c45488ab01da082c2e388690fb236bc4058f7a8243178434a870f0c42217c06fc8ab203101d60928aed0d2a037c090804f018e43e406f812515da01d453e834b018e1c7c07082470dad048652080e081bf01c452b407580ea037c5738071009e031c8d090f9149d01d606380bf0241013e063804f15da1d0c7ef404f80e204e409e804f00ea293c063867f0d1a29a450089b50d2622e40fe81b0827b)) (q (ReplayFast.packedGroup 6 0x306a00ec00d000a002424b804f180e307c07886bd0b861c0439f806d09aa116460c8e3100aa10bc5e884050a02132c41e895703d6305a004cc1f184200740048c1a803b001463f84851832003e232804e8013117c0044005801e194c002400f8046236c007804f003a118c23580050a2a30e2011c00f009e007446d80050a2a003439c873f0db631fc8fb401d800a0194007804f000a003439c873f0db62e1c22f8465170631fc5c0400f96fa0034380800f003a00f46098c3326a6100c8038b9d286246ac5e28bb500462fb201ec005001a1ce439f85450076172c9dd86da803b003c0278467003a001428a8c2100771bfc02b401d800a003439c873f0db64e84622400f809e0074075804f007a001400686ff001e302c61685cb01d21b242c2858f186a14d42a4817105da13745df90c917922efc0068c0b000a1b2461a82ed02e21af4020803b17ca0c6c0b683d71a5e2f4a020c00d181600143648c3505da05c407486bd0e0601045ca8059134a0abc18c8ea30fe22eb43bd87ca80831cfc05088510999007660d870119761cfc00e8067009e0014006873908c2010402985150b9e049c5ec805f16da30fc01a83f909b201ec5f5806f02e205e47908bc280f700d45ec800d1822001435e87010e064c0c4e580151fba30aa037cbd9001a30444948067000a1af499e80150eee1dfc61588150fea3f74186849f271e272c32c82ad1805017e5ec800d18221c0420284bb286246ac5cd810717662fac7ee817f038e396c615405380a6013c2308c1e80a7138c00286ef0e82005c95885bc8083001437486ed188a138c28a84b30112156400b8e16807b4a741914023856e26da007cc2d186211845c040098ca6013a002c00f000a2df4020804f0046002437486ef0c8e00f460f86bf18463f0c1c28150807b0034494804f0e821ce40b88f29007a0fbc60f86bf1f86308a01ec1110eee3bec1898311007a307c00086bf1846236c92f820f19ca4234600403d86261dfc3fa8c1f17a21afc767808d1845003e37f870314d600340028b7d12520104027802300121c0414b82430c8e0004174800f02e23ca43bb877f1d7a1fd418c82af007a2d8459d807b0bc2089c07b8eaa807b2394138811f1d1208c2007c70314d61c043a087390e7e003c062803d1db60874a4d404196fa001460f845700460024233846100822fdc5fc93531f6a31fc5c88bdd17fe0bb4850404188c2119c0208c191f6a306a020c02308d6119c22b80050e021bfc32b804100a62f946638bec80831864230846b08ce003449484570dfe45d43e88ebd0f0a1ddc7938171008222dc61985450b1501060b887010dfe1c0ca098d8d00822ebc61d81750b1615245e0404182e21c0c38094130e7e4d4c47b8c85173a152c0ba8b8c80470034603400f8e060502004c005183e0a24006800516fa24a401187010dfe195c22b800f1bee301c5f08c0100be002461186590616326a007c7010dfe195c22b826b001a09f46038be11f1e1e044058041001e0ac460088db0b86478c611943709a213f2007cf8f0f02202c3bc87c90eee208c01f800d180e01fc01f800d180e1bac39f86bf18464f14a1b8e3d09de307460d8f39001e12942f4824c80831c0437f865708ae2f847c78781101600fc0068c0704fa1bac39f806f0fba010403f86bf184613c4a1b40418e021bfc38182af0432010418980a480831c0437f870300822b72046cfc3182d01fe8b680bb09fd01ee380873f0e064c0c68584ce80df1bfc09c402396fa0014319802280bf00fc38186bf14d60bb4380916d048e2cc2011c6470045014e7078bea8047029c027400b8b02236a002c8db0a1e0014005800d0e021bfc02784af0cae18640118b7b17122dd40298b8108b62e0c316863317162ddc8ba855f0fa22dc441a809901f212dc5c290a316f20c14285405396ea00345bd87010e7e130400e8b7111b6363428385170f0e07c43e980db22ea0c245bb4023801612bc027805309c201bc5f6846917ca4efc011853500be0592037c7010dfe002c257800d0cae186402986330c5a1384002807b00de4efc01193530a6a017c0d1808d174d01be0278005095e1c0437f800b0cae1864029862d0c6601ec23486eb0e7e023c5fb807f22ea12dc75e86710eee01ba03dc4e100ce00346098c4717fa03a417680f50abe1f443e98b9d106a03e425b9353188230cc85184db180a06fc0e8909a80a7013c05780c7184101160f883d4800b2df4022849100a60114002800b00f6038c2e58e290dfe06842c740e38dfe038c2eb8e2e81c70034477800d009e038c0b8834901ca03ae22e8c1a81cb03ac0728c2c81d700340758c09179e30545dd84dd05f205b2075c067267a1ddc0728c2517a630d426e81ea81cb1c04381814c81c71bfc071407b808a1bfc03d80e38b96163a03dc04f00a600fc0228005001600343778171226e06540c888ef069201ec60d845d184a302c61a8bd303ae07fa03dc70119763782029c045000a002c006870317be2f8c24882eb009e01ec5f3845d17ca12cc2608be9171e13640718bb901462e8c0298171032a1b540eb8bca80a71bfc2c785d700a62f2a071c00d17be0bac380870303ba517436a9445174501ee00688ee808b0014323807b0016013c0578c21009e002c00680c716f62dfc5c182eb00da116c5c084b30982) (ReplayFast.packedGroup 6 0x225c3b7868d013629ac0178a6e813701c401d8a69040606f444880db0652034446d403b80e2039404d809d119a506401d40e580e2036c291812a81c70f1c1d48941023503860388a6e81b7180403888db01b6038400b81ae81c3080c1a586010a7603846b78a6b035e41040878a6681c3080c29d834b0c0228d482081af021e28c206dc6010b5206ba064cb530192236c1a59047076a085c2d481bd1136204c0f983dd158d032646d82170406014a03fc68d00fd031e0de800c810744ec0418261099d03164ea8499009d01860308cbb0d1a2122061c5830afe448c09a88f28177075c1b140af92d204d44b54005800a39ba053c0052811029600293f88143001456d4097800a3a8204ac005280d02460028fc4811f0014940408d800a4332044c005207501fe0028e5080f700142e84077800a1d12037c0050df901960dc93a480bf091c8b140599e122a7200cc25d001b001402b8059001a17bc9d784270d12185c8e091df0032245446d8f03280e223c0ed8dff1a6e538200cc005133a4f548c682ab0a62189a006c00500ae003400c40598c96015e101803d807a014e0048a96807b013c09d803d040652f402988910ff6448c51e40539cfa4e1a01ec213040600f446d85a90ad900f61018b3511460ed446d83a9128100ee2d28010804716bc0274021a596236a00ec64f009d004600891b10042007446d92cb004600ec55789c50e9e025c3268aad01660104505403b922a008469b8021122a0eec46d801d0b06025c45388a9115a1fec40288131cea41441ee8129029207cc0d240238ca200448d8401d803a318a008c023235a00f404a8011037a245444b876f1122236c8e58a2b163200ec346802f224900f604a8011004206f403880231136204c8d686dd035e090c552403b800a24548e58adb1455008e008864b004206f444b876f122a24b458d8023065628ac4fc803a804700840de89150c962c6c4478dff112e1dbc448886d1632082490589d90c7e01a458b401180222b1c011864b122a538489283bb288e00ee31f8b16803b00f401d801d122a013c58a864b0c7a2c6c8208b16807b01c409589df0076080c00e8915239606f444d881311221fec010804f03fa04bc1f0835f061e090c515868d0ca60eb43d78b1b07e62c6201dcb1d003a1954027402d8f5e0eb4152802d218a513200ec071025605c44ef8071160a004401d8417003a4f942b7891523ae39f46d98fe90dc60cf4448889b10b61eec4098111152607f41f083dd076a181458a83eb0c96073c58d81ad09ea4524515401d803a46c201dc01d236200140b889df00e22c1446d801127ca15bc48a91d71cfa3fa419c8891112e226c121881300761e540888a2b03fa2a5434683ad15b60f8458c8209268100ee2b7817100e22c149f28fe904862c54325863f0d124ebc58c8b1b0a0a2c5a00ec8db1a2e007401d89ef0aca115c322907d150627ca01dc17100e2050404b812f003a236c01d8b030aca33c201dc74f21ad007600e802103fa277a010c011158d0076008817100e2236c2bb8141012e00ec22b8cd327fe3de400e8c4b1c62422427d8a54803b115c03b90b7277e231a008c01100a6007401e91b1037a223c6ff91d5122900460108011007a08e48d84053803a086458c4041800a4d7a008c03d2362245467a83b516de004400286811ca2236a008c03d2362245467a83b50022014c0208b5480a7007401e91b1122a33d41da8011037a223c6ff91d516ae01063ab902c807b236c04a801d2596194448a89850c8a08643588071028200ec1048cf2807704bc4ef401d807600748d8401b8036236a01dc005001a008e1018b148043192c892401d8026236c2c18071028215dc3a8801d15262614582814b07524c1c661401d8026236c2bb94e4801b283446d400986da080c56589f706da080c59a4005800a007449e8005001a022c01d855b00121ba437f86ed090a191c1468c2318361564010401d800a0034045803b00121bfc00e8535090a191c1468c23183600861198b4e803b024401d400d809e00ec0048005001a308c60382ed003a307c0118c1b08b6008414986bd17c23b440704023800a007460f80ff001a301c0048c23007a1384149828d17c200040118c991c86113430c8c1d07f245d426d86430fa220d424e85911c5200346038bd103ee07442e04023801a301c5f0800500760a34000822902e2156c00486eb0dde1d0437f873f0a6a3a4c090816b177a06643d59377182e07c484d867305b6300400c8022803b013c01d845f08ca306c00e8c18807b00ec2ad80050e721bfc2b58cd90a6a17dc0b5403b984200ec0048005001a1ce439f8497004212bc36d40218012001437486ff004100ee002873f090600ec663933f0b96131a010c28d0185002600488da803b0014380935480130084027800d180e007460f80f10012001438086ff0cae0a3414986190c5a00045f08c1b05d2157c11484d508be11645c981891842306489d8e31032e2f440ea8bbc804300740068c070d1e00143a087390dfe1cfc24284970bba519c07d80c919ca3004010829317c20b6c011c2b1146d00860028c210dd21bb493c9463286a3ccc49e816a803b143c0028009001a301c38086ff009e0a4c010865717c2306c14686190002157c070845b0b963082004c515000a002424b801d2742))) (q (q (ReplayFast.packedGroup 6 0xbe34789dd005d018e32786bd11b6014c0388141007a018c307899d005e1ac42d4858b19b233f2031d113005e061a018c68d04b65134018400980122cca02ec009146d01660048b3a80af00244014053801246c201ec009269900be0048b62805b00245874029801229b2012c009153d00760048b48803700244f5401980122d12006c0091681002e1a5806e80130034004825d00162a6c9b2807100360504325863f081a024c3e68cf280170034004864b003218fc12e801b00e21ca453b82ef100e0ed4206834b044a51ba004c01b0016262400e8707004a002c03881110036003402e91230012278c54b81fd037a40e4745889111360ed419e87bb0ff6204c8a4835f07c206b41f581ce804b236c03f800c803b002c59a401b801a007400d802d001a007412e80c7112e217c54d864b0c7e013c3948759005e2cf40148b471686009448a85a9162100be088800d003a2a6c39e825d0c9618fc3458707005e201c3b6868f0f9a0c3c69192b709760b8a017c00d003a192c3948a9b0eb21c1c016800d003a0974063888f1bfe225c3b7889110da192c00c863f005e0ed42e1800d00322a6c12e93650c9618fc0b882af081a024ca0f80730f9a42a43608ddd061e02ec2ec8d52805f2ce4034840d167d0076016800d001600f400e80a111b500b600680b10016193c3298053003b002c598802d06960072016c1bd111e37fc0058b350e0e00348348807288e2cbc347892f165900760de889110da002c00683b5206a44dca3782990441003646d805d003a28e402b864b168e2514344809502c600b4006870d154100b61b681bd112e226c3b78813241637e427a91db05f203ba00ec057003a0444016867d012900b602b863f00ae192c016401d80ae192c00e80570c7e00b63e69278803b015c8e0864b003a00bc121802d275e10b433e85ef047a045c04b863f0102013c73e888f109a225c3b7899d0022016411a86950a42482c514405996721484586402f805a02040278e7d112e1dbc44887fb0fca015c33e85ef047a470402e870706b21b8c372833900b2018c04b863f00fa00bc59c40598102013c02b867d0bde08f48e08707016e018c04b863f00fa298c518402d80ae0174383800d04863c2402c80b91411007602b864b00f600b400e40818c9e015a016c0570cfa17bc11e91c10e0e158c01681bd112e1dbc04082430c7e4ebc2168117012e28a458489f9161902060de88910ff6015c33e85ef047a470402e8359067201f4031809680fb015c51480b9161900b602b8a9d001a00b4504407b80ba0db4386800d8c9e003202bc00b00ae014c0de88970ede002c02b8acb166a28bc03881af002e2cc4189920b13f248443478b2d20be2cba02bc8db0016038c02b8a97001601740388f6722463372032c08b0b02532a02ec07100162994038863f0c9601742f7899d025501760388a6901c2192c02e40638556095202ed23714d500663278018807703b405e402f837a223c42685631d0900b612180b88017080c005802d00761b74121806300ba01ec46d80db0d1a02241a583ad193a180439491b7150a0c74032898d05c200bc48584bb0de6029a032c34b193a1a3415082c500fa0f4c032407d9e9e128c1e8407b91b6036c1d6868d0c0203041718f7f236e129c29780ab053e523c485405d81b6236c031803b04061b74121834b075a3274016868d00fa0a8414f807b05c602b405591b70a6216ac485805d00c901ee06d83ad0d1a0b1403d84ce80fb1a3446d809501120d2c1d68c9d037a226c409872928de0b6c170802f076a0c3c19380ad098e0f6c0688ac680c700ec10186dd04860d2c06d83ad005a06f444d8813112221b442d868d222e105c46d80950222018ca378e8705b5018e46d80a10696327414c90292006126c3e68f7d0a0e145ca4a9136805f0d2c83a9189131a48fca528758805b00ec03180db0d1a00bc04f808100161804394802d01fa195a017d49f01b5002e01780d3040600ec005802f06aa036c30086530192026c045817108ae1a341578729193a148c04480730eb208542c0807d028a3a8c2f884bb2505026e00880db040600bc0de88910076002c0948ca10486194c30080c90ff6226c409888f1bfe0d6c19c9125158e539448a85a5152a19bc4f3400b805e034c101802f0016026406d80ab013a02b434682a301ca00dc04d88da81cb022c0ac81a1034e160473694a31c4a19e47b640d39ece236a04ec00b005e115c01d8203037a224404592c500e6027420b84250976130430588db0492170c2c08c6f1bb2375c700409d805e080c96280db00fa236a005c09d005e080c30080c9011600bc0b8845701b60abc039800b0be10276017820301b61a34151808b11b608542878581099648ec069402f813a194c46d850f01b6085410181bd11221fec01d835b0dc6036c346860111b608dc42d8605082e133c7be80ab01d200bc04a80e5158d03a648a80e589560342017c0db11b61a3410181bd1122216c3fd803b06b61b8c3028417099e02ac7be83391942090c30082371136204c44b876f152a034400891250b4a00bc4f340d18d1a4a641d184a300b9027606d868d0c02194c46d823700760d5410181bd112e1dbc44888f314ee4104017940b1e2603f403f86dd048600b204dc50f095100ee0388203037a224401d8a6901b6) (ReplayFast.packedGroup 6 0x4c6ec802f18da0014027836d002a064c8488820802b004c027836d09b237640178c6d004a0a546d3800105d200140218d5901da005468c88210a6e43241ea81e91a81005600980ed09b208a4174806d0086063c3598cef1b7a01240f5804703ae005401d90fb0f8e45d425c8f8b025a093a027c013001237640178c6d004a371414a8da700020154002899f0faa391c0258dbd009e35649508d190d661c7c1a58090809f010c0c981991a3233bc29b815280971004174804701da35640c981991a32074c67740479d4a1f4c26c89a103da075c68c81931ab100e60048dd9005e31b43288295195632cc6d382931ad201bc146800105d208a42af8d2d22e612e402e8ddb0d6219648318307061a36646de822f07721f6a002c01300723564021814f001200e400293148073004c00480051bb2087c9ff874f1a2e1cdc38d84531b9a00bc0128c6d00963712002c8db000a33bc02180710072002432680c28073002446d8d17000a33bc02180710c8600e483f8dcc800b0024038804f0e66011c326864520c21324263867f000a4872023c0711b9a01b40278dc5004644ec7258083259e0a4c14a8cb3051a356468c80dd1ad201bc6d3804700020754174855f00ba2282027d2b528260024399860f011d010e02f8d59011201a4021933b00ca173c0274069801201a468b88da80d3017c6ac804318da063467781831bb2017c6ac808902e2173c2c3405f811201c40218c6d02e206140bf94891bb233bc05180230a9614cc06b90970899013e0098071008631b40b8821f028235640bf8cee808701c402f804300d233bc0b8814080870024046816900121954004807102e2020c67781e71a82043489d931119660db4328804314ee23cc322828d05261c9ca0580011ad2373402781cd24a50236038805f1ab205c46ec817b030234646778083822a4c4a02fc00900be0db40b886551ce244ec14682951ad232cc000835d1b4d017e00480fb02e2017c68b8655281e4b3c68c8cef02ee173c6ec405f802605c40f282228033236c001c003001a00240388a6f1542193459a8645167a468451c8083001100360098009003204443a7800300e2193432886550c8a003402f8a9d152e02cc0208a0880bf002402f86510c9a2cc400c800300e21954322800d1672178407b8a3501071d3c020405f8026002400c800300e2193432886550c8a0034088874f00be2cb405980411461017e1dd801d22aa1a5405f8373114e22a43fc806b0ff621a473a833f1b5e04c42f080b4801b004c0888a4714d6299c532801d22aa1784a1d40038012004c038811111b64b2c001896d03fa004c004807111b629bc3a781110c8a19440a18a6b0d2a22e40208a028007004c004807111b64b2c0a0874f003214d408880730c8a194432a907b010609ec59c8b3111e633ac02f80031c8600347be8a348107002446d8083026a2622041c01303fa04bc6698f7127fe175c35c845319de164c14a8082803301cc46d85a500322c1c00980090e9e04440388a5f008228a405986511619022e30782068113195400440738c9a0022009c8db001201cc0094083989600c4675408198ca36fc01780291b72495c6db407f819e0094942407d8c8a002203dc6510011014e6378dc700a6373a01ec1f1007901d60ef932680cb34646ec817d02f631b47258d58807b490c800402b989e346c0178d148027193400985770caa1914038802b028200f467480650b9633ba032c059005a33ac3938c4a807b01c40a0802b0c8a1954009857724ae33ac01e8cef0062312c14a89471c6226f4041403d8b96004a015c07100f6085c01e865100e201ec10b803d00ea00ac0098a770c8a502c2bb80650eae0bbc479807d076a40b49c283a907de0c3c361887b10fa1fec434807f0c9a448a03fc5e122521aa46d7407d80e201ec10b803d0c8a502c03288f314ee0bbc3878749114e22a442d886921de193489185e122fa01646d7407b8eae00243228073075201c453b940b0e1e40fc1fb83f105de23cc18783b510fd01d60388073117a004c2bb807480cb01c4094865500ca00f2039c583002501be6598da7056e35a2034cd1902e63562031d2590b66147a027c431009d0176219804e80b31164027405788be013a029c45d009d00c6230804e805f118c027402d88ce013a014c469009d009622d804e803f11ac027401d886a013a008c5a10021006e2d58010803316a4008401783760042006c4e11ff5002646d805300361a3400f82370012148c006400991b6014c00d807f003e044434682370012005c00c801d0d260224014802d004a1c4c1dd8334805b040c1d6834b006200bc2d483a1074a00b41da8299134500c6297808c805f06e40dd868d006200dc06c84a3015a0f42014c01b003e0eb4004801d002e006434680590496037a00bc01700a5006e014801f001200bc02e8053002e006446d80e3022202cc00d402f80a6005c00c8029003e002402e8247003a236c017867f004a025452c8110805f003400f80090052439c012402980e200a200fc64b003218fc46d80530d12180435e805900c605c4327802f0bfe003435885e500ae16a4519801f0c3e219c434886d10fa47a488893db0d860a6424d84f3061e132c26386151ae601a463e87cf29a62a6a034c03f267a0ac411593b480af014c46d85a900ad)) (q (ReplayFast.packedGroup 6 0x7c403e8fa10de21abc84c804100da32641da8013082a00448408391002e015426180090526009c01b808500a2003c002807d1932002c03d80712442097c9c2926124ea1dac6794009801601ec00d800f000a018c0218041009e0ed40098073299a31549108008803f12cc25f8011072201da00dc00f000a002c039807d00f601c400d803f009e0134a2d873b005216ec65d801f02ce389c07f8079035500a600d804d0e7601ec0078005009e01f401584e3001e0014005807b16d201fc014402b89c241848ee401f807e14a4713401b801e0014005807d1932006c03f801f0056384c014402b801e001400f80ff00f6389c03e8c990016006c03f807300e200a465d81b503de0192014cdb71b460f646aa401f80161d2c00d80132636002c942800f000a01f464c80cf005e01fc0398c550a1a007c29b8d0d1899007e58494331329006e14a828b001e001403e8c990026002c3a5931b18aa0204015800106e225dc8b58972802701ec010400f89e6002c02e88da8017021c46d801300ce004c0348029003e069c00d828d001e245c005400f8112003c0418004803f013c00980d7011201cc03e819302de01d465d801f00a5006e014801300d2069c14680010036344c6db83710015006e02180230dea004c03480d9011201cc65d936d11d6006c2788833026d00a6038807301120534725807d00f601d471480c48027020c009401f841e013c02580651976007c63480291b85007e012802f18cd004e0198171011201f4002801f01f6064c0cc829505260a34000802d1b5235ac68d8cf101e208a401884530a6a013c3d580131b7d00c668d800500fa01ec0fd8dcf1f4250dc26a8dbf122e4d8c6cd402d80fa0224002801f051a00040358293006606640c9808500e6003c02b88db009e083c2298dc31a2a33ac6b38cbb02160124114803511d64a3c1fc8dcb0352134c41b90010939007e00f8c6f005a00c46e38f931b9d007e007801f00ae319c7c98c68806700cc02788da806b00d42278058806700cc04180390086519a01cc07d0112114c041806f00b2017c141807300e200e4811810101f60a5c06280612649020e044807b1c5101d6021804d20f9016604180c505260a342fc80c5000a0a3403d86b100b207ec02b8dc280b31ac402c800f0f9a37c200dc0750035021e03788da810701cc9b640198032279203cce1b011650c2009c01328d50116009804480c7004c0314009815e0022037c5eb001101b60098eba80d3004c2d9406780264ffa032d4490011017e0098f7080bb4c54004405b8026496202ad0830011013e68b8008809b435c004404b802638fa023c57f0011010e3a78008807f1c74004403b8026044201cc013043500ce009821e80471cdc0044021803227a200ac01913c5002e00c89c2800f076465681130365001600486550012001c0108004800f002c1498009006600540058005000e15f403887350c8a1934229802326da010498140338522002a00ac01309a2369c00a85b31b790056019801500020ba40358007000a010c01c81c1037e1ddc4398d19032e06440ca8c6d19de509c6ac4039800e00140ee81d71a3206546ac4033800e001419680ed033e356200ac289001700243288009002a374c6b4800b04520014003857d0c8a41f46e68033032e06740cf82951a3233bc6ac8da703aa012408580ed05d243ea019c00900260014003857d0c8a41f400a8d69001608a4135858318da0a5c01f80331ab204048fa403398da374c6e6840109b2010c07380790eee3af440a84b9093e376c32c84f106ed00560048005000e15f47218dcd1ad2002c114826b00fa00546d38297032e067c68c8d5903aa03b41008ddb0d623d5c64b86591b7a340c6cc40158012004c00280070afa390c6e68043052a31b401184bb19660eac7f282af0eee096475e84b91bb5002e000828d001235a4003804318da019c399828b0c8a19346d3832d267a1ddc3bc88150f0a00546e6802319764db46c68cb30132016c25d84c5006e04746e983f90812136424f800b0b3e37dc31d401580120014003857d216a390c0cd80a51bb6374c13e823b06f20bb48128d1903ba36f2003c0090c8a376400a800718da00a46e284ed1f25001e0098015051a00041498d6900760db4003845308a2035c2d9803302de2082003c009002a41840028d31000e1cec04380850072011c6ed87cd0ce2027c31b815b023100ee0048015000a194404380850072011c6ed804b24ae00ec3e6404b801200e40238ddb05ee45cc3ea8e470096035c066822900d641846e980050c9a34c47b5873b1b8a0ff402687cd040a19dc0848636809700140218453276614d40af81d102aa3462023c4ef0d7100ee0029061007620cc228403b801231e469840398012418400280cb01aa0364229844f1a62103c39d86770d621f346ed4015801237640028dcd005e00946368dc5052a369c01c864d051a0a4c25d80011ad2374c00a803b133e012c6de830d060a376c6cc863b0c3a21aa01dc0091b9a37640178c6d000a193414682931ad200946e284bb1ba6005406c80d5080200041148cbb01e60a546d3805506da00ec6ac9315008e05bc38e80911ee60e74054404781da000468c882103aa0c341008dda80770004114806d0326066468c882119de042c18680490386376c3e884b8802b) (q (ReplayFast.packedGroup 3 0x22000c00b00f6006c02d800f000a01a4031804f0022071425b8043004607c403e8fa10de21abc84c804119320ed400980011f9e48846488025135600744d84001801e001400d805b00d20a4c005807b00c6013c00881c5096e010c01186f3007a007c020807d1f421bc43579099008a0c240368c99002e05c403e807b00020094003894d1ad615a465a40258f9a3742003c0251a2634ec29b8006802f002c03d801b001e0014031804f0022071425b804300fa326402083b5002601c49b8922119224e144d58cf119d614dc661401180f6006c02d800f000a01a4031804300461bcc005804f007a007c02283090196) (ReplayFast.packedGroup 1 0x1ec46d807300fa013c00080470006003400a801900421494a1e400391b6000c4f640018112021c01d800f000a002c03d801b00c6013c0f88001194a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32893 : (runProg 6 (evenMask 217) (s32893,get4 s32893 0) p32893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32893 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z774,Z5196,Z774,Z774⟩,⟨(R u1 Z1672 1),(R (R Z6454 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2560⟩,⟨⟨(R Z166 u20 20),Z3830,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z958,Z5435,Z958,Z958⟩,⟨(R u116 Z1852 116),Z6877,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z368 71),Z4421,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5707 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u38 38),Z7181,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z559,(R Z4848 u127 127),Z559,Z559⟩,⟨Z1386,Z5998,Z1386,Z1386⟩,⟨Z2286,(R (R Z7590 u28 28) u92 92),Z2286,Z2286⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z808 u78 78),Z5250,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6554 u28 28) u92 92),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R Z2635 u52 52)⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R u93 Z1054 93),(R (R (R Z5472 u42 42) u106 106) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1896 u38 38),(R (R Z6949 u28 28) u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2839⟩,⟨⟨(R u65 Z428 65),(R Z4510 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1213 84),(R (R Z5768 u42 42) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2095 57),Z7268,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z593 u92 92),(R Z4897 u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6110,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7668,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z859,(R Z5306 u127 127),Z859,Z859⟩,⟨Z1791,Z6658,Z1791,Z1791⟩,(R u116 Z2698 116)⟩,⟨⟨(R u71 Z319 71),Z4022,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5594,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1963 102),Z7033,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R (R Z4582 u42 42) u106 106),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u57 Z1250 57),(R (R Z5784 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2216 111),(R (R Z7357 u28 28) u92 92),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u126 Z3206 126)⟩,⟨⟨Z654,(R Z4953 u78 78),Z654,Z654⟩,⟨(R Z1574 u29 29),Z6206,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R u111 Z2453 111) u127 127),(R (R Z7740 u28 28) u92 92),(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3782,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R (R Z5374 u42 42) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,(R (R Z6819 u28 28) u92 92),Z1825,Z1825⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z336 7),(R (R Z4215 u42 42) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1127,(R (R Z5663 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u71 Z2010 71),Z7102,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z529,(R Z4739 u78 78),Z529,Z529⟩,⟨Z1322,Z5860,Z1322,Z1322⟩,⟨Z2249,(R (R Z7502 u28 28) u92 92),Z2249,Z2249⟩,Z3321⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5014 u42 42) u78 78) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z6362 u28 28) u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z7777,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,(R (R Z5212 u42 42) u106 106),Z780,Z780⟩,⟨(R u65 Z1695 65),Z6498,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2584 u52 52) u58 58)⟩,⟨⟨Z185,Z3837,Z185,Z185⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5449,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1857,Z6896,Z1857,Z1857⟩,(R u126 (R u102 Z2815 102) 126)⟩,⟨⟨Z387,(R (R Z4432 u42 42) u106 106),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5756 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2059 102),(R (R Z7217 u28 28) u92 92),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z570 u28 28),(R (R Z4862 u42 42) u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1391 u92 92),Z6014,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2291 u106 106),(R (R Z7596 u28 28) u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3647,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),(R (R Z5268 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1750 102),Z6578,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u116 Z2642 116)⟩,⟨⟨(R u102 Z286 102),Z3883,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1064 93),Z5479,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1903 102),Z6975,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2854⟩,⟨⟨Z440,(R (R Z4555 u42 42) u106 106),Z440,Z440⟩,⟨(R u84 Z1221 84),(R (R Z5772 u42 42) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2121 121),Z7294,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3071⟩,⟨⟨(R Z597 u92 92),(R (R (R Z4927 u42 42) u78 78) u106 106),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z6130 u28 28) u92 92),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u111 Z2428 111),(R (R Z7693 u28 28) u92 92),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,Z5318,Z884,Z884⟩,⟨Z1805,(R (R Z6721 u28 28) u92 92),Z1805,Z1805⟩,(R u116 Z2704 116)⟩,⟨⟨(R u71 Z324 71),(R Z4055 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5610 u42 42) u106 106),Z1108,Z1108⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z7058 u28 28) u92 92),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u116 Z2910 116)⟩,⟨⟨Z493,(R (R (R Z4587 u42 42) u106 106) u127 127),Z493,Z493⟩,⟨(R u121 Z1271 121),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2222 111),Z7377,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u46 Z665 46),(R Z4962 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u93 Z1581 93),Z6262,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,(R (R Z7747 u28 28) u92 92),Z2472,Z2472⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,(R (R Z5378 u42 42) u106 106),Z915,Z915⟩,⟨Z1833,(R (R Z6841 u28 28) u92 92),Z1833,Z1833⟩,Z2755⟩,⟨⟨(R u7 Z340 7),(R (R Z4276 u42 42) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),(R (R Z5667 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z7129 u28 28) u92 92),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,(R u121 Z2949 121)⟩,⟨⟨Z541,Z4778,Z541,Z541⟩,⟨Z1339,(R Z5868 u127 127),Z1339,Z1339⟩,⟨Z2259,(R (R Z7526 u28 28) u92 92),Z2259,Z2259⟩,Z3327⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5018 u42 42) u78 78) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,Z6378,Z1646,Z1646⟩,⟨(R u57 Z2522 57),Z7819,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z794,Z5218,Z794,Z794⟩,⟨(R u65 Z1703 65),Z6514,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2596⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5464 u42 42) u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1861 116),(R (R Z6922 u28 28) u92 92),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2826⟩,⟨⟨(R u1 Z396 1),(R (R Z4473 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1191,(R (R (R Z5760 u42 42) u106 106) u127 127),Z1191,Z1191⟩,⟨(R u102 Z2068 102),(R (R Z7248 u28 28) u92 92),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u57 Z3030 57)⟩,⟨⟨Z576,(R (R Z4866 u42 42) u106 106),Z576,Z576⟩,⟨(R u93 Z1476 93),Z6050,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2295,(R (R Z7633 u28 28) u92 92),Z2295,Z2295⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z825 1),(R (R Z5272 u42 42) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1768,Z6610,Z1768,Z1768⟩,(R u116 Z2647 116)⟩,⟨⟨(R u7 Z304 7),(R Z3898 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,(R Z5487 u127 127),Z1077,Z1077⟩,⟨Z1923,(R (R Z6994 u28 28) u92 92),Z1923,Z1923⟩,(R Z2872 u127 127)⟩,⟨⟨Z457,(R (R Z4564 u42 42) u106 106),Z457,Z457⟩,⟨(R u84 Z1225 84),(R (R Z5776 u42 42) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z7303,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z621,(R Z4932 u78 78),Z621,Z621⟩,⟨(R u126 Z1541 126),Z6146,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u111 Z2434 111),Z7712,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R (R Z5342 u42 42) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1815,Z6760,Z1815,Z1815⟩,(R u116 (R u84 Z2710 84) 116)⟩,⟨⟨(R u71 Z328 71),(R Z4064 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,(R (R Z5614 u42 42) u106 106),Z1116,Z1116⟩,⟨Z1977,Z7064,Z1977,Z1977⟩,(R u116 Z2916 116)⟩,⟨⟨Z515,Z4654,Z515,Z515⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5816 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u111 Z2228 111),Z7419,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u126 Z3303 126)⟩,⟨⟨Z705,(R (R (R Z4981 u42 42) u78 78) u106 106),Z705,Z705⟩,⟨(R u93 Z1590 93),(R (R Z6310 u28 28) u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u111 Z2488 111),(R (R Z7753 u28 28) u92 92),(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),Z5384,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1843 u52 52),(R (R Z6847 u28 28) u92 92),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u7 Z344 7),(R (R Z4330 u42 42) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5671 u42 42) u106 106) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R Z7133 u28 28) u92 92),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,(R u121 Z2955 121)⟩,⟨⟨Z546,Z4807,Z546,Z546⟩,⟨Z1358,Z5954,Z1358,Z1358⟩,⟨(R Z2264 u42 42),Z7548,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3337⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5023 u78 78),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R Z1655 u92 92),Z6406,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u121 Z2541 121),Z7829,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,Z5243,Z804,Z804⟩,⟨Z1715,(R (R Z6538 u28 28) u92 92),Z1715,Z1715⟩,Z2613⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R Z5468 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1866,(R (R Z6936 u28 28) u92 92),Z1866,Z1866⟩,Z2833⟩,⟨⟨(R u65 Z421 65),Z4494,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R (R Z5764 u42 42) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2072 102),(R (R Z7252 u28 28) u92 92),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z3034 57)⟩,⟨⟨Z583,(R Z4875 u127 127),Z583,Z583⟩,⟨(R u93 Z1485 93),Z6078,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u111 Z2332 111),(R (R Z7647 u28 28) u92 92),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3390⟩⟩,⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨(R u65 Z849 65),(R (R (R Z5276 u42 42) u106 106) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6634,Z1787,Z1787⟩,Z2665⟩,⟨⟨(R u7 Z315 7),(R (R Z4010 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1097 u30 30),Z5501,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u102 Z1956 102),Z7002,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z2876 u127 127)⟩,⟨⟨Z469,(R (R Z4571 u42 42) u106 106),Z469,Z469⟩,⟨Z1235,(R (R Z5780 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2204,Z7336,Z2204,Z2204⟩,(R u126 Z3200 126)⟩,⟨⟨(R u93 Z641 93),(R Z4944 u78 78),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1559,Z6178,Z1559,Z1559⟩,⟨(R u111 Z2449 111),(R (R Z7734 u28 28) u92 92),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3775,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z5356,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,Z6799,Z1819,Z1819⟩,Z2719⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4083 u42 42) u78 78) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1123,Z5639,Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z7077,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u116 Z2923 116)⟩,⟨⟨Z522,Z4679,Z522,Z522⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5844,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2239,(R (R Z7448 u28 28) u92 92),Z2239,Z2239⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z4997 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z6330,Z1614,Z1614⟩,⟨Z2499,(R (R Z7759 u28 28) u92 92),Z2499,Z2499⟩,Z3506⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),Z5415,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1848,Z6864,Z1848,Z1848⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z364 71),Z4359,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1149 7),(R Z5701 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,Z7154,Z2047,Z2047⟩,(R u121 Z2962 121)⟩,⟨⟨Z551,(R (R Z4828 u42 42) u106 106),Z551,Z551⟩,⟨Z1378,Z5982,Z1378,Z1378⟩,⟨Z2275,(R (R Z7578 u28 28) u92 92),Z2275,Z2275⟩,Z3352⟩,⟨⟨Z764,(R Z5044 u78 78),Z764,Z764⟩,⟨Z1659,Z6422,Z1659,Z1659⟩,(R u121 Z2548 121),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z775,(R (R Z5198 u42 42) u106 106),Z775,Z775⟩,⟨(R u65 Z1689 65),Z6474,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2570⟩,⟨⟨(R u84 Z179 84),Z3832,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z969,Z5437,Z969,Z969⟩,⟨Z1853,Z6880,Z1853,Z1853⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z369 71),Z4423,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R (R Z5753 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z7189,Z2055,Z2055⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z561,(R (R Z4859 u42 42) u106 106),Z561,Z561⟩,⟨(R Z1388 u92 92),Z6002,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2287,(R (R Z7591 u28 28) u92 92),Z2287,Z2287⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z5253,Z809,Z809⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z6566 u28 28) u92 92),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,(R Z2637 u52 52)⟩,⟨⟨Z268,Z3880,Z268,Z268⟩,⟨Z1056,Z5475,Z1056,Z1056⟩,⟨(R u102 Z1899 102),(R (R Z6961 u28 28) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2840⟩,⟨⟨(R u65 Z430 65),(R Z4511 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1215 84),(R (R Z5769 u42 42) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2097 57),Z7273,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z594,(R Z4922 u78 78),Z594,Z594⟩,⟨(R (R u93 Z1497 93) u125 125),Z6114,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z7689 u28 28) u92 92),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z5310,Z864,Z864⟩,⟨Z1794,Z6670,Z1794,Z1794⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨(R u71 Z320 71),Z4030,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,(R Z5597 u127 127),Z1103,Z1103⟩,⟨(R u102 Z1966 102),(R (R Z7043 u28 28) u92 92),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R Z490 u106 106),(R (R Z4583 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1265 121),(R (R (R Z5785 u42 42) u106 106) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2219,(R (R Z7358 u28 28) u92 92),Z2219,Z2219⟩,(R u126 Z3208 126)⟩,⟨⟨Z657,(R (R (R Z4956 u42 42) u78 78) u106 106),Z657,Z657⟩,⟨(R Z1577 u29 29),Z6214,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2454,(R (R Z7741 u28 28) u92 92),Z2454,Z2454⟩,Z3472⟩⟩,⟨⟨⟨Z87,Z3783,Z87,Z87⟩,⟨(R u84 Z906 84),(R (R Z5375 u42 42) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1827,(R (R Z6829 u28 28) u92 92),Z1827,Z1827⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z337 7),Z4239,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1128,(R (R Z5664 u42 42) u106 106),Z1128,Z1128⟩,⟨(R u111 (R u71 Z2012 71) 111),(R (R Z7108 u28 28) u92 92),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,(R u57 Z2946 57)⟩,⟨⟨Z535,(R (R (R Z4741 u42 42) u78 78) u106 106),Z535,Z535⟩,⟨(R Z1336 u92 92),Z5864,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2250,Z7515,Z2250,Z2250⟩,Z3323⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5015 u42 42) u78 78) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1635,Z6366,Z1635,Z1635⟩,⟨(R u57 Z2512 57),Z7798,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z783,Z5214,Z783,Z783⟩,⟨(R u65 Z1698 65),Z6502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u84 Z187 84),Z3840,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5450,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1858 116),Z6897,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u1 Z389 1),Z4434,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5757 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,(R (R Z7228 u28 28) u92 92),Z2061,Z2061⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z571 u28 28),(R (R Z4863 u42 42) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1392 u92 92),Z6026,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2292 u106 106),Z7612,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R (R Z5269 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1751 102),Z6582,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u116 Z2644 116)⟩,⟨⟨(R u102 Z289 102),Z3884,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1067 93),(R Z5480 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z1905 102),(R (R Z6982 u28 28) u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2855⟩,⟨⟨Z443,(R (R Z4556 u42 42) u106 106),Z443,Z443⟩,⟨Z1222,(R (R (R Z5773 u42 42) u106 106) u127 127),Z1222,Z1222⟩,⟨(R u121 Z2123 121),(R (R Z7297 u28 28) u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R Z598 u92 92),(R Z4928 u78 78),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6134,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u111 Z2429 111),(R (R Z7696 u28 28) u92 92),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3703,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),Z5321,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1808,(R (R Z6738 u28 28) u92 92),Z1808,Z1808⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨(R u71 Z325 71),(R Z4059 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1110,(R (R Z5611 u42 42) u106 106),Z1110,Z1110⟩,⟨(R (R u102 Z1974 102) u110 110),Z7060,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R u116 Z2911 116)⟩,⟨⟨Z503,(R (R (R Z4588 u42 42) u106 106) u127 127),Z503,Z503⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5809,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2224,Z7378,Z2224,Z2224⟩,(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u46 Z667 46),(R Z4963 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u93 Z1582 93),Z6294,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u111 Z2485 111),(R (R Z7748 u28 28) u92 92),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3789,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R (R Z5379 u42 42) u106 106),Z917,Z917⟩,⟨Z1836,(R (R Z6842 u28 28) u92 92),Z1836,Z1836⟩,Z2758⟩,⟨⟨(R u7 Z341 7),(R Z4312 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1137 7),(R (R Z5668 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R (R Z7130 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2951 121)⟩,⟨⟨Z543,Z4781,Z543,Z543⟩,⟨(R Z1340 u92 92),Z5869,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2260,(R (R Z7527 u28 28) u92 92),Z2260,Z2260⟩,Z3328⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R Z5019 u42 42) u78 78) u106 106),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1652,Z6382,Z1652,Z1652⟩,⟨(R u57 Z2524 57),Z7822,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z801,(R Z5221 u127 127),Z801,Z801⟩,⟨(R u65 Z1704 65),Z6518,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2598 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5465 u42 42) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1862,Z6924,Z1862,Z1862⟩,Z2827⟩,⟨⟨(R u1 Z398 1),(R (R Z4474 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R (R Z5761 u42 42) u106 106),Z1197,Z1197⟩,⟨(R u102 Z2069 102),(R (R Z7249 u28 28) u92 92),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u57 Z3031 57)⟩,⟨⟨Z577,(R (R (R Z4867 u42 42) u106 106) u127 127),Z577,Z577⟩,⟨(R u93 Z1478 93),(R (R Z6062 u28 28) u92 92),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u46 Z2300 46),Z7636,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z5273 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z6614,Z1771,Z1771⟩,(R u116 Z2649 116)⟩,⟨⟨(R u7 Z306 7),(R Z3974 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5491,Z1079,Z1079⟩,⟨(R u102 Z1951 102),(R (R Z6996 u28 28) u92 92),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R Z2873 u127 127)⟩,⟨⟨(R Z462 u42 42),(R (R Z4566 u42 42) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u84 Z1226 84),(R (R Z5777 u42 42) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2131 u106 106),Z7313,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u116 Z3105 116)⟩,⟨⟨(R Z625 u29 29),(R (R Z4936 u78 78) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 Z1544 126),Z6150,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u111 Z2438 111),Z7713,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3729,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z5350,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1816,(R (R Z6769 u28 28) u92 92),Z1816,Z1816⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨(R u71 Z329 71),(R Z4071 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1118,(R (R Z5615 u42 42) u106 106),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R (R Z7072 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u116 Z2917 116)⟩,⟨⟨Z517,Z4662,Z517,Z517⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5818,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u111 Z2232 111),(R (R Z7434 u28 28) u92 92),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z707 7),(R Z4982 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1591 93),Z6318,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u111 Z2489 111),(R (R Z7754 u28 28) u92 92),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),(R Z5389 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1845,Z6856,Z1845,Z1845⟩,(R Z2767 u125 125)⟩,⟨⟨(R u71 Z361 71),(R (R Z4331 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z5688,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,(R (R Z7136 u28 28) u92 92),Z2030,Z2030⟩,(R u121 Z2956 121)⟩,⟨⟨Z547,Z4808,Z547,Z547⟩,⟨(R Z1363 u28 28),Z5970,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2266 u42 42),Z7551,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3339⟩,⟨⟨Z758,(R Z5031 u78 78),Z758,Z758⟩,⟨Z1656,(R (R Z6410 u28 28) u92 92),Z1656,Z1656⟩,⟨(R u121 Z2542 121),Z7845,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z805 u78 78),Z5244,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6542 u28 28) u92 92),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2625⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z5469 u42 42) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1871,Z6938,Z1871,Z1871⟩,Z2836⟩,⟨⟨(R u65 Z422 65),Z4498,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),(R (R Z5765 u42 42) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2074,(R (R Z7253 u28 28) u92 92),Z2074,Z2074⟩,(R u121 Z3046 121)⟩,⟨⟨Z585,Z4885,Z585,Z585⟩,⟨(R u93 Z1487 93),Z6082,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u111 Z2334 111),(R (R Z7648 u28 28) u92 92),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z5284 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6638,Z1788,Z1788⟩,(R u116 Z2693 116)⟩,⟨⟨(R u7 Z316 7),(R (R Z4011 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5502 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),Z7009,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2877 u127 127)⟩,⟨⟨Z480,(R (R Z4575 u42 42) u106 106),Z480,Z480⟩,⟨(R u57 Z1239 57),(R (R Z5781 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u47 47),(R (R Z7354 u28 28) u92 92),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u93 Z644 93),(R Z4945 u78 78),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1560,Z6190,Z1560,Z1560⟩,⟨(R (R u111 Z2450 111) u127 127),(R (R Z7735 u28 28) u92 92),(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3776,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z902 84),Z5358,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,Z6801,Z1820,Z1820⟩,Z2735⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4084 u42 42) u78 78) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1124,Z5640,Z1124,Z1124⟩,⟨(R u7 Z1993 7),Z7078,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2928⟩,⟨⟨Z523,Z4683,Z523,Z523⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5846 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2242,(R (R Z7449 u28 28) u92 92),Z2242,Z2242⟩,Z3317⟩,⟨⟨(R u7 Z719 7),(R Z4998 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6346,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2500,(R (R Z7762 u28 28) u92 92),Z2500,Z2500⟩,Z3517⟩⟩,⟨⟨⟨Z163,Z3827,Z163,Z163⟩,⟨(R u84 Z947 84),(R Z5416 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1849,Z6865,Z1849,Z1849⟩,(R u126 Z2800 126)⟩,⟨⟨(R u71 Z365 71),(R Z4366 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1158 71),Z5702,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,Z7163,Z2048,Z2048⟩,(R u121 Z2963 121)⟩,⟨⟨Z553,Z4834,Z553,Z553⟩,⟨Z1379,Z5986,Z1379,Z1379⟩,⟨Z2277,Z7581,Z2277,Z2277⟩,Z3353⟩,⟨⟨Z768,(R Z5047 u78 78),Z768,Z768⟩,⟨(R u1 Z1663 1),Z6426,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2550 121),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,(R Z5207 u127 127),Z777,Z777⟩,⟨(R u65 Z1692 65),Z6478,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨⟨(R u84 Z181 84),Z3833,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),Z5439,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1854 116),(R (R Z6891 u28 28) u92 92),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u126 (R u102 Z2812 102) 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z4430 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R (R Z5754 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2057 102),(R (R Z7192 u28 28) u92 92),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3018⟩,⟨⟨Z564,(R (R Z4860 u42 42) u106 106),Z564,Z564⟩,⟨(R Z1389 u92 92),Z6006,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2289 u106 106),(R (R Z7592 u28 28) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z810 u78 78),Z5254,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u102 Z1739 102),Z6570,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R Z2638 u52 52)⟩,⟨⟨(R Z269 u38 38),Z3881,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u93 Z1058 93),Z5476,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1900 102),Z6964,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2848⟩,⟨⟨(R u65 Z431 65),(R (R Z4553 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),(R (R Z5770 u42 42) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2099 57),Z7274,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z595 u92 92),(R Z4924 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6118,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z7690 u28 28) u92 92),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z873,Z5315,Z873,Z873⟩,⟨Z1796,Z6674,Z1796,Z1796⟩,(R u116 (R u84 Z2701 84) 116)⟩,⟨⟨(R u71 Z321 71),Z4039,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R (R Z5608 u42 42) u106 106),Z1105,Z1105⟩,⟨(R u102 Z1969 102),Z7048,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4585 u42 42) u106 106) u127 127),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5786 u42 42) u106 106),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u111 Z2220 111),(R (R Z7361 u28 28) u92 92),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u46 Z659 46),(R Z4958 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1579 u29 29),Z6218,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u46 Z2467 46),(R (R Z7743 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3475⟩⟩,⟨⟨⟨Z88,Z3784,Z88,Z88⟩,⟨Z908,(R (R Z5376 u42 42) u106 106),Z908,Z908⟩,⟨Z1829,(R (R Z6839 u28 28) u92 92),Z1829,Z1829⟩,Z2749⟩,⟨⟨(R u7 Z338 7),(R (R Z4274 u42 42) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1129,(R (R Z5665 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u71 Z2013 71),Z7113,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z538,(R Z4747 u78 78),Z538,Z538⟩,⟨(R Z1337 u92 92),(R Z5865 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2251,(R (R Z7523 u28 28) u92 92),Z2251,Z2251⟩,Z3325⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z5016 u42 42) u78 78) u106 106),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1640,Z6370,Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z7799,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z790,Z5215,Z790,Z790⟩,⟨(R u65 Z1700 65),Z6506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨⟨Z189,Z3854,Z189,Z189⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5452,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1859,(R (R Z6907 u28 28) u92 92),Z1859,Z1859⟩,(R u126 (R u102 Z2818 102) 126)⟩,⟨⟨(R u1 Z392 1),Z4441,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5758 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2064,(R (R Z7238 u28 28) u92 92),Z2064,Z2064⟩,(R u57 Z3022 57)⟩,⟨⟨Z573,(R (R Z4864 u42 42) u106 106),Z573,Z573⟩,⟨Z1393,Z6034,Z1393,Z1393⟩,⟨Z2293,Z7613,Z2293,Z2293⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z821 1),(R (R Z5270 u42 42) u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u102 Z1757 102),Z6602,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u116 Z2645 116)⟩,⟨⟨(R u102 Z292 102),Z3886,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1072,Z5482,Z1072,Z1072⟩,⟨Z1911,Z6985,Z1911,Z1911⟩,Z2863⟩,⟨⟨Z446,(R (R Z4560 u42 42) u106 106),Z446,Z446⟩,⟨Z1223,(R (R Z5774 u42 42) u106 106),Z1223,Z1223⟩,⟨(R u121 Z2125 121),Z7299,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z599,(R Z4929 u78 78),Z599,Z599⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6138,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u111 Z2431 111),Z7698,(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R Z5326 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1813,Z6749,Z1813,Z1813⟩,(R u116 (R u84 Z2707 84) 116)⟩,⟨⟨(R u71 Z326 71),(R Z4060 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1112,(R (R Z5612 u42 42) u106 106),Z1112,Z1112⟩,⟨(R (R u102 Z1975 102) u110 110),Z7061,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,Z2912⟩,⟨⟨Z512,(R Z4618 u127 127),Z512,Z512⟩,⟨(R u121 Z1276 121),(R Z5810 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,(R (R Z7413 u28 28) u92 92),Z2225,Z2225⟩,(R u126 Z3301 126)⟩,⟨⟨(R u46 Z670 46),(R (R Z4965 u78 78) u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1584,Z6298,Z1584,Z1584⟩,⟨(R u111 Z2486 111),(R (R Z7749 u28 28) u92 92),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,(R (R Z5380 u42 42) u106 106),Z932,Z932⟩,⟨(R Z1839 u52 52),(R (R Z6843 u28 28) u92 92),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2761⟩,⟨⟨(R u7 Z342 7),Z4320,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R (R Z5669 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z7131 u28 28) u92 92),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,(R u121 Z2952 121)⟩,⟨⟨Z544,(R (R Z4789 u42 42) u106 106),Z544,Z544⟩,⟨Z1341,(R Z5871 u127 127),Z1341,Z1341⟩,⟨Z2261,(R (R Z7530 u28 28) u92 92),Z2261,Z2261⟩,Z3333⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5020 u42 42) u78 78) u106 106) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1653 u92 92),Z6386,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u121 Z2535 121),Z7823,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,Z5235,Z802,Z802⟩,⟨Z1706,Z6530,Z1706,Z1706⟩,(R u116 Z2602 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5466 u42 42) u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1863 116),Z6925,(R u116 Z1863 116),(R u116 Z1863 116)⟩,Z2830⟩,⟨⟨(R u65 Z415 65),Z4478,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1202,(R (R Z5762 u42 42) u106 106),Z1202,Z1202⟩,⟨(R u102 Z2070 102),(R (R Z7250 u28 28) u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u57 Z3032 57)⟩,⟨⟨Z579,Z4870,Z579,Z579⟩,⟨(R u93 Z1481 93),Z6070,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u46 Z2304 46),(R (R Z7644 u28 28) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R (R Z5274 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z6626,Z1773,Z1773⟩,Z2651⟩,⟨⟨(R u7 Z308 7),Z3997,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,(R Z5493 u127 127),Z1082,Z1082⟩,⟨(R u102 Z1953 102),(R (R Z6997 u28 28) u92 92),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2874⟩,⟨⟨(R Z464 u42 42),(R (R Z4567 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u84 Z1227 84),(R (R (R Z5778 u42 42) u106 106) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2189,(R (R Z7322 u28 28) u92 92),Z2189,Z2189⟩,(R u116 Z3114 116)⟩,⟨⟨(R u93 Z637 93),(R Z4940 u78 78),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1553,Z6154,Z1553,Z1553⟩,⟨(R u111 Z2440 111),Z7729,(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R Z5351 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1817,(R (R Z6783 u28 28) u92 92),Z1817,Z1817⟩,(R u116 (R u84 Z2712 84) 116)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4081 u42 42) u78 78) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1119,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1119,Z1119⟩,⟨(R u7 Z1984 7),Z7074,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u116 Z2921 116)⟩,⟨⟨Z518,Z4666,Z518,Z518⟩,⟨Z1288,Z5819,Z1288,Z1288⟩,⟨(R u111 Z2233 111),(R (R Z7445 u28 28) u92 92),(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z710 7),(R Z4987 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),Z6322,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u111 Z2490 111),(R (R Z7755 u28 28) u92 92),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),Z5390,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1846,Z6858,Z1846,Z1846⟩,(R Z2769 u125 125)⟩,⟨⟨(R u71 Z362 71),Z4334,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),Z5698,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2035,Z7147,Z2035,Z2035⟩,(R u121 Z2957 121)⟩,⟨⟨Z548,Z4809,Z548,Z548⟩,⟨(R Z1364 u28 28),Z5974,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2273,Z7557,Z2273,Z2273⟩,Z3341⟩,⟨⟨Z759,(R Z5037 u78 78),Z759,Z759⟩,⟨(R Z1657 u92 92),Z6414,(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R u121 Z2544 121),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z806 u78 78),(R Z5246 u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1735 u38 38),(R (R Z6546 u28 28) u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2632⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R (R Z5470 u42 42) u106 106),Z1046,Z1046⟩,⟨(R Z1893 u38 38),Z6939,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2837⟩,⟨⟨(R u65 Z424 65),Z4502,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),(R (R Z5766 u42 42) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2076,(R (R Z7256 u28 28) u92 92),Z2076,Z2076⟩,(R u121 Z3047 121)⟩,⟨⟨Z587,Z4891,Z587,Z587⟩,⟨(R u93 Z1490 93),Z6086,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u111 Z2336 111),(R (R Z7651 u28 28) u92 92),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z5299,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z6650,Z1789,Z1789⟩,(R u116 Z2695 116)⟩,⟨⟨(R u7 Z317 7),(R (R Z4012 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5505 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1960 102),Z7017,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2878⟩,⟨⟨(R Z487 u78 78),(R (R Z4578 u42 42) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1244 57),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2212 u47 47),(R (R Z7355 u28 28) u92 92),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z647 u78 78),(R Z4949 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1562,(R (R Z6194 u28 28) u92 92),Z1562,Z1562⟩,⟨(R (R u111 Z2451 111) u127 127),(R (R Z7736 u28 28) u92 92),(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3778,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z903 84),(R Z5362 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z6802,Z1822,Z1822⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z334,(R Z4099 u78 78),Z334,Z334⟩,⟨Z1125,Z5641,Z1125,Z1125⟩,⟨(R u7 Z1996 7),Z7090,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z525,(R Z4691 u127 127),Z525,Z525⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5851 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2247,(R (R Z7452 u28 28) u92 92),Z2247,Z2247⟩,Z3318⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5012 u42 42) u78 78) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6350,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u110 110),(R (R Z7765 u28 28) u92 92),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3519⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z948 84),Z5431,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1850 116),Z6868,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u71 Z366 71),(R Z4367 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),(R Z5704 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u38 38),Z7169,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z555,(R (R Z4839 u42 42) u106 106),Z555,Z555⟩,⟨Z1381,(R (R Z5990 u28 28) u92 92),Z1381,Z1381⟩,⟨Z2278,(R (R Z7588 u28 28) u92 92),Z2278,Z2278⟩,Z3355⟩,⟨⟨Z770,(R Z5048 u78 78),Z770,Z770⟩,⟨(R u1 Z1666 1),Z6434,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2551 121),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z779,Z5209,Z779,Z779⟩,⟨(R u65 Z1694 65),(R (R Z6494 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨⟨(R u84 Z184 84),Z3835,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z999 84),(R (R Z5444 u42 42) u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 Z1856 116),Z6894,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u126 Z2813 126)⟩,⟨⟨Z386,(R (R Z4431 u42 42) u106 106),Z386,Z386⟩,⟨(R u71 Z1171 71),(R (R Z5755 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2058 102),Z7198,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z569 u28 28),(R (R Z4861 u42 42) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1390 u92 92),Z6010,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2290 u106 106),(R (R Z7593 u28 28) u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3645,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z5257 u127 127),Z811,Z811⟩,⟨(R u102 Z1744 102),Z6574,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u116 Z2640 116)⟩,⟨⟨(R Z270 u38 38),Z3882,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1060 93),Z5478,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1902 102),(R (R Z6972 u28 28) u92 92),(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2850⟩,⟨⟨Z436,(R (R Z4554 u42 42) u106 106),Z436,Z436⟩,⟨(R u84 Z1220 84),(R (R Z5771 u42 42) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2105 u42 42),Z7283,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R Z3069 u127 127)⟩,⟨⟨(R Z596 u92 92),(R Z4925 u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6126,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z7692 u28 28) u92 92),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,(R (R Z5317 u42 42) u106 106),Z882,Z882⟩,⟨Z1799,Z6698,Z1799,Z1799⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨(R u71 Z322 71),Z4042,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1107,(R (R Z5609 u42 42) u106 106),Z1107,Z1107⟩,⟨(R (R u102 Z1971 102) u110 110),Z7049,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u116 Z2909 116)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4586 u42 42) u106 106) u127 127),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),(R (R (R Z5787 u42 42) u106 106) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2221 111),Z7370,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨Z663,(R Z4961 u78 78),Z663,Z663⟩,⟨(R u93 Z1580 93),(R (R Z6254 u28 28) u92 92),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u46 Z2469 46),(R (R Z7744 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R (R Z5377 u42 42) u106 106),Z909,Z909⟩,⟨Z1831,(R (R Z6840 u28 28) u92 92),Z1831,Z1831⟩,Z2752⟩,⟨⟨(R u7 Z339 7),(R (R Z4275 u42 42) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R (R Z5666 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R (R Z7118 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z540,(R (R Z4774 u42 42) u106 106),Z540,Z540⟩,⟨(R Z1338 u92 92),Z5866,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2252,(R (R Z7524 u28 28) u92 92),Z2252,Z2252⟩,Z3326⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5017 u42 42) u78 78) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1642,Z6374,Z1642,Z1642⟩,⟨(R u57 Z2521 57),Z7808,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z791,Z5216,Z791,Z791⟩,⟨(R u65 Z1701 65),Z6510,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2589 116)⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R u84 Z1008 84),(R Z5453 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1860 116),Z6910,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2825⟩,⟨⟨(R u1 Z395 1),Z4442,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,(R (R Z5759 u42 42) u106 106),Z1182,Z1182⟩,⟨(R u102 Z2067 102),Z7241,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u57 Z3029 57)⟩,⟨⟨Z574,(R (R Z4865 u42 42) u106 106),Z574,Z574⟩,⟨(R u93 Z1475 93),Z6046,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2294 u106 106),Z7617,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z823 1),(R (R Z5271 u42 42) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u106 106),Z6606,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u116 Z2646 116)⟩,⟨⟨(R Z294 u78 78),Z3895,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1076,Z5485,Z1076,Z1076⟩,⟨Z1914,(R (R Z6993 u28 28) u92 92),Z1914,Z1914⟩,Z2864⟩,⟨⟨Z452,(R (R Z4562 u42 42) u106 106),Z452,Z452⟩,⟨Z1224,(R (R Z5775 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z7300,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z620 u29 29),(R Z4930 u78 78),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1539 126),Z6142,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u111 Z2432 111),Z7705,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z888 u20 20),Z5340,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1814,(R (R Z6754 u28 28) u92 92),Z1814,Z1814⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨(R u71 Z327 71),(R Z4063 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,(R (R Z5613 u42 42) u106 106),Z1114,Z1114⟩,⟨(R (R u102 Z1976 102) u110 110),Z7063,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z2914⟩,⟨⟨Z514,Z4627,Z514,Z514⟩,⟨(R u121 Z1277 121),(R Z5815 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2226 111),Z7418,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z673 u30 30),(R Z4979 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1585,Z6306,Z1585,Z1585⟩,⟨(R u111 Z2487 111),(R (R Z7750 u28 28) u92 92),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R (R (R Z5381 u42 42) u106 106) u127 127),Z935,Z935⟩,⟨(R Z1842 u52 52),(R (R Z6844 u28 28) u92 92),(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z2764⟩,⟨⟨(R u7 Z343 7),Z4322,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),(R (R Z5670 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R (R Z7132 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z545,(R (R Z4803 u42 42) u106 106),Z545,Z545⟩,⟨Z1353,(R Z5872 u127 127),Z1353,Z1353⟩,⟨Z2262,Z7547,Z2262,Z2262⟩,Z3335⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5021 u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1654 u92 92),Z6398,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u121 Z2538 121),Z7826,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3632,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z803,(R (R Z5237 u42 42) u106 106),Z803,Z803⟩,⟨Z1712,(R (R Z6534 u28 28) u92 92),Z1712,Z1712⟩,Z2611⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5467 u42 42) u106 106),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u116 Z1864 116),Z6928,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2832⟩,⟨⟨(R u65 Z418 65),Z4490,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R (R Z5763 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2071 102),(R (R Z7251 u28 28) u92 92),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u57 Z3033 57)⟩,⟨⟨Z581,Z4872,Z581,Z581⟩,⟨(R u93 Z1484 93),Z6074,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2313,(R (R Z7645 u28 28) u92 92),Z2313,Z2313⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R (R Z5275 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,Z6630,Z1782,Z1782⟩,Z2656⟩,⟨⟨(R u7 Z314 7),Z4002,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5498 u127 127),Z1088,Z1088⟩,⟨(R u102 Z1954 102),(R (R Z7000 u28 28) u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R Z2875 u127 127)⟩,⟨⟨(R Z465 u42 42),(R (R Z4570 u42 42) u106 106),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1232,(R (R Z5779 u42 42) u106 106),Z1232,Z1232⟩,⟨Z2198,Z7325,Z2198,Z2198⟩,(R Z3120 u92 92)⟩,⟨⟨Z638,(R (R (R Z4942 u42 42) u78 78) u106 106),Z638,Z638⟩,⟨Z1558,Z6166,Z1558,Z1558⟩,⟨(R (R u111 Z2448 111) u127 127),(R (R Z7733 u28 28) u92 92),(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,(R (R Z5353 u42 42) u106 106),Z895,Z895⟩,⟨Z1818,(R (R Z6796 u28 28) u92 92),Z1818,Z1818⟩,(R u116 Z2713 116)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4082 u42 42) u78 78) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1121,Z5634,Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z7075,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u116 Z2922 116)⟩,⟨⟨Z519,(R Z4670 u127 127),Z519,Z519⟩,⟨Z1296,Z5820,Z1296,Z1296⟩,⟨(R u111 Z2234 111),(R (R Z7446 u28 28) u92 92),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4992 u42 42) u78 78) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,Z6326,Z1606,Z1606⟩,⟨Z2498,(R (R Z7758 u28 28) u92 92),Z2498,Z2498⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨Z943,(R Z5396 u127 127),Z943,Z943⟩,⟨(R u116 Z1847 116),Z6859,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z2770 u125 125)⟩,⟨⟨(R u71 Z363 71),Z4342,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),Z5699,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2036,Z7148,Z2036,Z2036⟩,(R u121 Z2961 121)⟩,⟨⟨Z550,(R Z4812 u127 127),Z550,Z550⟩,⟨(R Z1365 u28 28),Z5978,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2274,(R (R Z7568 u28 28) u92 92),Z2274,Z2274⟩,Z3351⟩,⟨⟨Z761,(R Z5038 u78 78),Z761,Z761⟩,⟨(R Z1658 u92 92),Z6418,(R Z1658 u92 92),(R Z1658 u92 92)⟩,(R u121 Z2547 121),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z807 u78 78),(R (R Z5248 u42 42) u106 106),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1736 u42 42),(R (R Z6550 u28 28) u92 92),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2634 u52 52)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5471 u42 42) u106 106),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1894 u38 38),Z6942,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2838⟩,⟨⟨(R u65 Z427 65),(R Z4509 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R (R (R Z5767 u42 42) u106 106) u127 127),Z1212,Z1212⟩,⟨Z2081,Z7258,Z2081,Z2081⟩,(R u121 Z3048 121)⟩,⟨⟨Z590,Z4894,Z590,Z590⟩,⟨(R (R u93 Z1495 93) u125 125),Z6098,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2339,Z7667,Z2339,Z2339⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),Z5304,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,Z6654,Z1790,Z1790⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨(R u71 Z318 71),Z4014,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5588 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1962 102),Z7018,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2888⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4579 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1245 57),(R (R Z5783 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2215 u47 47),(R (R Z7356 u28 28) u92 92),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u126 Z3204 126)⟩,⟨⟨Z653,(R (R Z4951 u78 78) u127 127),Z653,Z653⟩,⟨Z1563,Z6202,Z1563,Z1563⟩,⟨(R (R u111 Z2452 111) u127 127),(R (R Z7737 u28 28) u92 92),(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3780,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),(R (R Z5373 u42 42) u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1823,(R (R Z6808 u28 28) u92 92),Z1823,Z1823⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z335 7),(R Z4111 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1126,(R Z5642 u127 127),Z1126,Z1126⟩,⟨(R u71 Z2007 71),(R (R Z7097 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2941 57)⟩,⟨⟨Z526,Z4711,Z526,Z526⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5855,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2248,(R (R Z7491 u28 28) u92 92),Z2248,Z2248⟩,Z3319⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5013 u42 42) u78 78) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6358,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,Z7776,Z2507,Z2507⟩,Z3521⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3829,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z952 84),(R (R Z5433 u42 42) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1851,Z6874,Z1851,Z1851⟩,(R u126 (R u102 Z2806 102) 126)⟩,⟨⟨(R u71 Z367 71),(R Z4368 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z5706 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u38 38),Z7175,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z557,Z4845,Z557,Z557⟩,⟨Z1384,Z5994,Z1384,Z1384⟩,⟨Z2285,(R (R Z7589 u28 28) u92 92),Z2285,Z2285⟩,Z3357⟩,⟨⟨Z771,(R (R Z5055 u78 78) u127 127),Z771,Z771⟩,⟨(R u1 Z1668 1),Z6446,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2556,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32893 ok32893)
