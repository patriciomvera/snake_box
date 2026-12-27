import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s22001 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954848888547180572) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 1035940071595622476) (lf 56628540137507) (lf 56628540137507)) (node (lf 66526426865737) (lf 104463671476246) (lf 66526426865737) (lf 66526426865737)) (lf 3211559)) (node (node (lf 1269899) (lf 1144008871808401452) (lf 1269899) (lf 1269899)) (node (lf 62126769446957) (lf 1130512367516958732) (lf 62126769446957) (lf 62126769446957)) (node (lf 7181475939) (lf 118760007204926) (lf 7181475939) (lf 7181475939)) (lf 3457393)) (node (node (lf 83418980732527781374738436) (lf 126450682822714) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13624729795) (lf 1130534359360454692) (lf 13624729795) (lf 13624729795)) (lf 16175177933) (lf 9060679734)) (node (node (lf 4228112411) (lf 1080976068271767616) (lf 4228112411) (lf 4228112411)) (node (lf 1062970472097464516) (lf 87970057289736) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2023655) (lf 4832313368))) (node (node (node (lf 1335431) (lf 8855446047466539712540) (lf 1335431) (lf 1335431)) (node (lf 1450149) (lf 8855473103149164445786) (lf 1450149) (lf 1450149)) (node (lf 9224371956933029675162) (lf 108862389141536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244351)) (node (node (lf 6346382602072256233604) (lf 125351036928054) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 1130488178931875862) (lf 1466515) (lf 1466515)) (node (lf 128108474179749) (lf 127557845188696) (lf 128108474179749) (lf 128108474179749)) (lf 3359103)) (node (node (lf 10671546515) (lf 981896874993221690) (lf 10671546515) (lf 10671546515)) (node (lf 1026937276964839618) (lf 16845717546) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 13503584177088541540430) (lf 125351036977163)) (node (node (lf 1318945) (lf 1026943867054456896) (lf 1318945) (lf 1318945)) (node (lf 14966972615) (lf 111059801817096) (lf 14966972615) (lf 14966972615)) (lf 140203773386943) (lf 125351037042712))) (node (node (node (lf 2483200005) (lf 94562295398444) (lf 2483200005) (lf 2483200005)) (node (lf 95668988559498) (lf 126451891126374) (lf 95668988559498) (lf 95668988559498)) (node (lf 69825498701915) (lf 7969849215037097885734) (lf 69825498701915) (lf 69825498701915)) (lf 3391829)) (node (node (lf 1695879) (lf 139646432968758) (lf 1695879) (lf 1695879)) (node (lf 483373) (lf 1130494776270176282) (lf 483373) (lf 483373)) (lf 135805324288199) (lf 9060220952)) (node (node (lf 85232590957989897477251082) (lf 1144034160575987770) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933166964805) (lf 16845881406) (lf 48933166964805) (lf 48933166964805)) (lf 202317723664432) (lf 1026943869403299936)) (node (node (lf 1008894837821505680) (lf 131949449314368) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1531272257522515988) (lf 7231979437793722482700) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211529) (lf 1080989262411497496))) (node (node (node (lf 581639) (lf 94562832351276) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1130511267736879112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 17114587343) (lf 7969849220534656024624) (lf 17114587343) (lf 17114587343)) (lf 3514795)) (node (node (lf 11879587985) (lf 125351439925302) (lf 11879587985) (lf 11879587985)) (node (lf 139650795946142) (lf 1130511269347491872) (lf 139650795946142) (lf 139650795946142)) (lf 62129454243913) (lf 1080949681804935196)) (node (node (lf 18143888187405) (lf 131949449314362) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979607107) (lf 1130534361910591562) (lf 58829979607107) (lf 58829979607107)) (lf 2056419) (lf 1026906483658555416)) (node (node (lf 1315106069726666786) (lf 123153356161096) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 16577716441) (lf 104463537258516) (lf 16577716441) (lf 16577716441)) (lf 3211543) (lf 85769020948508)))) (node (node (node (node (lf 286731) (lf 85769021030428) (lf 286731) (lf 286731)) (node (lf 10847144912192639614982) (lf 8855446078252865290324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53332287234073) (lf 118757322850326) (lf 53332287234073) (lf 53332287234073)) (lf 3326247)) (node (node (lf 42333143965709) (lf 1008900882584829996) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124835161333661712) (lf 1130534357749841932) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15369789603) (lf 8781695118660283990078) (lf 15369789603) (lf 15369789603)) (lf 3424627)) (node (node (lf 117108525670533) (lf 139646432968762) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 1130511269750145062) (lf 1613893) (lf 1613893)) (lf 15906480301) (lf 112159514787898)) (node (node (lf 6375858207) (lf 1026937269984591936) (lf 6375858207) (lf 6375858207)) (node (lf 8707854107422429315212) (lf 91268592222216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 206716307046488) (lf 8053538840))) (node (node (node (lf 1597579) (lf 1026906485001322524) (lf 1597579) (lf 1597579)) (node (lf 1908913) (lf 9372026973210245202010) (lf 1908913) (lf 1908913)) (node (lf 15101305051) (lf 7231979450987862016036) (lf 15101305051) (lf 15101305051)) (lf 3211591)) (node (node (lf 647179) (lf 8053538870) (lf 647179) (lf 647179)) (node (lf 11946721428) (lf 1130496975025029142) (lf 11946721428) (lf 11946721428)) (lf 1062975421309026468) (lf 9059893259)) (node (node (lf 18143619768329) (lf 1144026463994478650) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670172895966150788) (lf 1130534359763107882) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203773452495) (lf 9329115200)) (node (node (lf 53328528777233) (lf 1035953265466703936) (lf 53328528777233) (lf 53328528777233)) (node (lf 6107603027) (lf 130851011411976) (lf 6107603027) (lf 6107603027)) (lf 1148555359906676926) (lf 8053653528))) (node (node (node (lf 10000343173) (lf 94562295431212) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 131949449314410) (lf 26941055131661) (lf 26941055131661)) (node (lf 12913153249393756454942) (lf 108862791794726) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391835)) (node (node (lf 7600842271574581133446) (lf 126450682888246) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 368669) (lf 1130511268944838682) (lf 368669) (lf 368669)) (lf 131407143297191) (lf 125353386082328)) (node (node (lf 120407060603027) (lf 1035953265466703930) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933166964745) (lf 16845930564) (lf 48933166964745) (lf 48933166964745)) (lf 1085498367919587504) (lf 1144037459715145824)) (node (node (lf 2617548835) (lf 112157300195400) (lf 2617548835) (lf 2617548835)) (node (lf 121510599237829) (lf 82473304375316) (lf 121510599237829) (lf 121510599237829)) (lf 3195149) (lf 131949449314328))) (node (node (node (lf 1630343) (lf 1008900880973955116) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 1130522262853320712) (lf 11879702699) (lf 11879702699)) (node (lf 193520556818520) (lf 118759067680816) (lf 193520556818520) (lf 193520556818520)) (lf 3457381)) (node (node (lf 1812127763) (lf 1080990361923141686) (lf 1812127763) (lf 1812127763)) (node (lf 4362592289) (lf 1130525562998865952) (lf 4362592289) (lf 4362592289)) (lf 66527500738633) (lf 94567328563244)) (node (node (lf 86322065875085) (lf 116553870278720) (lf 86322065875085) (lf 86322065875085)) (node (lf 981897982156300426) (lf 16846274670) (lf 981897982156300426) (lf 981897982156300426)) (lf 1859763) (lf 94562295316504)) (node (node (lf 11611185315) (lf 125352379449416) (lf 11611185315) (lf 11611185315)) (node (lf 14967005383) (lf 108861583835156) (lf 14967005383) (lf 14967005383)) (lf 3326231) (lf 85766739279900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769021095964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368229) (lf 1035944469642133588) (lf 1368229) (lf 1368229)) (node (lf 15034163412) (lf 8560081968405024210970) (lf 15034163412) (lf 15034163412)) (lf 3309867)) (node (node (lf 81000834017446539126980612) (lf 1144008871808679980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 1130494775867523092) (lf 11879686289) (lf 11879686289)) (node (lf 1876069) (lf 127556503011396) (lf 1876069) (lf 1876069)) (lf 3408249)) (node (node (lf 1237015) (lf 123151745351738) (lf 1237015) (lf 1237015)) (node (lf 55530236715013) (lf 1130522264866586662) (lf 55530236715013) (lf 55530236715013)) (lf 69826572574827) (lf 125353654517818)) (node (node (lf 14966595743) (lf 116556286296128) (lf 14966595743) (lf 14966595743)) (node (lf 6375989323) (lf 96766150443016) (lf 6375989323) (lf 6375989323)) (lf 2056413) (lf 123151745286168))) (node (node (node (lf 7158066364012550996100) (lf 1035913684256079900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 1035953266674679908) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101305045) (lf 8781505953182282924068) (lf 15101305045) (lf 15101305045)) (lf 3457353)) (node (node (lf 1302673) (lf 116553870213174) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 1130512368188047382) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 61029942616103) (lf 125353386082315)) (node (node (lf 48930482233353) (lf 1080980466318344250) (lf 48930482233353) (lf 48930482233353)) (node (lf 56630151028807) (lf 16845766704) (lf 56630151028807) (lf 56630151028807)) (lf 1080995317645164718) (lf 954875280248963148)) (node (node (lf 87045020344130017658339344) (lf 1144039658134208576) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295916691) (lf 7969660049559096819724) (lf 14295916691) (lf 14295916691)) (lf 3252619) (lf 1026937269984591896))) (node (node (node (lf 11074183301) (lf 981879282807029804) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1130485978969063432) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101321435) (lf 8560145027595900534826) (lf 15101321435) (lf 15101321435)) (lf 3277151)) (node (node (lf 3288473613) (lf 1144026463994478646) (lf 3288473613) (lf 3288473613)) (node (lf 69823350956087) (lf 1130522264061280282) (lf 69823350956087) (lf 69823350956087)) (lf 9076843046387410583718) (lf 9060679704)) (node (node (lf 981870491076804746) (lf 1144039658134208570) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 57729259970569) (lf 1130514570432561222) (lf 57729259970569) (lf 57729259970569)) (lf 974947) (lf 139647305891960)) (node (node (lf 6644097059) (lf 1008922871206674504) (lf 6644097059) (lf 6644097059)) (node (lf 990910679573217476) (lf 7010483405318030360596) (lf 990910679573217476) (lf 990910679573217476)) (lf 3162383) (lf 774704902110019612))) (node (node (node (lf 9739988966106397196292) (lf 1080958476085624876) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 1130485979237498892) (lf 11745452199) (lf 11745452199)) (node (lf 123710025179297) (lf 7969876249829001691198) (lf 123710025179297) (lf 123710025179297)) (lf 3441003)) (node (node (lf 10403094675) (lf 1144046255204073526) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 1130496975964553252) (lf 4765294659) (lf 4765294659)) (lf 16175145191) (lf 981879286095626284)) (node (node (lf 990879889489084564) (lf 126450682888256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 182524098199620) (lf 5682227753418909384712) (lf 182524098199620) (lf 182524098199620)) (lf 8523817079) (lf 94566053412888)) (node (node (lf 11611185285) (lf 131948912394312) (lf 11611185285) (lf 11611185285)) (node (lf 1108007568621060246) (lf 127553281785876) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3244315) (lf 1008892084880883740)))) (node (node (node (node (lf 1335429) (lf 8486457122796149047324) (lf 1335429) (lf 1335429)) (node (lf 11879637129) (lf 9372026969911710318676) (lf 11879637129) (lf 11879637129)) (node (lf 1558297154224209946) (lf 104464342564896) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260721)) (node (node (lf 95118293049477) (lf 112155286782006) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080961229026328720) (lf 1130512368053829652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1603336999258325028) (lf 127556637229126) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506553)) (node (node (lf 10256524826167014998022) (lf 131948912115770) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 125908377247941) (lf 1130507971483648042) (lf 125908377247941) (lf 125908377247941)) (lf 69826438324327) (lf 139647305891898)) (node (node (lf 12819095703) (lf 119853881704512) (lf 12819095703) (lf 12819095703)) (node (lf 7449862223) (lf 7969849198544423469064) (lf 7449862223) (lf 7449862223)) (lf 69826438225983) (lf 139646432968728))) (node (node (node (lf 2483101701) (lf 1080949680529866780) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 1144039658134257764) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832803997) (lf 118758262374436) (lf 14832803997) (lf 14832803997)) (lf 3440973)) (node (node (lf 1433739) (lf 126450682822710) (lf 1433739) (lf 1433739)) (node (lf 3959775259) (lf 1130531059885998102) (lf 3959775259) (lf 3959775259)) (lf 65427854647335) (lf 85770966892568)) (node (node (lf 50031738724379) (lf 1035947767908483130) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027736546106338197510) (lf 1130534360165761072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1974385) (lf 1035944471588290644)) (node (node (lf 123705863938193) (lf 1144040757645852736) (lf 123705863938193) (lf 123705863938193)) (node (lf 14698569875) (lf 7010483400919983849484) (lf 14698569875) (lf 14698569875)) (lf 3482023) (lf 1144030862041055256))) (node (node (node (lf 1105927) (lf 94565114003500) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 1130494775062216712) (lf 95119232770189) (lf 95119232770189)) (node (lf 140202833862863) (lf 8560181056392919564330) (lf 140202833862863) (lf 140202833862863)) (lf 3408225)) (node (node (lf 9731940489) (lf 1144034160575987766) (lf 9731940489) (lf 9731940489)) (node (lf 11732696719620923899934) (lf 1130494776672829472) (lf 11732696719620923899934) (lf 11732696719620923899934)) (lf 62129454243941) (lf 85766202163207)) (node (node (lf 18143888236557) (lf 1144040757645852730) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663051) (lf 16845979722) (lf 1663051) (lf 1663051)) (lf 2056439) (lf 85766202163224)) (node (node (lf 12013887651) (lf 116556286296136) (lf 12013887651) (lf 12013887651)) (node (lf 990910679573102740) (lf 91269397528596) (lf 990910679573102740) (lf 990910679573102740)) (lf 3293455) (lf 85766739247132))) (node (node (node (lf 221195) (lf 1008900880974020652) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 1130494775330652172) (lf 16040452263) (lf 16040452263)) (node (lf 123709958062240) (lf 7969885257028256448574) (lf 123709958062240) (lf 123709958062240)) (lf 3309935)) (node (node (lf 12013756563) (lf 116553870213178) (lf 12013756563) (lf 12013756563)) (node (lf 13356277955) (lf 1130512369127571492) (lf 13356277955) (lf 13356277955)) (lf 1630363545429098570) (lf 1080958477897957420)) (node (node (lf 1302559) (lf 139646433034304) (lf 1302559) (lf 1302559)) (node (lf 112713566560397) (lf 5903633718300100444168) (lf 112713566560397) (lf 112713566560397)) (lf 8523800631) (lf 116553870131224)) (node (node (lf 11611185285) (lf 954875279242330188) (lf 11611185285) (lf 11611185285)) (node (lf 1777753) (lf 91269531746326) (lf 1777753) (lf 1777753)) (lf 3178789) (lf 85769960505372))))) (node (node (node (node (node (lf 286725) (lf 981870486714056732) (lf 286725) (lf 286725)) (node (lf 1324087979878400006) (lf 9371981929517390020684) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 48933972287513) (lf 8560145016600784257046) (lf 48933972287513) (lf 48933972287513)) (lf 3227943)) (node (node (lf 1400971) (lf 8265096202707324796972) (lf 1400971) (lf 1400971)) (node (lf 62125695672337) (lf 1130514566540247052) (lf 62125695672337) (lf 62125695672337)) (node (lf 7181492323) (lf 127556100358206) (lf 7181492323) (lf 7181492323)) (lf 3482023)) (node (node (lf 10537312403) (lf 7114063930) (lf 10537312403) (lf 10537312403)) (node (lf 14161600707) (lf 1130496976098770982) (lf 14161600707) (lf 14161600707)) (lf 16175177901) (lf 9328656442)) (node (node (lf 6375596059) (lf 112158239719488) (lf 6375596059) (lf 6375596059)) (node (lf 990904631520952460) (lf 7010501413119470108680) (lf 990904631520952460) (lf 990904631520952460)) (lf 1693419988264484952) (lf 116553870163992))) (node (node (node (lf 1597575) (lf 1008892086491807772) (lf 1597575) (lf 1597575)) (node (lf 1351817) (lf 9371981937213971415130) (lf 1351817) (lf 1351817)) (node (lf 9224371956933029609626) (lf 118757993938976) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277119)) (node (node (lf 7526974222789667537028) (lf 126450682773558) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466533) (lf 1130491477466808342) (lf 1466533) (lf 1466533)) (node (lf 1062977070778040516) (lf 130856380121176) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3383707)) (node (node (lf 86871553228934) (lf 112157300195386) (lf 86871553228934) (lf 86871553228934)) (node (lf 954875284410613892) (lf 1130522265135022122) (lf 954875284410613892) (lf 954875284410613892)) (lf 140203907735783) (lf 125353654517824)) (node (node (lf 53328528793629) (lf 1080987063388209216) (lf 53328528793629) (lf 53328528793629)) (node (lf 16040714439) (lf 118756383326216) (lf 16040714439) (lf 16040714439)) (lf 1148555360443678942) (lf 126450682888216))) (node (node (node (lf 4630683653) (lf 94562832269356) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1080990362460094566) (lf 1417261) (lf 1417261)) (node (lf 53332690034719) (lf 8560145025396877279270) (lf 53332690034719) (lf 53332690034719)) (lf 3473749)) (node (node (lf 1433759) (lf 112155286896694) (lf 1433759) (lf 1433759)) (node (lf 483357) (lf 1130496975293464602) (lf 483357) (lf 483357)) (lf 131407143526599) (lf 112159246352408)) (node (node (lf 85232590957989897410068490) (lf 1026943867054456890) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 57729259987013) (lf 1130525565012131902) (lf 57729259987013) (lf 57729259987013)) (lf 132507192107241) (lf 1035951068658057312)) (node (node (lf 123156108132496) (lf 1144046255204073536) (lf 123156108132496) (lf 123156108132496)) (node (lf 1531272257522401300) (lf 8560145011103226118156) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227913) (lf 125352379449368))) (node (node (node (lf 1122439) (lf 918828887084367916) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 1130512367248523272) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 17114587295) (lf 8560145030894435418160) (lf 17114587295) (lf 17114587295)) (lf 3375461)) (node (node (lf 1204243) (lf 1080989262411497526) (lf 1204243) (lf 1204243)) (node (lf 139650795946142) (lf 1130512368859136032) (lf 139650795946142) (lf 139650795946142)) (lf 66527500755017) (lf 85771236081692)) (node (node (lf 2214830093) (lf 1144046255204073530) (lf 2214830093) (lf 2214830093)) (node (lf 120410416455883) (lf 16846094424) (lf 120410416455883) (lf 120410416455883)) (lf 2056403) (lf 85769020735512)) (node (node (lf 10773348923200854310916) (lf 1035953265466703944) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14967054487) (lf 7969849205141493235732) (lf 14967054487) (lf 14967054487)) (lf 3227927) (lf 1080949679992520732)))) (node (node (node (node (lf 286739) (lf 1080949679992602652) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 1008922872817385556) (lf 15503515811) (lf 15503515811)) (node (lf 66526963769369) (lf 127553416003606) (lf 66526963769369) (lf 66526963769369)) (lf 3162411)) (node (node (lf 42334217805837) (lf 8486529189186280128556) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369155863667154960) (lf 1130485979774369812) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 15504007363) (lf 108864805060676) (lf 15504007363) (lf 15504007363)) (lf 3506547)) (node (node (lf 14295474325) (lf 112155286896698) (lf 14295474325) (lf 14295474325)) (node (lf 46734412161093) (lf 1130512369261789222) (lf 46734412161093) (lf 46734412161093)) (lf 1080994217999302828) (lf 116557561364538)) (node (node (lf 10805829787) (lf 1035944469373550656) (lf 10805829787) (lf 10805829787)) (node (lf 1062970472097415308) (lf 7969741112153366380552) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2089211) (lf 139646432919576))) (node (node (node (lf 1335443) (lf 9371972895929856196636) (lf 1335443) (lf 1335443)) (node (lf 1908873) (lf 1080987063925211232) (lf 1908873) (lf 1908873)) (node (lf 14832853205) (lf 104464611000356) (lf 14832853205) (lf 14832853205)) (lf 3227975)) (node (node (lf 9961593097067841011718) (lf 139646432919606) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 30239992635415) (lf 1130500273559961622) (lf 30239992635415) (lf 30239992635415)) (lf 1062977070777794724) (lf 85770966892555)) (node (node (lf 48929945346057) (lf 1008922871206674490) (lf 48929945346057) (lf 48929945346057)) (node (lf 1026937276964839556) (lf 1130507971886301232) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 140203773452463) (lf 139646432968715)) (node (node (lf 53330676293661) (lf 125351439925312) (lf 53330676293661) (lf 53330676293661)) (node (lf 1745107) (lf 8560262102494514708488) (lf 1745107) (lf 1745107)) (lf 3162371) (lf 139646433034264))) (node (node (node (lf 13221568645) (lf 94562832302124) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 139646433427562) (lf 3020251173) (lf 3020251173)) (node (lf 105785658228184424664121374) (lf 118758396592166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440987)) (node (node (lf 1187857) (lf 131948912115766) (lf 1187857) (lf 1187857)) (node (lf 1564735) (lf 1130512368456482842) (lf 1564735) (lf 1564735)) (lf 9076870068535266394310) (lf 126452897726488)) (node (node (lf 711654513434574986) (lf 125351439925306) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 57729259986953) (lf 1130522266879852612) (lf 57729259986953) (lf 57729259986953)) (lf 132507124990128) (lf 126452897874022)) (node (node (lf 2885984291) (lf 1080976068271767624) (lf 2885984291) (lf 2885984291)) (node (lf 121510599237781) (lf 7010456383720266088468) (lf 121510599237781) (lf 121510599237781)) (lf 3244301) (lf 139646433427480))) (node (node (node (lf 1122313) (lf 1026915279751872556) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 1130525561388253192) (lf 11879702695) (lf 11879702695)) (node (lf 1585320401457315872) (lf 8560262124484747264048) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506533)) (node (node (lf 3422740499) (lf 1144040757645852726) (lf 3422740499) (lf 3422740499)) (node (lf 35738356162593) (lf 1130531060557086752) (lf 35738356162593) (lf 35738356162593)) (lf 66528037642313) (lf 94567328596012)) (node (node (lf 88521223348365) (lf 119852807815232) (lf 88521223348365) (lf 88521223348365)) (node (lf 981896882577490058) (lf 1130534362850115672) (lf 981896882577490058) (lf 981896882577490058)) (lf 1728691) (lf 94562832187416)) (node (node (lf 125905692565667) (lf 1144039658134208584) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966907031) (lf 111060607123476) (lf 14966907031) (lf 14966907031)) (lf 3424537) (lf 918820090991296540)))) (node (node (node (node (lf 1106053) (lf 85769960620060) (lf 1106053) (lf 1106053)) (node (lf 11208532105) (lf 8855473099850629562452) (lf 11208532105) (lf 11208532105)) (node (lf 52232909840411) (lf 107762474844186) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 81000834017453136398098442) (lf 1080958476622889004) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174686381) (lf 1130496974890811412) (lf 16174686381) (lf 16174686381)) (node (lf 55531981545509) (lf 111063962566726) (lf 55531981545509) (lf 55531981545509)) (lf 3424633)) (node (node (lf 30238247673875) (lf 125351037042746) (lf 30238247673875) (lf 30238247673875)) (node (lf 55531042086981) (lf 1130525563401519142) (lf 55531042086981) (lf 55531042086981)) (lf 62129856929871) (lf 126453166161978)) (node (node (lf 10671579287) (lf 1144030862041055296) (lf 10671579287) (lf 10671579287)) (node (lf 7449731147) (lf 7231979435594699227144) (lf 7449731147) (lf 7449731147)) (lf 1941725) (lf 125351036977176))) (node (node (node (lf 1089541) (lf 9371981903129110954012) (lf 1089541) (lf 1089541)) (node (lf 10994520700901422022666) (lf 9371981942711529554020) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15101305037) (lf 107763145932836) (lf 15101305037) (lf 15101305037)) (lf 3490121)) (node (node (lf 1433745) (lf 119852807749686) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 1130514567211335702) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 57731273252903) (lf 126452897726475)) (node (node (lf 10330573015638421438472) (lf 116556286296122) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12027628456416746422278) (lf 1130522265537675312) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1144046262788145326) (lf 1026932874287022156)) (node (node (lf 87046200935750735069642768) (lf 126450951569472) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1794259) (lf 82472767504396) (lf 1794259) (lf 1794259)) (lf 3260675) (lf 116555346771992))) (node (node (node (lf 13221666949) (lf 1008900880973905964) (lf 13221666949) (lf 13221666949)) (node (lf 3020201997) (lf 1130488177992351752) (lf 3020201997) (lf 3020201997)) (node (lf 123710025195727) (lf 8781505956480817807402) (lf 123710025195727) (lf 123710025195727)) (lf 3318163)) (node (node (lf 2214731785) (lf 116555346772022) (lf 2214731785) (lf 2214731785)) (node (lf 69823216705591) (lf 1130525562596212762) (lf 69823216705591) (lf 69823216705591)) (lf 9076870068535266164902) (lf 139647037456408)) (node (node (lf 981871590588432522) (lf 126450951569466) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 57730333745161) (lf 16845946950) (lf 57730333745161) (lf 57730333745161)) (lf 974931) (lf 774704900767711256)) (node (node (lf 11208532131) (lf 1035944469373550664) (lf 11208532131) (lf 11208532131)) (node (lf 990910679573217428) (lf 87970862596116) (lf 990910679573217428) (lf 990910679573217428)) (lf 3211535) (lf 774704902646890524))) (node (node (node (lf 9740205138888510980100) (lf 94566053576748) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 1130488178260787212) (lf 12819226795) (lf 12819226795)) (node (lf 123709890961569) (lf 8560172060188781084734) (lf 123709890961569) (lf 123709890961569)) (lf 3457387)) (node (node (lf 12013707411) (lf 139646433427510) (lf 12013707411) (lf 12013707411)) (node (lf 5033746499) (lf 1130500274499485732) (lf 5033746499) (lf 5033746499)) (lf 16175145189) (lf 1008900883859898412)) (node (node (lf 990879889489084556) (lf 7114129472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 182524098199564) (lf 5903588682303826657288) (lf 182524098199564) (lf 182524098199564)) (lf 8121147495) (lf 3892756504)) (node (node (lf 15369347237) (lf 8053932104) (lf 15369347237) (lf 15369347237)) (node (lf 1108004269683425430) (lf 130851816718356) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3178785) (lf 1026906483658801180)))) (node (node (node (node (lf 1597573) (lf 8855392004271011168284) (lf 1597573) (lf 1597573)) (node (lf 15637815463) (lf 8855464095949909688410) (lf 15637815463) (lf 15637815463)) (node (lf 1558295504352788506) (lf 7969849211738563002400) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 112710479093893) (lf 116553870164022) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1130514567077117972) (lf 1466419) (lf 1466419)) (node (lf 1603338648727093284) (lf 130855172161606) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3187075)) (node (node (lf 10256632912558071889926) (lf 8053653562) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 117111747289221) (lf 1130511270018580522) (lf 117111747289221) (lf 117111747289221)) (lf 61030076833871) (lf 9060286528)) (node (node (lf 14966579351) (lf 1080983764853276736) (lf 14966579351) (lf 14966579351)) (node (lf 13893198023) (lf 8560145008904202862600) (lf 13893198023) (lf 13893198023)) (lf 1720444884563640414) (lf 112155286896664))) (node (node (node (lf 4630585349) (lf 9372026939125384740892) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 1080989262948466788) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738461) (lf 8560262117887677497380) (lf 14832738461) (lf 14832738461)) (lf 3457357)) (node (node (lf 1695883) (lf 7114063926) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 1130534358420930582) (lf 34638576050203) (lf 34638576050203)) (lf 128108608643271) (lf 94567060045848)) (node (node (lf 50031738707987) (lf 119853881704506) (lf 50031738707987) (lf 50031738707987)) (node (lf 15503777987) (lf 1130511271360757822) (lf 15503777987) (lf 15503777987)) (lf 62129856913457) (lf 116557293224020)) (node (node (lf 88521290514576) (lf 131948912394304) (lf 88521290514576) (lf 88521290514576)) (node (lf 1744981) (lf 7969714092754625363980) (lf 1744981) (lf 1744981)) (lf 3514795) (lf 1026943867054456856))) (node (node (node (lf 73735) (lf 1080958476085575724) (lf 73735) (lf 73735)) (node (lf 130303739125925) (lf 1130496974085505032) (lf 130303739125925) (lf 130303739125925)) (node (lf 140202833862815) (lf 8560262121186212380714) (lf 140202833862815) (lf 140202833862815)) (lf 3440993)) (node (node (lf 10805715085) (lf 1026943867054456886) (lf 10805715085) (lf 10805715085)) (node (lf 12819218590) (lf 1130496975696117792) (lf 12819218590) (lf 12819218590)) (lf 66527500755045) (lf 85771235688476)) (node (node (lf 2214830107) (lf 131948912394298) (lf 2214830107) (lf 2214830107)) (node (lf 50032947060803) (lf 1130522267282505802) (lf 50032947060803) (lf 50032947060803)) (lf 2023651) (lf 85766739034136)) (node (node (lf 15235113123) (lf 1144030862041055304) (lf 15235113123) (lf 15235113123)) (node (lf 14967054547) (lf 7010528441314304147476) (lf 14967054547) (lf 14967054547)) (lf 3326223) (lf 954848888547098652))) (node (node (node (lf 352267) (lf 1035922479140896812) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 1130496974353940492) (lf 16040583343) (lf 16040583343)) (node (lf 123709823844512) (lf 8560181067388035842110) (lf 123709823844512) (lf 123709823844512)) (lf 3342703)) (node (node (lf 7748434236364146507923) (lf 119852807749690) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 1130514568150859812) (lf 13624713411) (lf 13624713411)) (lf 1630363545429098538) (lf 94567329103916)) (node (node (lf 2214846487) (lf 954875276826345536) (lf 2214846487) (lf 2214846487)) (node (lf 130305886871693) (lf 82472499068936) (lf 130305886871693) (lf 130305886871693)) (lf 7986798647) (lf 125351036895256)) (node (node (lf 15369347237) (lf 8486529206778466173004) (lf 15369347237) (lf 15369347237)) (node (lf 53332287332425) (lf 7010528442413815775254) (lf 53332287332425) (lf 53332287332425)) (lf 3195173) (lf 1144000075715264540))))) (node (node (node (node (node (lf 548869) (lf 1008892084880932892) (lf 548869) (lf 548869)) (node (lf 1324114368157466630) (lf 1080976068272013388) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 66526426865689) (lf 107762206408726) (lf 66526426865689) (lf 66526426865689)) (lf 3260711)) (node (node (lf 1663115) (lf 954857687056285740) (lf 1663115) (lf 1663115)) (node (lf 1369129474381414416) (lf 16845471756) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15504023779) (lf 130854635290686) (lf 15504023779) (lf 15504023779)) (lf 3359091)) (node (node (lf 14295408787) (lf 131948912050234) (lf 14295408787) (lf 14295408787)) (node (lf 15235342531) (lf 1130500274633703462) (lf 15235342531) (lf 15235342531)) (lf 15906676941) (lf 9060286522)) (node (node (lf 4228112407) (lf 1144026463994478656) (lf 4228112407) (lf 4228112407)) (node (lf 1062962225558880396) (lf 90169080578056) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 206716307161192) (lf 125351036928024))) (node (node (node (lf 1204363) (lf 8486529180390187106332) (lf 1204363) (lf 1204363)) (node (lf 1908901) (lf 1080983764853407834) (lf 1908901) (lf 1908901)) (node (lf 9224362949183415074970) (lf 127554087092256) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 7114014774) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466517) (lf 1130493676490096662) (lf 1466517) (lf 1466517)) (lf 1062977070778040484) (lf 3408255)) (node (node (lf 18143619768341) (lf 1080976068271767610) (lf 18143619768341) (lf 18143619768341)) (node (lf 1026932878448541828) (lf 1130525563669954602) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 140203907735759) (lf 9329000512)) (node (node (lf 35736342732825) (lf 123153356161088) (lf 35736342732825) (lf 35736342732825)) (node (lf 16040845519) (lf 122054918258696) (lf 16040845519) (lf 16040845519)) (lf 1148555360443678910) (lf 7114129432))) (node (node (node (lf 4630814725) (lf 94565113970732) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 9372026979807314968678) (lf 26941055131685) (lf 26941055131685)) (node (lf 69825498701903) (lf 8781505954281794551846) (lf 69825498701903) (lf 69825498701903)) (lf 3490133)) (node (node (lf 1695903) (lf 116553870278710) (lf 1695903) (lf 1695903)) (node (lf 532525) (lf 1130500273828397082) (lf 532525) (lf 532525)) (lf 127008828350631) (lf 116557292929048)) (node (node (lf 87421711769747) (lf 123152416636986) (lf 87421711769747) (lf 87421711769747)) (node (lf 40136939708425) (lf 1130531062570352702) (lf 40136939708425) (lf 40136939708425)) (lf 132507192074417) (lf 1080987064931844192)) (node (node (lf 123156108116112) (lf 139646433427520) (lf 123156108116112) (lf 123156108116112)) (node (lf 119311307530437) (lf 108861046964236) (lf 119311307530437) (lf 119311307530437)) (lf 3293449) (lf 1080990361923141656))) (node (node (node (lf 1237127) (lf 954857684640202796) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 1130514566271811592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9371954918371161129118) (lf 107763951239216) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391845)) (node (node (lf 1543675923) (lf 1144039658134208566) (lf 1543675923) (lf 1543675923)) (node (lf 139650795946142) (lf 1130514567882424352) (lf 139650795946142) (lf 139650795946142)) (lf 66528037642341) (lf 1144000076319801372)) (node (node (lf 88521223397525) (lf 139646433427514) (lf 88521223397525) (lf 88521223397525)) (node (lf 120410416439491) (lf 16846143582) (lf 120410416439491) (lf 120410416439491)) (lf 2056371) (lf 85769960259608)) (node (node (lf 1315106069726666756) (lf 125351439925320) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 16577667271) (lf 8560145015501272629268) (lf 16577667271) (lf 16577667271)) (lf 3277079) (lf 1144000075715231772)))) (node (node (node (node (lf 548883) (lf 85769960554524) (lf 548883) (lf 548883)) (node (lf 15503581351) (lf 8855464092651374805076) (lf 15503581351) (lf 15503581351)) (node (lf 66526426767385) (lf 7010483408616565243930) (lf 66526426767385) (lf 66526426767385)) (lf 3195179)) (node (node (lf 80999653353768227677749252) (lf 8855464070661142249516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 1130491477332590612) (lf 11879702701) (lf 11879702701)) (node (lf 15504007331) (lf 118760409858116) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 14295408773) (lf 116553870278714) (lf 14295408773) (lf 14295408773)) (node (lf 55530505183301) (lf 1130514568285077542) (lf 55530505183301) (lf 55530505183301)) (lf 1957999) (lf 119855827861562)) (node (node (lf 10805829783) (lf 116555346772032) (lf 10805829783) (lf 10805829783)) (node (lf 1695823) (lf 7010528434717234380808) (lf 1695823) (lf 1695823)) (lf 2056411) (lf 4832362520))) (node (node (node (lf 1597587) (lf 1035913683316555804) (lf 1597587) (lf 1597587)) (node (lf 1044931881714614408) (lf 1035953265735155812) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14832853197) (lf 7969849213937586257956) (lf 14832853197) (lf 14832853197)) (lf 3293511)) (node (node (lf 1187979) (lf 4832362550) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1130507970141470742) (lf 34638307581975) (lf 34638307581975)) (lf 1892455) (lf 9060139019)) (node (node (lf 18143619751945) (lf 1026937269984591930) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 1130512369932877872) (lf 1630279) (lf 1630279)) (lf 1144046262788341966) (lf 112159246352456)) (node (node (lf 53328528744465) (lf 1080989262411497536) (lf 53328528744465) (lf 53328528744465)) (node (lf 14698586323) (lf 7010429357724455305228) (lf 14698586323) (lf 14698586323)) (lf 3187075) (lf 954875276826345496))) (node (node (node (lf 10000375941) (lf 918828887084318764) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1144046255204139120) (lf 24741897609229) (lf 24741897609229)) (node (lf 12913288357932668928030) (lf 127554489745446) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3473755)) (node (node (lf 1140957193) (lf 139646433034294) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244535) (lf 1130514567479771162) (lf 35738356244535) (lf 35738356244535)) (lf 9076870068535266394278) (lf 9060565016)) (node (node (lf 8043492070650799079562) (lf 1080989262411497530) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57730333745221) (lf 1130525565414785092) (lf 57730333745221) (lf 57730333745221)) (lf 132507124957360) (lf 9329115242)) (node (node (lf 2886000675) (lf 112158239719496) (lf 2886000675) (lf 2886000675)) (node (lf 119311307415701) (lf 84672327663636) (lf 119311307415701) (lf 119311307415701)) (lf 3260685) (lf 774704901438930972))) (node (node (node (lf 40133852209157) (lf 1035922479140831276) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819243183) (lf 1130534357481406472) (lf 12819243183) (lf 12819243183)) (node (lf 193520556769312) (lf 7305793463174249873470) (lf 193520556769312) (lf 193520556769312)) (lf 3359083)) (node (node (lf 5570224147) (lf 131948912394294) (lf 5570224147) (lf 5570224147)) (node (lf 4362477601) (lf 1130534359092019232) (lf 4362477601) (lf 4362477601)) (lf 132506789404901) (lf 94567328645164)) (node (node (lf 121506572181645) (lf 123151745351744) (lf 121506572181645) (lf 121506572181645)) (node (lf 981897982089117834) (lf 1130531064717836382) (lf 981897982089117834) (lf 981897982089117834)) (lf 1126035161941164210) (lf 954857684640038936)) (node (node (lf 15369281699) (lf 1080990361923141704) (lf 15369281699) (lf 15369281699)) (node (lf 1108007568621060294) (lf 118757188632596) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3490073) (lf 954848888547131420)))) (node (node (node (node (lf 1138821) (lf 1144000075715379228) (lf 1138821) (lf 1138821)) (node (lf 15637733541) (lf 1080980466318524500) (lf 15637733541) (lf 15637733541)) (node (lf 1558297154224275530) (lf 8560081971703559094304) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211569)) (node (node (lf 95118293082253) (lf 4295442486) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 1130500273425743892) (lf 132503030833297) (lf 132503030833297)) (node (lf 1603338648727339076) (lf 118760544075846) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3449251)) (node (node (lf 30238650343447) (lf 126450682888250) (lf 30238650343447) (lf 30238650343447)) (node (lf 117111747289283) (lf 1130534359494672422) (lf 117111747289283) (lf 117111747289283)) (lf 69826572574823) (lf 131950724382778)) (node (node (lf 12819095707) (lf 1026940568519524416) (lf 12819095707) (lf 12819095707)) (node (lf 6375989319) (lf 7305766411889671651336) (lf 6375989319) (lf 6375989319)) (lf 16779149532) (lf 7114063896))) (node (node (node (lf 872488965) (lf 85769960898588) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 1080989262411546724) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15101304989) (lf 108862657576996) (lf 15101304989) (lf 15101304989)) (lf 3375437)) (node (node (lf 1695889) (lf 123151745286198) (lf 1695889) (lf 1695889)) (node (lf 11437512780695877238806) (lf 16845553686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 56631493189671) (lf 9060565003)) (node (node (lf 1269787) (lf 1144030862041055290) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 1130525564072607792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9372026984762097385646) (lf 1008922873824018516)) (node (node (lf 87046201075363972919820304) (lf 1080990361923141696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1728707) (lf 7010456379322219577356) (lf 1728707) (lf 1728707)) (lf 3293443) (lf 1080980466318344216))) (node (node (node (lf 13221798021) (lf 1026915279751823404) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1130491476527284232) (lf 97318390292645) (lf 97318390292645)) (node (lf 140202833862875) (lf 7453367404769078444074) (lf 140202833862875) (lf 140202833862875)) (lf 3342687)) (node (node (lf 3288473609) (lf 1144030862041055286) (lf 3288473609) (lf 3288473609)) (node (lf 11732417495893935570974) (lf 1130534358689366042) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 9076870067985174806694) (lf 774704907143184412)) (node (node (lf 1286173) (lf 1080990361923141690) (lf 1286173) (lf 1286173)) (node (lf 12101532535098123534404) (lf 1130525565549002822) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 811091) (lf 85765531074584)) (node (node (lf 11476967587) (lf 116555346772040) (lf 11476967587) (lf 11476967587)) (node (lf 972894631594852500) (lf 7969714097152671875092) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244303) (lf 85765799723036))) (node (node (node (lf 79174032212100) (lf 1144008871808335916) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 1130491476795719692) (lf 16040452267) (lf 16040452267)) (node (lf 123709958095064) (lf 8781532989073698357310) (lf 123709958095064) (lf 123709958095064)) (lf 3211631)) (node (node (lf 14161191059) (lf 4832362554) (lf 14161191059) (lf 14161191059)) (node (lf 5570617411) (lf 1130507971080994852) (lf 5570617411) (lf 5570617411)) (lf 131957033582820) (lf 1026915282369413164)) (node (node (lf 990878240020267148) (lf 131948912115776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 182524098150412) (lf 76974940848136) (lf 182524098150412) (lf 182524098150412)) (lf 8121147447) (lf 4295409688)) (node (node (lf 1351813) (lf 131949449314376) (lf 1351813) (lf 1351813)) (node (lf 1108007568620961942) (lf 87970996813846) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3244321) (lf 85769020981276)))) (node (node (node (node (lf 1138823) (lf 9371927859933582409756) (lf 1138823) (lf 1138823)) (node (lf 1368201) (lf 9371972930014716657754) (lf 1368201) (lf 1368201)) (node (lf 122610245001371) (lf 8560145022098342395936) (lf 122610245001371) (lf 122610245001371)) (lf 3359031)) (node (node (lf 112711552835717) (lf 119852807700534) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959873587) (lf 16845537300) (lf 3959873587) (lf 3959873587)) (node (lf 130307766132963) (lf 122059347443786) (lf 130307766132963) (lf 130307766132963)) (lf 3219847)) (node (node (lf 10256632915856673923078) (lf 139646433034298) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 125907840311429) (lf 1130512369530224682) (lf 125907840311429) (lf 125907840311429)) (lf 69826438324303) (lf 116557561364544)) (node (node (lf 14966841503) (lf 119854821228608) (lf 14966841503) (lf 14966841503)) (node (lf 14966972619) (lf 107761266884616) (lf 14966972619) (lf 14966972619)) (lf 1720444884563640382) (lf 116553870278680))) (node (node (node (lf 1409392645) (lf 1144000075715772444) (lf 1409392645) (lf 1409392645)) (node (lf 95669055742090) (lf 9372026978707803340900) (lf 95669055742090) (lf 95669055742090)) (node (lf 1826911) (lf 7231979452087373643814) (lf 1826911) (lf 1826911)) (lf 3490125)) (node (node (lf 1302663) (lf 131948912050230) (lf 1302663) (lf 1302663)) (node (lf 11584834533905444192282) (lf 1130491477735243802) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 131407277777095) (lf 94567328481304)) (node (node (lf 85231410240267290920763402) (lf 1080983764853276730) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15503843527) (lf 1130512370872401982) (lf 15503843527) (lf 15503843527)) (lf 202317723713640) (lf 1144034161180262490)) (node (node (lf 1008894837821505680) (lf 8053932096) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 46734814781461) (lf 96766418878476) (lf 46734814781461) (lf 46734814781461)) (lf 3383707) (lf 1080987063388209176))) (node (node (node (lf 188423) (lf 94566053527596) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 1130500272620437512) (lf 130304007577741) (lf 130304007577741)) (node (lf 17114587355) (lf 7231979457584931782704) (lf 17114587355) (lf 17114587355)) (lf 3473761)) (node (node (lf 11879456909) (lf 123152416636982) (lf 11879456909) (lf 11879456909)) (node (lf 17047216302) (lf 1130500274231050272) (lf 17047216302) (lf 17047216302)) (lf 57731273498697) (lf 1026906486276390940)) (node (node (lf 15944730714125) (lf 8053932090) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979623499) (lf 1130525565817438282) (lf 58829979623499) (lf 58829979623499)) (lf 2023635) (lf 954848888546885656)) (node (node (lf 1351717) (lf 1026940568519524424) (lf 1351717) (lf 1351717)) (node (lf 14564352199) (lf 96766955749396) (lf 14564352199) (lf 14564352199)) (lf 3195157) (lf 1026906483658768412))) (node (node (node (lf 614411) (lf 94565114118188) (lf 614411) (lf 614411)) (node (lf 8781505959783715651750) (lf 1130500272888872972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1859683) (lf 111063425695806) (lf 1859683) (lf 1859683)) (lf 3375473)) (node (node (lf 1220629) (lf 123151745286202) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 16845668388) (lf 14161584323) (lf 14161584323)) (lf 1630361895557480490) (lf 4295409675)) (node (node (lf 4228128799) (lf 1026932871938015296) (lf 4228128799) (lf 4228128799)) (node (lf 121509793800333) (lf 5903651732698609958920) (lf 121509793800333) (lf 121509793800333)) (lf 17114783975) (lf 139646432886808)) (node (node (lf 15369281669) (lf 1026932873280389196) (lf 15369281669) (lf 15369281669)) (node (lf 66526963769429) (lf 96767089967126) (lf 66526963769429) (lf 66526963769429)) (lf 3227941) (lf 85766739329052))))) (node (node (node (node (node (lf 286727) (lf 1026906483658850332) (lf 286727) (lf 286727)) (node (lf 1324114369164140550) (lf 1144026463994724428) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 66526963769417) (lf 108861718052886) (lf 66526963769417) (lf 66526963769417)) (lf 3309863)) (node (node (lf 1155085) (lf 9371927868729675431980) (lf 1155085) (lf 1155085)) (node (lf 1369155862660481040) (lf 1130525561656688652) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15369789635) (lf 8560262132181328658494) (lf 15369789635) (lf 15369789635)) (lf 3391859)) (node (node (lf 10537312389) (lf 8053588026) (lf 10537312389) (lf 10537312389)) (node (lf 15235375299) (lf 1130507971215212582) (lf 15235375299) (lf 15235375299)) (lf 15906676909) (lf 9328721978)) (node (node (lf 6375596055) (lf 1008922871206674496) (lf 6375596055) (lf 6375596055)) (node (lf 1062970472097464460) (lf 7231871349203642138632) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 206716307161176) (lf 7114014744))) (node (node (node (lf 1335435) (lf 8855464061865049227292) (lf 1335435) (lf 1335435)) (node (lf 1450121) (lf 1144034160576118874) (lf 1450121) (lf 1450121)) (node (lf 9224371956382669815962) (lf 8560262115688654241824) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162439)) (node (node (lf 647185) (lf 131948912001078) (lf 647185) (lf 647185)) (node (lf 1351829) (lf 1130494776001740822) (lf 1351829) (lf 1351829)) (lf 1044961022799544484) (lf 3473791)) (node (node (lf 13745439023113) (lf 112158239719482) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026937276495052932) (lf 1130531061228175402) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140203907735727) (lf 131950724382784)) (node (node (lf 53328528777241) (lf 1144037459110920256) (lf 53328528777241) (lf 53328528777241)) (node (lf 1728595) (lf 127552476479496) (lf 1728595) (lf 1728595)) (lf 1148555360443547838) (lf 131948912115736))) (node (node (node (lf 9463472261) (lf 1144008871808253996) (lf 9463472261) (lf 9463472261)) (node (lf 3288703019) (lf 1144040757646000230) (lf 3288703019) (lf 3288703019)) (node (lf 69825364451407) (lf 107763280150566) (lf 69825364451407) (lf 69825364451407)) (lf 3359067)) (node (node (lf 1695919) (lf 125351037042742) (lf 1695919) (lf 1695919)) (node (lf 532509) (lf 1130507970409906202) (lf 532509) (lf 532509)) (lf 135805726941383) (lf 123154362794008)) (node (node (lf 120407194837147) (lf 123153356161082) (lf 120407194837147) (lf 120407194837147)) (node (lf 57730333745223) (lf 1130534361105285182) (lf 57730333745223) (lf 57730333745223)) (lf 132507124990184) (lf 123154362990688)) (node (node (lf 1335331) (lf 981896874993221704) (lf 1335331) (lf 1335331)) (node (lf 119311307530389) (lf 8560262104693537964044) (lf 119311307530389) (lf 119311307530389)) (lf 3178765) (lf 8053932056))) (node (node (node (lf 1368199) (lf 981879282807078956) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 16845438984) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1843297) (lf 108863462883376) (lf 1843297) (lf 1843297)) (lf 3424613)) (node (node (lf 1812111379) (lf 126450951569462) (lf 1812111379) (lf 1812111379)) (node (lf 4362592305) (lf 16845635616) (lf 4362592305) (lf 4362592305)) (lf 62129454227529) (lf 1144000076588236828)) (node (node (lf 88521223397517) (lf 112155286896704) (lf 88521223397517) (lf 88521223397517)) (node (lf 927853687049044106) (lf 16846225512) (lf 927853687049044106) (lf 927853687049044106)) (lf 1859795) (lf 94561892663320)) (node (node (lf 1351843) (lf 1080989262411497544) (lf 1351843) (lf 1351843)) (node (lf 14564253847) (lf 107762072190996) (lf 14564253847) (lf 14564253847)) (lf 3293463) (lf 85766202408988)))) (node (node (node (node (lf 548899) (lf 1144000075715313692) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 1026937271326900308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101272277) (lf 7969714100451206758426) (lf 15101272277) (lf 15101272277)) (lf 3244331)) (node (node (lf 81000833945388945089052676) (lf 1026915281094344748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 1130493676355878932) (lf 16174686383) (lf 16174686383)) (node (lf 1035953273856082082) (lf 122058944790596) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375481)) (node (node (lf 954848892909928580) (lf 119852807815226) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55531042054213) (lf 16845684774) (lf 55531042054213) (lf 55531042054213)) (lf 62129856929895) (lf 119856096297018)) (node (node (lf 12819112095) (lf 1080980466318344256) (lf 12819112095) (lf 12819112095)) (node (lf 5302214727) (lf 93467615510536) (lf 5302214727) (lf 5302214727)) (lf 2056429) (lf 116553870213144))) (node (node (node (lf 1597603) (lf 8855473069064303984668) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8855473108646722584676) (lf 1400875) (lf 1400875)) (node (lf 14832853149) (lf 8560145024297365651492) (lf 14832853149) (lf 14832853149)) (lf 3342663)) (node (node (lf 1187975) (lf 112155286831158) (lf 1187975) (lf 1187975)) (node (lf 65424633159703) (lf 1130511268676403222) (lf 65424633159703) (lf 65424633159703)) (lf 61029942616135) (lf 123154362793995)) (node (node (lf 48929945329673) (lf 116555346772026) (lf 48929945329673) (lf 48929945329673)) (node (lf 56629748359235) (lf 1130514568956166192) (lf 56629748359235) (lf 56629748359235)) (lf 1144046262788341934) (lf 125353386082376)) (node (node (lf 53330676293657) (lf 125352379449408) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295916739) (lf 81373255860236) (lf 14295916739) (lf 14295916739)) (lf 3195139) (lf 1008922871206674456))) (node (node (node (lf 13221601413) (lf 954857684640153644) (lf 13221601413) (lf 13221601413)) (node (lf 3288703013) (lf 1130484879457419272) (lf 3288703013) (lf 3288703013)) (node (lf 12913288357382577569822) (lf 104465013653546) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3244383)) (node (node (lf 2214731789) (lf 112157300195382) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956091) (lf 16845586458) (lf 69823350956091) (lf 69823350956091)) (lf 8781695141208057757862) (lf 131950455947288)) (node (node (lf 981871590655615114) (lf 125352379449402) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 48933166948361) (lf 1130534361507938372) (lf 48933166948361) (lf 48933166948361)) (lf 132506990739632) (lf 131950724448368)) (node (node (lf 3422871587) (lf 1144026463994478664) (lf 3422871587) (lf 3422871587)) (node (lf 121510330671253) (lf 7969687075554907602964) (lf 121510330671253) (lf 121510330671253)) (lf 3293453) (lf 774704901707366428))) (node (node (node (lf 40133852274697) (lf 94565114052652) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040468655) (lf 1130484879725854732) (lf 16040468655) (lf 16040468655)) (node (lf 123710025212121) (lf 107764890763326) (lf 123710025212121) (lf 123710025212121)) (lf 3391851)) (node (node (lf 10134659219) (lf 139646433312822) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 1130494776941264932) (lf 1597507) (lf 1597507)) (lf 15638257893) (lf 954857688331354156)) (node (node (lf 720662262378037388) (lf 125351037042752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1679437) (lf 1130534363252768862) (lf 1679437) (lf 1679437)) (lf 2023543) (lf 1008900880973791256)) (node (node (lf 1417381) (lf 126451891093576) (lf 1417381) (lf 1417381)) (node (lf 999917878626533526) (lf 122055723565076) (lf 999917878626533526) (lf 999917878626533526)) (lf 3195163) (lf 981870486714007580)))) (node (node (node (node (lf 1204357) (lf 9371864809538799108124) (lf 1204357) (lf 1204357)) (node (lf 1450151) (lf 1144030862041235540) (lf 1450151) (lf 1450151)) (node (lf 1558297154224275482) (lf 7231979448788838760480) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244337)) (node (node (lf 112711552868493) (lf 4832313398) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 1130507970007253012) (lf 16174686353) (lf 16174686353)) (node (lf 1603338648727339044) (lf 122059079008326) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3473785)) (node (node (lf 84022336846697872777953286) (lf 7114129466) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125908377182403) (lf 1130500274902138922) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574799) (lf 9329115194)) (node (node (lf 14966579355) (lf 1035947767908483136) (lf 14966579355) (lf 14966579355)) (node (lf 7449731143) (lf 104462731952136) (lf 7449731143) (lf 7449731143)) (lf 2089087) (lf 8053587992))) (node (node (node (lf 1409359877) (lf 1144000075715657756) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380184383498) (lf 125352379498596) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14832804045) (lf 8560181053094384680996) (lf 14832804045) (lf 14832804045)) (lf 3391821)) (node (node (lf 1302667) (lf 125351036977206) (lf 1302667) (lf 1302667)) (node (lf 4228341787) (lf 1130525562327777302) (lf 4228341787) (lf 4228341787)) (lf 61029808136231) (lf 9060679691)) (node (node (lf 50029725442067) (lf 1008926169741606970) (lf 50029725442067) (lf 50029725442067)) (node (lf 12027736542807803314182) (lf 1130531061630828592) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1144045712428351662) (lf 1026937272333533268)) (node (node (lf 123705863954589) (lf 126451891093568) (lf 123705863954589) (lf 123705863954589)) (node (lf 1728659) (lf 7969687071156861091852) (lf 1728659) (lf 1728659)) (lf 3318163) (lf 116556286296088))) (node (node (node (lf 7231862348606289805445) (lf 1035922479140782124) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 1130493675550572552) (lf 97318390292621) (lf 97318390292621)) (node (lf 17114603743) (lf 108863060230186) (lf 17114603743) (lf 17114603743)) (lf 3375457)) (node (node (lf 3288604689) (lf 119853881704502) (lf 3288604689) (lf 3288604689)) (node (lf 11732696719620923932702) (lf 1130493677161185312) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 1908841) (lf 85771235573788)) (node (node (lf 18143888236565) (lf 126451891093562) (lf 18143888236565) (lf 18143888236565)) (node (lf 12101532535098123517960) (lf 1130534361642156102) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1666396739890462770) (lf 85765799510040)) (node (node (lf 11476983971) (lf 1080980466318344264) (lf 11476983971) (lf 11476983971)) (node (lf 990909030104334484) (lf 90169885884436) (lf 990909030104334484) (lf 990909030104334484)) (lf 3260687) (lf 85766202376220))) (node (node (node (lf 106507) (lf 954857684640268332) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1130493675819008012) (lf 12819226791) (lf 12819226791)) (node (lf 123709958095008) (lf 108864402407486) (lf 123709958095008) (lf 123709958095008)) (lf 3285391)) (node (node (lf 10403111059) (lf 112155286831162) (lf 10403111059) (lf 10403111059)) (node (lf 6644359235) (lf 1130511269615927332) (lf 6644359235) (lf 6644359235)) (lf 61030076604459) (lf 1035922481624170540)) (node (node (lf 990879889489035404) (lf 8053653568) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 130305886871749) (lf 81372987424776) (lf 130305886871749) (lf 130305886871749)) (lf 8523800679) (lf 4832280600)) (node (node (lf 1876133) (lf 1144046255204073544) (lf 1876133) (lf 1876133)) (node (lf 1108007568218308758) (lf 90170020102166) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3277089) (lf 1080949679992553500)))) (node (node (node (node (lf 1204359) (lf 8412724189696705167388) (lf 1204359) (lf 1204359)) (node (lf 1908903) (lf 1035947768177016922) (lf 1908903) (lf 1908903)) (node (lf 9224371956933029675210) (lf 107762877497376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391803)) (node (node (lf 112711552966797) (lf 123151745237046) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 1130534358286712852) (lf 1466531) (lf 1466531)) (node (lf 130307766132933) (lf 122060286967896) (lf 130307766132933) (lf 130307766132933)) (lf 3416479)) (node (node (lf 10256632915856606773254) (lf 954875276826345530) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125908377182341) (lf 1130514568553513002) (lf 125908377182341) (lf 125908377182341)) (lf 13503521126143666995278) (lf 125351036977159)) (node (node (lf 8191210140627843104918) (lf 1144034160575987776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16040714443) (lf 108860778528776) (lf 16040714443) (lf 16040714443)) (lf 1720444884563509310) (lf 123151745351704))) (node (node (node (lf 2483134469) (lf 94561892745260) (lf 2483134469) (lf 2483134469)) (node (lf 94569476931722) (lf 1144039658134372452) (lf 94569476931722) (lf 94569476931722)) (node (lf 53332690034767) (lf 104464745218086) (lf 53332690034767) (lf 53332690034767)) (lf 3375445)) (node (node (lf 1433735) (lf 8053588022) (lf 1433735) (lf 1433735)) (node (lf 532539) (lf 1130493676758532122) (lf 532539) (lf 532539)) (lf 131407277777063) (lf 9328607256)) (node (node (lf 85232590831888008332066826) (lf 119854821228602) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035941177349128326) (lf 1130514569895690302) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1657386792662138928) (lf 1144034161448697946)) (node (node (lf 123156108132508) (lf 139646433312832) (lf 123156108132508) (lf 123156108132508)) (node (lf 1531272257522516036) (lf 8560081960708442816524) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178761) (lf 123153356161048))) (node (node (node (lf 319495) (lf 1144008871808286764) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 1130507969201946632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14967070879) (lf 104465416306736) (lf 14967070879) (lf 14967070879)) (lf 3490145)) (node (node (lf 10805715081) (lf 1144037459110920246) (lf 10805715081) (lf 10805715081)) (node (lf 17047216286) (lf 1130507970812559392) (lf 17047216286) (lf 17047216286)) (lf 66528037642343) (lf 1035913685262712860)) (node (node (lf 1946378253) (lf 139646433312826) (lf 1946378253) (lf 1946378253)) (node (lf 58829979639883) (lf 1130531063375659082) (lf 58829979639883) (lf 58829979639883)) (lf 2023603) (lf 1008892084880637976)) (node (node (lf 1315075282931302404) (lf 1144034160575987784) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14967054535) (lf 7231979442191768993812) (lf 14967054535) (lf 14967054535)) (lf 3162391) (lf 1035913683047727132))) (node (node (node (lf 1155211) (lf 1080958476085690412) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1130507969470382092) (lf 1450033) (lf 1450033)) (node (lf 6913040483) (lf 8560199081786545356862) (lf 6913040483) (lf 6913040483)) (lf 3408241)) (node (node (lf 46731190542357) (lf 125351036977210) (lf 46731190542357) (lf 46731190542357)) (node (lf 15235326147) (lf 1130525563267301412) (lf 15235326147) (lf 15235326147)) (lf 16175177957) (lf 9328656438)) (node (node (lf 6375612447) (lf 112157300195392) (lf 6375612447) (lf 6375612447)) (node (lf 130305886822541) (lf 84671522357256) (lf 130305886822541) (lf 130305886822541)) (lf 2089207) (lf 4295442456)) (node (node (lf 1368103) (lf 9371972922318135263308) (lf 1368103) (lf 1368103)) (node (lf 53332287332377) (lf 7231979443291280621590) (lf 53332287332377) (lf 53332287332377)) (lf 3162407) (lf 918820090991345692))))))
set_option maxRecDepth 524288 in
private def p22001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c42c881a102ee03740718155039a01ec08b85df0bca1a6c33b85f30bae18140d980ab0412119c2c6808102a6007c2c5838d0a360324232826f19e22dba6fbc55d120534ae00880ab1a5616ba696caf3162e020c6964df596460f8c5924df39be62b5212ac1d504a937ce15d8b289be30db45974def81de3692317c6250c5d095e03f8257047937b62c5838d1b3a2c541378deb8a8a14ca6b7cd6f015537a62e980aa9b7b034c0668ad91b7a29e26f3cb1705762caa6f2c08303ad09560418255047d376e0938dda9bc736842e54de181d2045a6efc07b046537566ea80aa9bbb163c1338265136b09a4120486b8bb202ac1c883951b2e2b9230fc69f0c3d17d602d80d302f606c408b89b50be9053e040858d029e164467580f102ee021c67e886b1516376e0968aa284e3194c2e741d783ae09c41204dd98ca616d26ebccfd0b1603140cb8533156e166455d4d239a4606d26eac6770bad33961d4840519c916ee2dd86449ba715c42c246498d3e1922349c6950d2537462ec80aa9b9f2b1c67e8aac8c831a7c3204dc79a66371a6d9c58b0b1e36ca6e6c53b043e2d126e3cdc7168137261208b189b8f372c2aecdc91b8e15726e5cdc9120522462c5885911220b4c4224dc98b16372416682d3137d37262c588ef059e22ea6e3c2d11149371629c852e9b87084410b8af5048a2caa6e0cd97167d36fe040823f047a00ac0618cea9b7b062c0b34cfd832633f269dc0810b1a34ea6ddc0810b1a00d401b8a7f152e34ee078816902a129be06d8d3a90d704a40938a8d02ce29ba350c6a30d4221aa65ecac309ee2b32529ccbd14a536e62c5858f074a153c2994db78ac215642c585370a6613c42684db5818a36ce29b85331b6313c42a74d9b872a0e446cd4cf3816202dc6794a8f951e04945524da580ca06640914d8d9b4a363453d4daf825201c26d6c58d163e334c58e4dab8d1a180a6d4caa91526296c6d3c127022d3696128824915e1368e2fa8da18d1a170a6c5c05f1b15367e27b8b0c9b3b16341c983971b372c346698b0a8b6301742d84d998a762d9a685c0d91a15365e2c68d9599a62d4a6c9c0d701aa29526c8c58b1366186c28a89be8b6302ac2ea85b10bc6047a6c7c0631a1536361228a769b1700dc0384d89961a12dc5a84d878d3a172267cccf9050d361625b8b529b0716345608acd096e334c5654d8183de09826bfcb5307d62d926beca8107d62a1a6bdc2b9127535e628a850f144d359e6b38d6c9aef01ec02f81cd1aaa08d43008d758d3a18326b9ccd316b135c62888a229adf174434d85c69adb01fc02380a09ad7162c4ac851112a535a62c68a2112aa04e44174d6780ca359603a8d638b22011c02481749ac30e4c1cb8b509abf175405545ad815617442ea85ad0b6216fc3158005800a01ca6aec68d0c55356e02f8061161535661028d57838e09026aac1cd0409354e25b8d5185e60ce26a7c02b048135360b38adc9a9716341c98397165e334c5964d498092332a67ec08119f9351e6698b549a8b2b2c6698acc9a8701c4000811685130a240554615811a0a142e4869d0c2935062db80aa936b1a342f1461b8b16270c4dd8519136916de2f1868d0ba90a262ec82890b6e186a002c0050669182e2c6828519f6184c003805d00c216b45548ab10c16334c11a84f7156534fe03c807b158534f606a8a669a7701fc0b58cf29a731a6c2ef4d3780fe05540ab80a1009a2a3a67ac05d0072034c0948af780e202ac67a85be94af2bdc52b834515f134d625683389a67162c16e4d0f9a1e17fa0b3c1671a4134c634d85fe9a5f099c696c1d5048134ae34e85d29a53162c693c26d05c1349606b81b11a4702ac67a85f29a431634040814e9a3f162c0c782e09a3b02ac2ea8d1b8b6234662f181189a2f080c68ac5e50cee1812689c11700e234462ef8d0f8d3616fa2eec69d0bb9343606b8cfa9a17011c03a4d098bce07341018d078b6e181a682ccd307ed340e352866f8d3e19ba680c607015616dc2ec4cfd8b1a33f267fc1cd040533f607b815299f70a1467cc0ab19ef184c67ac69b0ba133ce02680a099e316341ca839116ae334c5b04681816202cc17245b98b721a02677c0d900e933b62b8859d1956160a675c58d19d302040a94caf8ae232ba673c5630ab20cfc1d083f085bf1a942ce42dd85be030c16e4cdb880e13ac66d4ce58782338e32285870b7716ec34c45bd99be16f43504ce18ae6138c2c1486b8ae2167a2dec5bd0d1e161a42ac86b057e215266fc5790b3d1876351861c8d131a242ab45ed8b7617b231fc63f0c8f1a8c3234cdd805600b42474cdb8b0633662348cd78d261a5432d4cd5802e00b41914cd3810a0e6c180836c99a312ec2b6434797462e9c1a38b9e999f17fc34d8612999b162c2ca4ccb80c6037c03a4cc98cee1792663c4bb098215b2662c0bb018200c21f7c58107de01a41cd833e998710cc1c34cc18ab6159c1f841c588660e2a0dfc1c5016206fa65fc5090b2915762c5895e87eb0fd42ae83ee997b29942098a6a997707dc2554cb98aea102c2c34cb78876165265ac6910ccb1a7c3324cb38a1210cc2ca441b86ba106a658c57109a2135426b850d195f1614656c59d19571a3c654c6a30d41202e2ba85868fef202c15f82c70fed202e40582c31209329e1d783b1006132960eb8271041d) (ReplayFast.packedGroup 6 0x179c08f4cf39686347c57448df8c420cdc00288df19e634145b24d1b82f20314061858d1a36081c30386530bb202ac1af851d16ba2dbc6698db69a370314061858b095a146429b8b6e84e301e406180b700b60aec09c8b25048208f412b81c704862a1c10180cd006a023413886069a0b0ab40c880e902f2016c08f85e50cee181468a4cf395a6064455e48df855a237c577c005159d237e1658111000a10f40cf8e0502f2162c03c80e9088e0b3c09c87e5036e1df446f843f0b6201bc466444781d201e40bc858b1156111c2d8877300de225a310c33702220014061858d0ab2158c5608ad91a3e06445838b1315de188457bc58d0b16381416682d112812bbe19b8ad903222c4c0618d1f160e001456080c5016e16345778b03048200bc1b68b0d082622ce2c6858b1166267c16988fa95df0cdc56c81911626030c0888d1f160e0014560858d0ab2158c15d88fb0c43104c6828b0c8c33104c4cf43379a660cda2e6c05b1aad0cde0bc861915ee186400283370252034c0bc80c300b62b0458380e91bc217342fa85e314f205540ab868d152218846798aef16060b5615d82d48c3300146cd8ac1160e056c30c4aef8486016c12b8259160a2bbc01c828500e2368430b46198b9a29e40028ac1066e04a40698179018602dc02d81b1152e17dc15d86771606186411e825704860a1458245cd800a2b0403c83370252034c0bc80c3016e016c0ac81b1152e17dc15d86771606173411e8243006a023254bc0e900f22a5a19bc58b066e0b746cd8d1a9b5f030c05b81c7039a37226cdc2ad1681346e2c5833705ba04a458382cd05a21e2a54bc13d1a3617c219bc12901a600140bc805b066e2b0403c8de10bca19dc2eb8a970155355e01c80709a8700d46a14a97818a030c2c685610ab2162c6ce8a97162a2c4c29b819d160e3814175855d06be2c145868ded19a6134257bc12915ed354625685369a8705640464af781a6344a313c53716710cde09480d302f2344a0e9ca751a762a32004c0d315cd001600280090316065c0bc80c5018602f405b805b0b1a074c5898ae91bca034c0948b2500f6084457f803919ea01c42df869b0c4e2bdc5ae8cd306da2d5401782ef05f6083c5a684ad068a0cda57bc0c50186162c1c7839316aa2dbc2e4c4c90a6d074e004818b032a05e406280c3016e016c2c681d31b7a2c1c56c8a9716022bdc5818dbf0482090c015802f02a20db40aa8b0d00fa37a434e85c9011a29e412b8b051a6b0bac67d4af780122c0454b800503162b640948dbd02f2016c03d8af6960300d401b8a791a762a4254bc58d1b35074e06280c30b16074c1cc839519e214dc2648b5283a72a5c01c81d30c4e1a6c2df8de5000a062c02d8b0115b6034c6d74b0183a618ac34685d5031605e402d806b00f602ac0698d93042e2b7254bc1d30c561a342ea818b02f2016c1088ab915ae01ec06980aa94af0bac14541d383a62a5c10880c5016e016c035858d15f6334c1b68af905de0bec52b8332957337941088af0952f016c0e98de5018a02dc2c68ab9163e36b410f836d152e2c9a575c0c5018602f405b858d167e334c1b68b3d005e0bbc69a820e957301ec0e98005031605e406280b700b6163467a8ae5043e334c1b68aeb15c62a5e177834b0665074e6f280051b8e062c0bc807d03a613dc56d821119ea2bc20e9c05b152e074c2568d51155e13241088af8955f084458041d3818a030c05e858b041e14dc0e98b00952f01f4002818b02f20314061858b152e14dc03e805b095a35442648cf515c52a5e67a8aec800b00246e3818b032e33f40bc805b154e2a8c55b8de501a636ec554807b015617442ea869b0d1a16fc3158a97156613dc0028aba952f031406180bd016e016c2c68cd306da2ac401782ef05f6083c55784ad10d70d1419a4005818a030c02d858b0a6e132437e84ad15622ae41a580048dfb0314061858b097e14da004c18b032e33f40bc80c300b62a5c0048aa3156e034c6dd86fd1bfa02ac2ea868d0c06030c05b8cff0406355c55446fd99fa06540048aad03162a8c0698a971b8e016c55582eb0dfa375a004c18b00d6002443580d31b262b72435ca970316065c67e817900b6344c6ed8129151a2ba469d8a7500ee3454303865310d5345606180b719fe080c6ab8ada9a27016c6a186530c0e080c00580031a25002654b818b032e05e406180b700b634540048ae90252350c329860719fe080c6ab8b249a87016c2e285e71a85345654b818b02f2030c02d80d3019a29d469d8257151a2b6c09380e519fe345408b4009952e05e406280c300b6162c70086770bae18141018207001212b405585371c0f0e646784e01952e38040c58ae69c0b16342c588d9059e2272701cae519a62b8a700c5e502f2016c094811c85b302ac16c85d70cee188a54bca971c01375e67e818b1546065455682eb032e2adc6dd81790186162c0558cfb0ba2090c34d8dbf0c262aa414582310a72375c4844e0199fa2ad26fec07b00ee2aa412b8a709b7716341c883951566334c5584a978316065402d82ad1b762b7c069812900e216fc34d85d10bbe06540c58adf025205e402d8dfd152e039408c4dff872202aa6fec19503162b7c0698197168605e402d8d3b14fe01dc0558dfb87220e546e04df996560ab4555451b82f634842c6808102a6)) (q (ReplayFast.packedGroup 6 0x1408f8de51a7e05e402d8cf88263047c6f2858f04e221ac699854902620854130444b9ac22d5c1c78b60826314e4002811f1bca34fc0bc805b0b8604a4098861714fe2244122844a94ff37d455446179686066c55645c38a72001408f8de51a7e05e402d85c314fe2b2430b8249168222462c582eb088e224414488750a3a2b5230bc5910342001404381730336047c6f2817900b6162c5618b191552056417580e9152e17d4169880e8b87016c01c80710b861a3430b828714ae091458c4ac9823e379400281790162016c53f819b15922a9457a8abf14ee34dc57882bb152d2b2610a811e94ff085457f486b823e163c16c46fd8ba202aa225c11f0896066c1088afe889704a41088aa4888f0bac15d884884e3047c2c78271073233c416cc6fd0a9d09c629c8005023e379469f817900b634cc10880ab19f2174434d861314ae2c641228af4823f2c3c16c8b65018a030c2c584470a6e12b4138818d000a05e405b805b0b1a047c55e80d3066e112c120802f038e0db4310807d1599112e69f8ac3039a188219bc58d07220e546a2411f84e2063408f8ae6827f030c05b81c7039a36ea08fc079023e0314061858b088e14dc2568179016e016c2c685610ab2034c19b84d709a20cb4669886b038e002c00181cd048236b41c88413015617442e985d50bae1a6c34e868d0cee16fc2f786030ca201c40a1813f040e0b4c0d3844a90d7188430cc39116b10cde0698079023e03142c580c3088e14cc29c817900b60cdc435861901560bac67b828a90d70314061858b0a6e02dc1c8839510d60bac6de81c7039a09046d6486b966e12f45964619888e2cc419bc33716cd047e06280c30b16111c29b84ad04e206340cc82d9023e05e402d8dcf15be36bc5a1807901a637ec310444796d22bbc138819905b200142c6844716262d0c5698619164a0aec4358393072e29ce6a38b5c90d7186459281cd000a2b4c03c8179018a02dc02d858d0156174c2ea869d0d1a1834315823909ee2d74669836d16aa0bbc17d84b70e5721ac5a64619800a2b4c03c8179018a030c05e80b700b61634120802f038e0db45ae83930c4212b425b833f16a9111e5778271031a06640bc805b0b1a162c1cc8a73088e1cac03c80ab0baa1a343158d0114fe2b645838b0d160a166430c4a7f94fe06640c680c3016e16342c581c7039236bc1208d2d0b322b6c58f861985d6186253fc39902f2016c03c80ab0bae19dc32885d10d36184c0cc818d0c42346c2cc8a7f15922b942098af69a370e640bc80c3016e2cfc58c8b2b082608f412182870a2a113a53fc59915920bac53f8af6959301e41cc858d0b16267c6c88a7f88262cba395c271033206341cc800502f2030c05b858b15822b1c55e8ac51586166417582410e56071c6c8444784e206640c68a73073200140bc807b088e2b045638abd158a07341758d9094e70e64577800502f2031405b805b0b1a29fc6e38ac114e634fc5618cbd015613dc669836d0baa360c56582ef05f61a34564862b10d529ce0028179018a030c05e80b700b6090412b802f038e29cc03b8621095a12dc19f8aca94ff0e645778271031a06640bc805b00f202ac2ea85d70d1a19dc3158651088e340453f8adf15ca1664209844e94ff0e64577817900b601e405585d50d1a18ac2238d010bae19dc32885d10d36171c1388199018602dc53f85991a36104c58f823d04ae090c6a18a8294ff01e406180b7163208f412b82431a8629fa68dc179089d340606280c3016e016c2c6835906da00bc17782fb04822c6c5818d051b59111e1cc8aef02f2016c03c80ab0bae19dc3118271031a06642c685610ab2111c66984d51a01341625b886a9a0309c40c68199073205e402d80790156175c33b8623088e162c5a08599057625646cb88df896e2c3a223c1790b1a237c6808447167d34062cc82bb05d20b5a46fc58d11be2b7a679c4f712752bbe138818d0011237e57282bb09ee104c49d46219a020812223c41309ee35ea19bc0c50186162c6f542d9833609c655a811f866e188446f811f05b20ab457782cb02220014682819f088e09c24ccc58d07260e5c7014271966a22cc138889485b30cdc31088df023e0ab4577805b01aa266416c8d0519e62dba682cd0515dd33ce03c858d0b1633cc59282bb113a22ac68d88a499e705e406280c3016e1634120823d005e090c1b68cfb07262d7216cc05b055a03544cc8aef00f205e45b4859907320b62667c2430479266606280c30b1614dc29984ad0a72333c10344478b16111c45988c1027211043eb81b71169111e2c684471139047e0028d33158e0cdc3108daf0222030c6d08cf311be016c08f8d57168e26646fc80d51b792666062858b018614cc29b80b70b1a15842ac854509a2334c59f841311f62664149823d10ce08c458c4d57800a2b1c03c8daf022205e4061805b0b1a0e646c88df91b92081430386530bb218b40558d57019a2cfc53f841304ae266427b8b189b9312c41148b449b23016c06a80ab0ba2175434d868d0c26180c14582050a72143c2568d909b7b0314061858b0a6e14cc2568539040a333e667828a9b77090456d4da18322067456f48df91be366e6998b409aaf031405b858d19a60db459e82ef072a0ce2343c2c7027d179e34f86870aad047e6d780e902f2016c10186070ca6) (q (ReplayFast.packedGroup 6 0x143c4b1858f0452151a049c0050b16024c09d8de5163209dc172413b82f2024c5b485ad010a381c0c180790b1a2c8430580c704e609a41b6886b160e2cac17d84b701aa04ec59d460b964205e45b485ad14fe16340428241005e0dac1b7823d04861564669856109aa381c0c1807900b6163c05585d10d36171c5398a8506f2095c04f854b1066182c6b48d85161d182e28885151ad604e441640938b5a02140bc8e07030601e402d858d0126031c1b682fb0d0e3794135872b16362c5c01d834501aa182a343c5ad010a163404980c706da00bc3438269047e2ab406a8b30955b05e42ac858d0b5a334c2b084d5010a0db417d83691c0e060c03c805b0156174434d85bf04721664419c5910b16163c1c5854b013e20cc09c895f12b2143c4b148338b1620ca11cc05b16ae08e45a7468782f21a1c594409394fe024c54bcde5164129fe06a80cd16422cc412b8a84812705e42ac858d0b5a334c2b084d5010a381c0c1807900b6162c2c780ab0ba21a6c2e38b690b321a1c11e8241048600bc1b5836f012604e44af89590a1e258c2a58257150a29ce01a809081270dbc121805b0156174434d85c70ab2158426a858b0b1e024c5428257013e152c419c83b106e143c41946878b3205e42ac858d0b5a334c2b084d50b161cac58184b7056e2562327c58b12be15842ac89630436143c265895882f305e45b245f18a5a14e41238cf8857303540668a7c82f305e413780c70172104c0c1807900b616345ac8cd306da0bec5988b53169203541ca82b882770d1409d4179800a16442c6858f0b5a02141cf836906da008c0bc44478492111a0bcc0c905f605e41c545ad88262d62227c539051505e606e8db28263020c13a8241005e16341cf836c823f14dc037c4ad0c41002613a8b20800b0014567811f018a030c2c68009031e06442d68d9714e60b64227806f16862d745b782bb19e501be2278a730b5a365c004818f0b1a162c327893b128201bc2cc868680df193c0bc8005023e379469f8a73001206340c7844f0186031409885ad05b229bc2f8868d0bc62aec074805b0b1a0464037890e8c9f00240c7844f05762d02227c0c3018a047c09885ad05b237945948009031e2c640c88b250b32063455480e914e6029c0bc805b0b1a162c227864f13be1a340378d1894e716b46cb8b590012104c0c88b6485b30b645a945ad8b5a0026004813094df2aec5a380e90576050a2edc5db0155270e55b84131565224655d8393156521ae2c68b3d1686334c2098b3e8e5736b42098b248d0f13dc59f46278b32113a2d6c18d032216b230bc21b0a8d182e05585d10d3616fc03945f5824e04622e4c05b02520462098c131042e047a2e1cdc7197a2b5215cc2b9015516b619685178ab2158c1fb42b98ba21a6c2df805b047300ec1a28072842b0e5c5b44131826208546998b2a842b047c09880c50186162c2c782391a96085459c4239823e37940988b17000a2b1415d8d3f02f20314061805b0b1a02ac2e9869d0bde183415c8b2d19a62cbc16c8b39046f13dc11c823700160b2409e42d98b16172216bc2bb001a003c0a1836104710ae6002811f1bca34fc098817900b602ac2ea868d0c56031405b858d05722cdc1a582d7066a0bbc1798df085af0314061858b095a12bc31342b9843e047a098c11f018a030c2c5858f0262085616c85328277016c2d641318262001408f8de51a7e05e402d8d33042a368456f8ac7168e2c645a1818d0a2e2ab405580e90ba604ec34e84130bde0ae40a14215842a047c6f28131000a34fc0bc805b0b16185c28b80ab05ae175455e8adb0d1a0aec48489030c5613dc2e145178726145a16bc1910262047c6f282150c2e001469f817900b602ac2e8869b0c260b5c2cc8b25042217d457f42d7800a047c6f28d3f02f2016c05585d70cee188c0c6821505ae182c55482bb1541182e002811f1bca34fc0bc805b0156175c33b8623042a0b5c2e8869b0c2616fc0c681310c2e163c3058ab9042200e4130828500e236340938a6f1525182e002811f1bca34fc0bc8dc70462182a30bc005023e379469f817900b62bb4594819116de33c405585d10d36184c55785f5848a0a1210ac05b000a047c0988d3305ce08522e1c517018a02dc02d858d0b3214642e1819115ca334c1b68ae305de0bec19a834515c1170e06280b700b616345ae8cd306da2d5417782fb0e55145e2c6899907320e5c0c88a7284e3334c5ae42159bca34fc0bc8da115be2b1c5a1818d1bf62ab405580e90ba61a742f7813b08261a1a09dc1791bf602ac2ea868d0c562baa098c11f018a030c2c581310a6634cc09d821505d637345a34215826203142c580c30a6634cc09d821516d2001408f8de51a7e05e402d8cfb0b16144c28b89be842b03142c580c30a66047c6f28271168e2c6429d8245168a085457a42718502372c14080c50b16030c299811f1bca09c44848511165209145574271818a162c0618533000a047c6f28df3046214ec10f8b268277047c062858b018604c42998d331bca00142c682710b86270c4cd8905137608c45948ac31632166409d813905a62c940cd8aa9025217d22e1cde505d6370c58c4271823e3794062858b018604c42998d33000a05e402d82711a7e162c14489c3120a26ec28e8df3168d09c61758b4704e20e4c1cb8dc084e3) (ReplayFast.packedGroup 6 0x2406580d5019a2cc40c182bb150a01fc053825705ae365c11b42d989ee229211bc257087a2d4c5ac872b161e01a41568237114a13dc5b4425787422d4a053c0930012034c0668a8500fe035459881830576032c002858d0ac215642c5832d014e119416b81d704ae2da426a836915ce2c3c1bc8471096e0d6c48a42d780ce09ac06440a781260e740534257865a075c09bcb5916d213dc09b4183950a060c59041d78ac215642c582e6814f002406680d5014e024c02d83a5001e2d645988a8505e6060c59082bb09ee04dc0eb869d0c52095c33c833484af0354598834b0c9d075e2f7860d03ad04de19685610ab2095c5874009826e365c16c858d0126162c0028137073a1194004858f072e2da41998279038a0b5a199c0850b1a0e741b682fb05de00b4011833286b70d241a28b4a866701e4002805b161e2d240e6803b068a01cc2df869b0b560044074812315690b662c68093026e0e74042836d05f60bbc0c0807900b602ac2ea868d0c560b646cb41c5810a16341b682fb00460da42c7826b019203740e242d980b60ccc1a28b48826f2d64004813705760d7c6fb423985d6240a11bc5610ab2162c13785330a6e09b411c413780120604049807900b602ac2e985d50d3a1a342f7860d0bc604dc11b81d716a20fac55980e907be04640958b5a846f04dc03c818100b602ac2ea868d0bc6024c11b835b14ae162c13c853705b212fc6dc435b80b62d5c1ad83df01d204640958b6a85b309ac16c4a57812601e40c0805b0156175434685e3087a21ac4b1c2cb0e5735fc55a406f80b601ba1adcb5707d62aea165c18100f20d6a08fc05b0b16047a11bc3a1074a2d5a09bc00900f2060402d80ab0ba61a742f7860d026e2d640ebc2bb030201e411b41378126162c2c781d7026e0b2c5b083a50a7309e416bc5330a6e12fc2a742cb8e5609e45b4413783ae002403c818100b602ac2ea868d0c06174c34e860d057604dc5868b2f039a08cc6aa824509662bec1128b5e826f002403c818100b602ac2ea868d0c56174c34e860d0bde174434d8613045e0b2c04980050b1a162c16b800f026e119413e833306720d24256852d0a722cc45b1847114ae2b9a0ebc1d704d62d64395c00900f2060402d80ab0baa1a3431585d30d3a18342f7809305ae04da0ebc32d012615842ac858b03ae2d841d282e784de14cc29b82398a8a13420ebc00900f2060402d80ab0baa1a3431585d30d3a18342f7809305ae04dc1378b68826f016c2c5800f067212b429b8b68801f0e945b440098302024c03c8009001e2c8409882151b2d003e2c6839d010a0db417d82ef19a6016c59081d7026202ac2e885d50d361a342df862b04722d4c02d833306720d1425b8b0880130024007839316b1003e54b80090302024c3958137001e024c0c0807900b602ac2ea868d0bc60b9c435c05b16160fac55380e907be04640958b1085cf020c02d80ab0baa1a342f185d10d36184c165886b017e2d4c1f583df12c629cc11f824305ce0a12539c5d50d1a180c02d802f038e08142568ce692c7016c6fc8b33155604ac08e486b810600142c8858d0b16163c11e8241048600840e381d504ce21ac1d0846501920f7c06d847a90d7174434d85f915f200e40ef400f80f2060402d80ab0baa1a34301862b065a21ac5868d89040a003c19c486b80f22c3c179805b01561754346813b8c5621aa09bc08300f2016c0558093000a09a412a8183047a09041218021038e04dc136813b16a109b62c8858d0b160e8423280c907be038423d413b8ba61a742d785d10d36171c03c805b15f22a0401c813a826f01e402d80ab0ba61a742d785d10d36171c4b1803904da2c3453c82f3026d09b602d826c92c7174c34e85af0ba21a6c2e3807900b62bec53b82f3006a04de09b808c8e5701e40c0805b01561754346862b163e2c0c4b18b1d07d61caa4b1c05b1aa521ae25b83388013024c5b48a97000a0e940c085ad0012185c1f583df0d0e2c0c5918aa9106704ac416c2ad1a25185e5a9838f16b1002600285ad074a060403c805b0b1602ac2ea868d0c56180c004882d163a185c13a8d50905b0e940c0807907d61a1c581872b86b62aa2343c58b0b1e09d42998537097a153a30bc05b16162c7404182751ab100262c583a500b62d641798339095a002429b45ad8b1a162c1d284650b2215842ac826f0a6614dc2a284d100d20f7c23d80e10192020c590435b81d20ab42d8426d896e188212bc4d5096e254a0c1c26904ad05e60028d288127024c5b2413b94e602341ad8137826e0042049c179012616b409d8d9b030601e415d858d19a609b406a8b690b322cc430b858d19a62d4c06a8b310cf312bc327c21b16cd185e2b085590b16256410d84ca84db09b45b485990b16163c2a58b3112c6087c6cc426d9c0e016c05585d90ca619e42c68cd30b16163c5b4859912be09b4287861712c509b629085390c9d04ee04985ad02f21a1c09d872b01aa2d041368b308e5705e42d680930d0e04ec042858d018e0db417d82ef1c0e060c03c805b01561754346862b1a6605e45b4805b10d62c1c6828b3a8d0f1a1c002858b05ca2d02343c1790b5a024c09dc2bb16d216642c5895f0ab21634669856109aa256428789630b1e04ec2a5460b85f603741c5413b8b32162c4af85590b1a334c2b084d512b2)))) (q (q (ReplayFast.packedGroup 6 0xab467f40dd8b1a0204002815301e233f45498aa901ba2c0a0a7c32d1b6d046e0c18b0f156a2a7406ec1271b15003e5a081c5000a16442c6858f001e046c6f2826b01ba0e34042836906da182c16b411b801e0024002858d029e046c0428cd306da2b2c01681528237053c0e2800f1b8e001402d858d04aa020467e815301ba007c01680e301e209a4177844b09ee2c345a88ab31536073415681270236179433b8605041212b419f444b99fa2c7c554818504e10bbe02d8abb16522c540c282ad1a12032a138c58d010200140a980f101c633f46e3805b00fa0e4c27b8b0315262aa409382ad022e179433b85d70156034c0668adb02ce29ea12ac009000a2b2c1c68069010609a411e82910191053e0e2800f0012001402d858d029e0d64042836d005e00b41778ceb15aa2b046c18397067218b43298607136a002402d8d551585053e007858d0b1600141388465065a07146e385590ac6095467e80dd07e609a42388183029e2d6427b8b20829f00140a78cfd1b8e016c55d8b29162a2bb4156851a84ab0cb4225800900b62b545608acd071a12dc179825506722afc31681c90ca6181c10240dd8b22163406e438d8012170a007c217001d01ae0048ace801f00240078051018e02ec0e280050b1a09c45678cfd02a600ac07180f1048236540c1806a801f031c05d80091b8e00142c6800f073a2b3c5ac815309ee00ac1208b2084e3156419680090ac609c2035c38d1b8e016c035807b0156175434685e3019613dc5868ab304de2a6a065c05b15762a7c1378b1480d70e3406380bb00b601ac0658b03155201f415680ab0b6e36a2199c18515762acc14ac4f7155109be1568da6838b09bc00480050b2216340e2828b801215642b183a5074609c65678cfd07ed071656780dd810234840a9801f01e2037406441838012001406980cd15ce2a140b38ace82f300dc08fc12700e1037606e80e102ed032e00480050b1a2b3458f8d4f02a501460c28189156e33f4569400980a203545988179000a002402880d5019a032c2c685610ab2162c5988b4116d2060c15d81d7127625045b284f70a322d6449c8cd3073a071426a40cb80a2033406a80cb001200142c68b3116822a140c1826f057601fc38680c9042e0e8c08f826f0b1a15842ac8b0f0a8a24e411484d080a334cc02842578b1e36c2028c05104ad050e17588fa814f05540dd4051828601441c680a7001216345a0833505762c3c1388b5319a62d641c8872b055a2272138c0a700a20e3419a838f072a2d641998b6484db2bdc45941438286095e028858d16d20e5c1c98d7316a5050e02880a71642039e1c681310d0e185a028cd331682039c02880a700120aec2c5858d128224ec2c7854b04da2da2073ca9704ad01462d6807900b612fc12b80ab0ba61a7430685ef152e2d04053800900f2163415d870f0286050400580e702aa08cc1218249048a2a745428afd066a014405a80a084af16b425f807900b60a5405585d10ba6175434d869d0d1a184c2f7860304e2095c5a080090b1a0aec49d8d970516367c58a428b8b5a01e400482bb0286038c2c6870d0b162504002805b1aaa0a2c0918a6e84af2d0413885ad00f2016c14a80ab0bae19dc32885d50d1a178c0048257162a21ac22742578b5a01e402d8295097e029c00482568517163428c8515051624ea12bc58d0b16163c590854b16d216ac2568d7904ad16ae04180ab0ba21a6c3098621038e2bdc11f8243050909c614a80a7001209c2227c627162509c62ac8561065a13542c6858b0b1e2c3c2a58b69096e09c451042958b5a01e402d85ab0156174434d8613052a047c25f80090b162c3c5a081cd00de14b457b844e8b5b06045a042958b5612fc03c805b161e2d040e68181052a188412284b315fa08945b345ab897e2c845a0808304ea08f40c08243052912fe0538b3085170b3c145429580f2016c0048af719f509c66b88a1e84db144449e42578b1a162c5148a250a32288210ac4ad1b8907162c6858b16ca2d640e2846483af16342c582bb0b32250208fc3a316a5029e10b80050b16349c5a08009000a16342c580a7071a047c136821516a6334c1f5889116d2367415688d90a3a235a08fc38d0b1a047c7038b6f072e0e4c13884be823f0e342c681d719a618645b240a78302002403c800500b6047c12b826d01561754346862b0bc62da4053886b023e095c0c0807900b60014004826d01561754346862b16d2029c21e896284af00242c685610ab2162c1d083a5001e095c58784d5096e24e451182cf132d047e0c0807900b616ac08f80ab0bae19dc3288b6916ca06040048626823f00142c581d704de14cc0348295161e2c840e6811e8b570604004807900b616342c580bb018e16ac05585d10d3617e45b28b690b32250415d8b2103060954120823d006a2bf40e3824303bd16ae063818100f2016c1cf83a316b22c3c5a982f301561754346862b067215162c584ad096614bc2a28b668a7302141b4426d8b1a075c137806904da16b415d870e897f16342b085590b162d545ab84d50b32288c4a08a270e7a143c15d8a29163a09a414ac083047a0a54064435b87be11ea170c27b05c10cd62c5858f0a71029e05382ef05e62d64173c58d046f02141b640a7872e016c46f8338801300246cd40939ad62552004c093000a) (q (ReplayFast.packedGroup 6 0x242209dcb150273017c67d411f960a37e417481c680df09b42c58139059e047c04f88d080a301440378ad915b62bb455182ad02f101be136818100f20bac06b8dcb06be01bc02e80ab0bae19dc311813b09ee0814581413b83022c5459482ad05a9039e08d800f030200140738a65161a2cbc5b08ae500be0bac09d81b516ba060c5978ae501ae01e42c8858d0b162a0c0b9813d02b2031c407880908ca14742338d22836b0014532806316c216442c6858b0b32267c4848139101e358c677817282772cbc57282eb16c2162c2c78b1f0576240c48485110a962412073c11b001e039c598814f027606d45734205855a071e15b8894836b2c3c0da8183030201e406b805f072602ac2ea868d0c5600141658a5107d6354c53141b5800a29b40c1c0d91b1d04ee21e818100f216442c6858b02e604f4063846508ce04ec56c8aed133229d402f80d101560b2c2ea8aa30d1a0fac3158d5315c504ee0c0807905d6035c09d8a7902b21b640c1413b830201e402f818302b22a241c982cb015629c42ea8d7d0d1a0bcc09d41838b1a06d20a7c13716c9050e02f8204827b020c2c78d2f047904de209826c81cf046c007827d00a2039c09e8063028601fc06c80c907422c8415d81368287046c00780510b2205cc0a180e70b1a162c0a782bb074204de09b8b528287163c1318adb14f60bac0ac87d102830b043f3413d800a29b452d8a5509ee0aec11c40e78236003c5908209028604f40c18b1280a301446f38df6801f003c2c7811b028209d42c58db4801f163c08d8141010609d411e824103aa099c0e380db0042060403c80e701920e941d18d5b001e081c1158275010608f412180050b1629645298d3d0b56085467c4207800a08ac52e400f874615842ac858b0b1e153c00741c7828209d4041823d0486046c0c08079038e2c345978ae500be0bac06b80e719f5071e08d858f028209d42c58db50b1e020c13a823d0482075413381c70042090c0c08079000a039c10383a5019203641198a5c840f060403c8b310466036406483a31ab62c3c03c8181040e175434686030b16163c10284ad0a5e08ac2a74233800a296452a8d9300be34d20a0c141018a162c06185370a66046c12b414182822d620dac1b51012200c2fb835f1ba908262c8858f04c605cc10482bb046609542098ae9088e2a1a12ac58d11f62144175824914e908ce2c68add14fa2cd40ac84130fdd08262c68b1714f62b6c592815905d6104c4014143800a163452d8a5d14aa294c15d81428283046c0048141041216342c8858f04c60e1c59082bb16622a14124885910a20d744264189831208260238cca83af018c03a41898b1a163c1318b21057606245988b650492104c42841898b1e098c2c68a7d150e104c42882231b19050600480631a16062209ec0d900be060403c8b210576073410385d30d3a17bc3068233048635b40eb8155028204f407489c2840f2cc45738b6501ae37fa0ebc0d91acd062608d85910b1a162c2c7838702e606241d2814f88ca11ec1f1814e8313163c13185910b1a11dc59082bb16ca104c3f78921126e23ec428808b035629d20c1c41303ae2da20a7c5910b1e0e1c59082bb0306053c55a41838b1a229444e835d113105e615d82d8829f0ab4587411f8b161f943ea82cf0fad046e113800881bb35bc04840cb8faa0b443f3406b851e0322007c4d10a5d002653380059a662d04004858d19a6021400285590ac601ac67e8153005a0db41ce83f68013371c00480cb1bca0e3467e833316b200240658de5071a1634040800502a603c4007818319fa016c03e80dd023602aa06ecdc71bca01bc02d85d10d3616fc06e84f702f22a4a06ec5d10d3616fc02d8179153d032e0358cfd0196061455a40cb801e01ac2c68081000a054c078818319fa09ac004800f00d60374065811b87262da2065cdbf00fa1634040800502a603c4071818319fa016c05585d10baa1a6c34685bf0bc6032c08d814f16022a9c08f8a90829f01f402d80ab0baa1a3430185d10d36184c2e382431b8e0a1c67d850f15ee1884103835d000607241568091154a0964538411b80b62aac54a826f160903762c68081000a054c07880e319fa09c4177406f852a2aea028cb2f162e13dc59c4009801e0a2c19a80dd001206140c4872a8013003c14580dd0012020467e80050b1a054c07880e300b601445538a91024e04642ef869b0b7e046a028c28b0b1a001400780dd0012020467e818302a6007c078802d00a20cfc037405185161634002800f01ba00240408cfd0306054c078814f04ea016c25680511aaa181c32985c50235053e2c5858f0a6e14cc2a784bd16160824037cab104aa2a62028ca9304aa2aa2004c009158a2b345658ac101aa01441f583df15422b440c2883280a3002456586871586073403e8ac501aa016c2c5805115a60cdc03785f081bb0a2c007833505160cb40358cfd0412003c0c1858d010200140a980f1029e09d406e826b961a2acc54d8255855a049c6894209801200142c685590b16158c0c2817d00a22a8c23281c588e20fca0c1c00501a603546a682b881bb0bcc1c7807d0b1a0204002815301e2038c67e805b015617442e985d50d361a7434685bf0b5e178c30180dd03062a9c2fa8a9083071634040800502a603c40718cfd00b6073400880371516) (ReplayFast.packedGroup 6 0x1652310c4e909ca27b230dc2c51359186626f84e309b6279a30bc6a10d1d1856272849b0c2732d42c2460380ca180a308c435081e15761d5855c8933120424c460d8c1a1cb418787328c1b0c4c185872e8c17168427d46078a7e18162dc86968c0701a41fa45ff81f233a22fec05d1a39177e1cd85de823b05ec6a0811c8bf708c42888c528b7b0b4c2de45f79952166a2fac5f5057e0b0c16081ef0fa117d62fa87e7058a07bc3e745f5858e0b240f788488be71fb416388f88be311fc24b45ef88620f422f5c57119c917961d9817881e303c40a545e38a2216722efc301029d0cae24a828b851619c2190c32100360caa2ecc04f06f20bec19145d78ad212a22eac42b075a0f4a2aac6410cca12542aa83be8ba70eb41eb45d183f60aa22e7c09f07150f561d583d48b930eac1e945c7863212a22e2c3f908e9170e24480308b6f06bc236410982120f5a2dac489090e00c22d9c3ad02a116be29380c88b5b06e40db80c88b57042c15445a984f614c22d3c40f08e9169603e807706e5168e03e807b0b31168634986708b33120427e455d82160f4a2abc04f0145151606680d51779011e02380a28a3b0ecc0a8451b832603dc0a544c78a120e2225fc0f90295045e0c282ad022d12c61d9842908a20542227cc9d072a324a225c4c3098e15b2223c4390b290c1618283030ad9109e6878142884b0bfc191442388ae11d215bc2b70c961052210c5250301107e0e485cd1a1e080a209c065033203221f7c57f08ae05f20cdc19b02450fae281826487270bfc19341b39b4606ca1c6c3270a0a330a19cc3390b7d0da6017832485b70da416d438784860292020c0d500f6092401a804086db16fc69c811886d70b7416d857f06d309ec0c043678afe06021b0c0ef02450b862d082e086bf1284193433f8c8e105219ccd3900e50cde17c8326866b344403842ff85fe0bf42b64333831e070c177c2db05ba09ec174c57f08ae060216cc0d1007e094416c406f809a05ac03742d980ee185206ec07701b90b5e02f862085ab05ec67a42cb87de0fc215dc4d7068d01ce0bd85c880b7016c039407180b601c2101c05f0405024603b8090846b01ec11a408d80ee023215cc0610671046602e8118823b017408e411780ba045a047c077011d0ade34a8688852b1a542f5428b8d2a199a144c69f0c6d0a1e34685fc850b1a6c37e42718cc2197a137c6610c8909b6330863c84d7198431942598d0619ca12bc6830c7509563418630848b1a0c33442338d4608ca120c6a30cd908fe312867a847b189432a42158d3a085211dc69d0bf508e6345855684671a142ab40118b66004210ac5af0021029603f80a4841f02141b34209810a0daa103c067041d0816041824083a7020c11d41c7810608f20dac083047d06c62c585a88313162c2d241818b16168a0bec58b0b4d05e62c6842082cf163421141538b1a10920a8c58d083d053e034833e8247019409140a380fe028a0a6c0810299052e040814a827f02040a8413d8b1a109a09dc067194904e60028a68826f0014531411f800a298208dc00514a9039e0028a5081c7001452740ab800a297a050c5050b29024e032818d024501d606a8d8a80df036c03f80a3014232cc0de40518a120982020c2350c22194c2e780a70119003e08d800f19fa00140208a65167e2cbc559821d044601745868afb055a072410186070ca6173c028818b02ce3484541815500ee0344128803f01190146007811b00820014532821d161a088c57d81c9167e33f4559805d055a080c2ff869b0c262cbc6e38ae501ae0bac44a82850462090c6df8b1e808302042c6800900c6087411180410316037c0a9801700e901065a08cfd00de002403e8dc704da0d7c1b0835d023e061402080c30162014456e8ad915ae0ab409f8d150c0e194c2ec85b5015603440e980e5012501460c28cfd00de014469d80e701ae0bac0558cfb0ba2090c34d8dbf1ada17cc0aa813680a3014409e80e305d6363467d40e394fa2bcc58b824d007e0372020ccfd00de047c040858d02a6038c078813915b22b5c54682ad0392010410180111bb2181a09cc58d0102054c0788d2102aa061467e806f01ce035c17580ab19f61744121869b1b7e17cc09bc1b1024a2a3c1228a9281cf01bc5828a9515e637e40e48d1701cd047e67e8aa315562a940be80d705d633ec12182451b7e2aa2073c0e5024a045a049c041002101be02e805f154d003e007821d0011014606b80cf14f9003e5678b4100a2003c0c8800901be018c6b281ba801f003c08d800500de29945b08b5d0b3208ac5b08b2f161a15842ac858b0b1e047a037c051001e046c002813900de04dc535822b162615842ac858b0b1e15242668b6d0a7612c430d8093059e2912037c0e700dd04e609b8b6e823f15242668b5f0a7612c452240e78106001452e80df0446039c00c80471bba08fa073c00503ae2972037c00503122972028c00f0236060403c858b01ce02dc0618051161a2cbc5b08ae500be0bac06b81b516ba066c5598dcb055a225446082bb0a3a144458f8ccf0511014607380c3016e046c00780050b16163c0a7819b04da014411e813d023e2b6452a8aed15460ab40e3855d06ba01bc11588ab0a921444453411f848609b40c080790b16047c17580d71b960d7c09d8139154e01741448511056e))) (q (ReplayFast.packedGroup 6 0x11c40948c1e808b03a407688d105ea01141a2806510661b1c602812913d9011607680a90e861d1c2718063174e03b43a380a90e86138c17a83f90ae6160c34c85ed11a21abc07486c7026609ac197806308d601145d28063022509ae3a3874309c615cc135858281530bd4074883301da03a446882f50972018c5ce82f501d201a4032858108220f1c1fb80ed0d8e23442fb84d709720fe43a384f10b121a642f6813309de135c3a387450b121a5c2dc82f10d5e018c3a08311044a15040548b848bef12e43a3806310062e9a25cc9390046004c25c83cd046512e61a28065180a1b1c0948a1e85eb234407682f50e920d2c1a485f700ce12e4625474985ea03b43a380630e921cbc3a184e30fce2eaa3a4c2f511a203b4033806309ae1f9c5c584b90bef1cbc3a144b98e8e12e425b85830d5a1a3c2fb874885eb03b43a380630e6a10045d180ed0e8e1cd420088d1068a0d2c39a82f50b11234644880ed0d8e02f4057806900ca301c09481c3184122460348063173d200e27184e909d61d0c3a088910e891f9e0768747081a1b1a1afc06900ce312217bcc9506a63262074c06901d22fa217ac69105ab19041e142af87560f5a074c1d106962fc40e880ed01d202f4057806517921b1c09488d081d307441a2834901d108ce277832681d32fbc32f806301c60194011801308a22f245f38bed06be1f9c191847117ae200c5e98bcd01a61cac07483390b9907460318b76839f07440e78232801b357c6ae82b9001a0bdc17a85b1055e0b52394c4b71abe357415c800d05ee0bd42d882af05560b562c182330d1d03b6031846705aa2ddc23382d500d2018c5cf899905aa03b4235c06308d624dc41986ab974e196e1a18b9c88d7018c1128b84852b1b442c38ce10b1215bc36584d709d21ca2076c2d501da2664235865b0d260a54099899f09ae0d0c35584b30da21b2c27485870d9215bc386499f85aa03b44cc846b0cb60a5409986930b121b4249bc063174522ae0318ba68e03121425246ab80ce018c5c58833170d12d62b3855b07e503b616a80ec85cb007c0098cb7021d0b862c4826b86ae05a6135869881db02fc05e806700ca018c5c48b7b01da2e8c20383fb0e761ab4172870081db018c5d283f910662e74178804506862e9c0768113815208a45c840a980ca018c5bd817b00ce2e240e480d7015203aa076c06300ee01e43548b7516fe069c0b486aa81d701646f48dd105ae085468384b9096a03ac07682030466044c34785830da102a60338063171201945bd80bd00b2007c0548331071e050c5d08601042a03a45bf841d19d10b56033806505c224dc4cf8833136a22ac1a28a1f01a6311c60281c90252173435485bf1a620b541988142943f20cc4f6c8d9183d22ae1fc80691156236461048ab89ae01a40328c07025222ac36849b5926e26d41a2822500d230d24dac2e1133e20cc6198225126d267e49b84d7133e0d2445589b4938708a463447338e66050a4dac99f06921b440328c09017a02bc09481c31845267e49d8999880e1024368493b80d23252397c5810e5d24e649d88331272258e1a28c9092770d4c1a8834b00d224ea49bc2e100d224dc49c835306a224ee64a80691066322a49cc069193124de1a2834b19220d24170883312430d2c65042e185c2134c47dc34b17e1134e0348be8899f134c2ad84ce85c301a41708be891bf10dc2e442e185c220b61128bd685c322cc5f7806717b203540e48065179202f446c8bd30e5605ec2e6882d0b7e2f8469882e1028612dc5f948d9817a235e05781c291a3070c5e948b384522f72455ccd90b110d7e011801306bd22761bf8594866b0394039c33500e52246276886b8b021c322e7c5090b9d214601180130a0213fc1924833879a10423f6c0c100461fb2401c0bd003e32dc0a646ad8afe1cba08ec059055a1ab408e415d90062dcc0ae8b7c900705840ab8b708fdb14041074115885a1652089c115022634aa3f3c0230026127c1934733817a01a40328c09192a0ab425b8c8105c2328a397c06900ca0eac1f946df996e1b7a396c06317011cae094812d17911ca6364870d80d2019c37ec48509a11b56662814e8c130e8c0a7451f80ba061c6e842e5855a0b945cb428380fa13dc0e682d7028635dc3048283047e147a2d3c4570b4d16b62d6868c8d471a4433284948d43148c34fc57d03011a762b985828d370c3c34ac48109291a3621a84768d170ecc0a885df07ed1a2618684e909291a1e2b885828d0b0c3c2aa468386e209b4335432b89020cac27c467b8542041415446798a1e120c27c42638a12027c131467780fe020c28381fb04c919ce0f7825e884f13ac383405b884e016a1c6c08500fe00a400a838d070519c61798d2a8cc30b04330466d9952167211cc2390cd309bc1df46678a1a16720b3c42902cd198616186d48cbf10c420785c88cab0b4c65746538902125a0b3c085010211540b3465187fe193e1d483c08c8b0214040842b0c89192e240823106ba13f2322c3ad02a518f62c981728c77140c1314637810a02041d9845d027918ce0f782648c5301fc04086278c52189c5e8815d177118a63148c0c8c630214040862d8766054a315c2bf0e5118a65e581611769189e0ab81591759076e0ae8bba83b307640ed856c8c4b07240ef45778aee1672311c43306ee) (q (ReplayFast.packedGroup 6 0x462053c0cf112201a408e8c67026e03ac0678001112200dc0348023002604ac09380e502520d7c03a85c10bba08ec1128c350392029c1938491049e078a053c0bd015e0eec0538100811b0944046413780022244067811d00d2019c095812701ca23642388c4918ce325c03a818706d903ae44880690266033c448800101fa02f4057806901d604dc20881bd08720aba09bc89100d2033c0758063026e11cc2ca889100d20004075812b024e1b441fc84d701fa1b040b2865f0d8905962c486910cca059416286ba82cb141c364869b0d9904ae0348065180d047608e8069045204ac099cc8b06a23262095c0bf015e008c0098851053214242838324825301a417b411d80d208a417b88d908e604aa075cc95069e322a067c0cf00d23082048c0e50121033e448800100ca01a460380e5025a01ce069803700e5024619c8074811f0f24191406d9bc601d2022c161019e023a01dc735080e1cea01ac023002610c417a400b8ace0f5a000c00100d2018c5cf803500020744037826b008a10f40348065001610441e383f70b0215fc048803b0e5a01b426b83f9072a0104033806300b22e245d484b70e861b2c3a586b3035a1ca2048c0c1017e14da037c06900c61aac5cf403b817a235c005c001006a01140348063001603ac5cf8063173a0d0c178803b072a024423380c1017e02f4031805903a201045c08ba7030e16540378b7504522e44076862f047a0ae422684ad096e165c5d485430a6903b603b80d10bb503ae022843d03420004048847681c701a4033858109a1024600f8013086210d408781d0808301940318b7a807710f403480650a2d0086302853c80170004002c06700c62e22000c06900ce002c624800100160014135806917d2165400f80130796043c21a84108003038c1a8800b00d2134c00081cd039200841128c34804302fc034802118b230dc12d81d28003038c1a8800b00d23264135800b008a0894114803b0b2610f4034806500b2301c6338c2108ee061c09484110d521b1c1e38001088a0fdc2bf86d28077002c0348c3518ce038c032800b00d209ac603803b06a20fe4022843d0182008c06a804101d612b427781430c02341c6c380ed0a3e0e44227820f06de0dec5e28251012103b635b86b10b121a4433785a30d69010605f80bd015e01a400980210a02140c2a187ed008103ae06080bf017a02bc03480230026008427a85050a0e083c298804183a602946498c9b18ae01045e240e3801600d40348c8a808313dc02040dd89ae138c27584e90d961b3c36484ff090a128a066c22918c9002e1a2803517ce011421e80cd06960d141ca803504d60fe4034806700ca30146238187001610441e383f70afe27b403cc05901a604a435486d1023a04cc369400b868a00d40328c0500ce311c135801f0026119c207810f02aa0a9c61981c90016307c094846a801701141a2803500ca30140c3826b00ce311c1ca83f902ca05ac1148c130a8a319403c800b065e0b5a066c34b068a324401ac26b0046004c0d9803506460f3406688fb00c6008c0098323079a2dda066c013004600d4192849f04d6018c19183cd01c60f242ca4035808a10f403480650a2e09ac076803480db0194031817f030e2de201ac04503660e5413583f900ce01940e8834b17e22f245ec8187006a2ebc1bc8beb05e608a45ee807d001703541a580590002357c0368d5d01d60ae400582010b6100d61b788b3019a00d40338bd900b2037441641b380d206cc5f442038392080a0d9c06900c604dc1358023002606ca1a3c06900ca159c2ad83f686631454168857682d305a41aa42858b760efa135c04500e310f4301400181aa0a142fe85bf000201c2099c72919d904ae0348063026e1652089c0c1017e008c1738d1f001d03a60348063068e02a61a48920808b03a402280a9026604ac1a2834902260cc46464113826604ac054834906960d140028ca1191a1654428849f02260c42095c0e9008a02a4099800500d20194011801305ee24ec1a78c8b180e0cc4112812b186a1654114849f18ce0c94284837f0d7609445e2413381520114074806900c62e7c0318ba300d2018c15d826b06822e9c0998b9c87b7185c6e94133866204cc2ca8851093e044a099c023002604ca198c02300260f3c17ac43306450b96281859481bb072412880dd01220cc42e58dab028509ae03480650ac615641f941138e5e13d2076c3cd022502a6054806301da2e92089c2e5079a0c42076c0ed0152018c074804502262e9c207806500c62dec2388b8102f600242378595054a115c22883e107b60c442b68b9d093a09ac141c60d0e620c3439b426b893a019c0318b89018202fc01180210a12140411b848f03a614cc5d084ad171e2ea4114838f05062e42089c0630046004c1a18b9d001206ca076c8910153011407480ed0152103c1a2806900ca007c0098c97180e11c40878c21054e0554069812902f6044c61a40a981d20114076826b08e20bd423780a9081e001400f8013021e0a9c0aa8595062211ae0698065180a30cc0bd81128623008c00983270a0a0c8a17ac0050046004c0d98c1e84d700140118013191e06ce1e68133864e0c8c28282e48143008c009832701420c8a089c1b30b9902a60028023003e004c05483cd064e0c8c0878505196d02a60328c8f180a) (ReplayFast.packedGroup 6 0x11602282668403121427684a483c70a4c2a741db86020e6c10741d38b1615fc2b641ab835606943dd41d18b02135206cc0d9100d073e27284e713e5042621b831b02110736000871a83670ed401841ad8526099a0d0c57905a216720c3c307046d061618480ae814315cc050867882cb137c34e416189d6160a0aec51509be33b20abc6910b1101961db856c80c7018c032414d8c8e195a09bc0ff19c904ae1cf854a8253338c1e1411d87fa0f0a08dc46d19ae162208cc6170b0d045e27784a48203144467640ed84b21a9c2ce40eb8a2a15da074c18b0191039e27984a481c70a2c24b40dd8d22160a06cc1a70f25034e0d589c081a30a4413340cf8a221952066c5790b79001626d8004818f0d2c32d40c188660e3205fc0390c4902f626d8620803f065c00f40af8876173a054c539041e0eb417d83d6814f15fc0c440a18b42161a048c56909a1023e22e85e4811b17cc15f82c3100101e6189849880eb1d743ad84010ec901ce08e81db181d01be21883d280db139c27084eb1461019e3d484df0f45018e03182ba80cb2e9c031c0a905ed016626c84e709ca27ba023c9e90c32278a022c0d9008d010e1d681788083065c07840378ada0bfc01ac48d0061008e25e8608803f0e7420e8464802710d4172400d8a5a031c297400984761802002c57308fe1a8c2c2400180ca029c002800100820d246044001800a0034000806511b22fd2000c065000a029c0008067006a00dc1a5812d00260dbc0048bf918162ecc114804500da2ff2004c013003e023c004401f80ca018c073889d0011004e09680d3069600dc03280af00ce008c009800917f2302c1928491094208a45fb8bfd039217342e08d870476007c0f18387176500f621d8176806b018c002806516f5007e0b0808c801b0014053800101fa00240808065000a018c07380a701d600260328041068a3012002c0a7001200d40028345003e00f460f8471191e061c006403d814e00141a2834b006a32440338c470002049c04880cc803f00240028001024e0fe414a869904e201cc0714011886e0f5a006c4670002001409380a706960d1400483f901ca03f41ca80cf0cbe17a4362823d0da201d4224400580c600d400480010022049400f872d08e22e9400080a7001200d40088043024a007c3968473000a01bc07e80e50cbe03a405e80af00c601640c383950b2a08a40068b910afe01e45ba8077007a03446f485b11b0e0ab40dd80d1017e02f40318155011a08941718b82801b029c1ca818700020044092803500de002400f80fd0cbe119c031805904522e4403c8b7500ee0344076823d089a165c05080a7006a00140c3800101ca0e540048011024a007c2d882ab0e5a11c41a380630cb60fe4034806700b22ea426a84b7001a1d2a050c0c1017e150c2994079815e018c00980a50a0e0a0c5ce404381fa049400f872d08e211cc03780e900d201942ca85010a0a13d42c0822507ee15ac154401f81fa02f4057841107560f5c21c81bd0e59004601a80090002004420880fd017a02bc031801f00260eac1eb8439086e10ac0de86b9029a028c0ae40118da200241fc803501ba162434b82550d1e000407e865f0d8a1aa407280a700ce018c02c835705e2010c1de80790da615c45c48ca9039e004466480cf022e167a03cc00101fa197c362830b0d860c3c364850500e310cc666403580120fe4000830900e2135c01a81250da20b8401a80d3000200dc0928334806b01c40118013006a08cc00080fd0cbe000400480a100f20fe40718cd7052902860388035000203f4011801311b2197c119403581d20024038803508220f242ca8851093e13d201ac00101fa197c01a80a082270ea41df40e387f211b4363407980c6049c5c04071814e00040388079024e038c07e80631702197c46c40e381d2008c009832706460c4443580e281d3018c089811a81c7019c03188ab01c612cc5c440e38e7203fc36f40798d5201c4184800907f2000407280a70046004c3688079064e104436281370b0e1a4434b868f0c82095409486d301c61c34365832f09c60d5c01b80e9030e06141ed40e980b204642f0821500d2019c0328c4d184a073c23883a707ed038e03c800908220c4401a85590b2901e6038800907f203a4363829500761a62038c0710002049400483f9052a1a64138869704aa1b442338411078a05ec18480a700d2019c0328469087a0e541a383f701c615fc36584e306ae01e4626407180020494363817b061200241fc80e5014e008c00986d101d20c9c36281190bd208f409b812b0b0e0e540388448826f15bc2b9870d0d9504ae0048001024a1b4407486c50d5205ec18483f901ca029c03480670b0e1a4434b868f0c82095465481290da6166c2868397099e17f436580d3095e0d5a094c06900ca15fc22b83f7074e0efa074c00101fa197a039c00101ca01ca03ac58900e30ea41424009814e00241a480e9000201c464f89c300ce312c09380d500ea16fc69882251872107c0e48732823b05840ab8bb6807709c42364009814e000407e8063126e0d045ce8009018202f403480650046004c1fa803b0646175435684648013029c49b834100c62e74000803500c6002408e403b91be00ec1fd84010e8d04762ca80fd0203197c18840eb806a1652047c02300260df404740cf830e))))) (q (q (q (ReplayFast.packedGroup 6 0x1944137869919721ba22e1c6170c021bb42e182c10dad185e2e182bf0dad17de03f80830c65170e16382c30e0501ce03985c2871307dc1004319886e0c641c445eb886a33321f5c07f01060faa0dec1bd016e02b40dd81c3086a0bcc08585f701fa17ac30b82c10c33180437645f7837a02dc05681c3037610d417980fd021617ac2fb82bf0be61c8c27287268bef06f405b80ad0376070c21a82f3021619dc07e85eb0bee185e0de80b7015a070c0dd843505e603f408582bf0bd717cc381870b0d7e1c3c2f5871919ca15cc38982e9058a148c375867708a517ae38586bf0bd61c3a309c5f30df2139437a41bd816e02b43098081070a06f2309c42f0c611836322801d00fe00a40128015004e043c21781728c17142465b46058dc60b0c38b46038abe15a42654601852617f603f80830c7504ce26b834b02650e3e1c786708bef0b0437640918abe02422f9c62b0e2d114e388871509ce1c1a141c5050505002e21b8319001614d215dc58b0afa0aea157c2af0d290d8e1b1845302a117c6283859486cf11741b3442188c210822a4c3fd080a1ef2293c5270a910cd6241850f09be0cd22f6c50f0a7917a602081508bc3155406e436980320da22eec1f30a0e1292175c57f08c605f216cc2eb05b10b9e17382fb001d0cfe1d48481062612541ae833e87a309ac20082ae8477197c218840f00a60f420efc6010476077a2e6c43907ad082e2c0820b09a200c22e5c9b912020b4c45c427584ea08122e3c30d0929170e5d88bcf02b22f522d7c5af0a810e66014832485e3052c15ac017005a0c920c6c2f1031a05c206fc0df0385083e17d820e822f0e64234405f890a045a02ec05d00be0ad2268c48b067613422dfc5bf0ede0ff43b645c1910a22241ff87708b7f102c20288828b7b145426f865482d305a42c141158b1a04522ddc45d092d16c60c5814a808710ac02145af8c0a16121cdc6650cde17c41cd81dd045e09822d3c1d90409126604f84988a6b14142e34385885214d20a4c42f029107ae28381ea87070e142c983828b3b014c66a810e8b37014c1914597858e1f82073c4ff01cd149629285ae8b0f10c42d3456f8c2e1a1a2b1c44119bd153e05980b50a65151e06180c50a65151627f84f3197607dc25285670ac215a42ad848708e60de4154883302060b8c0cd438980fe02141c44543890e0c5c2514537859e1dca24ec31f093907ae24481eb094914be0c58ce88a3f147c4e2417382ee05cc081852e8a6b11442f2412b8256003a298c317075e0f5a032c58100c914be040803087730b44167883e83ab34cc007414982920ee20c9c1d5036903de0c980f7024514b60ca8ce889db13b44888401125513b61fe84ec874309cc10242e785ce003a0a7c3a1029d05160a28171031a03ea28fc965059a23ca250c20f02a505e60a38178825704ac29c432f89420cba28bc2cf112d140617c84c689f7242411889be89db101c48644dd894a15a424384890552134e0818030898f0a7c1508030893b0c5c24e44b9818a053a24bc3b3092d12de25b879d0816274225bc40507fa1e7a1cac5710729127608584b287231274178432f920e0b4c45f4311865e0c441c88a0a896719ec154829f00610fee4ae851912ad0c7618e897713220fec4d2431d863a10041fe896c895f0b343c544a791f20b4c45844a185a20b3c45440f381e603d42b6449f816a03140e1449d832205c224cc43b098d125e2178150891f0b3c07543b9877205e2239c4350b2911c62388401080a1daa238c877081a1db2237c46f080210143d2446f93aa10343d943ed8b0213320cdc3f303360fb2235c4810d11119e2b8857511e11196117835909f9113e26e8a42889b0c1c2c1423d8ae21a44352823d0b05111618984448893115c3504445861e2732219c313061e271a20fc5810ada00d62458034841712341054315862a0f5a071c51101c510762868180823315c408c441983ce07d401840798626085403c40e389ca038a1f0c5230a8d0f6e0fa82a881c7038c33f86650cde194c125839a878b0f142c443c78b060f1665a8652877f142c2ca43b7858a211219fc33f0cc50e9e336867c873f026c01e439d826a05c2127c1dd0551038e240853f048e093c071839a81db03b41cdc48109f50e5e07e83c285ff0bfc192429586260a521caccad0b0d0e4620489d8871b0d6433c4387876a074a1bec1f7094d0dee162887886f3041c0fe82a8814b02941b7c04f02e9083e1ce820e8417082c268436d890a129a100c4ff04010d7e1d4835d07f60c2c1df837104ae190a052c17102ea036c05243558a2214f21a3c019005e0c8a197c32f06210ce61fe8401080a1e7a19ac60b0b090cbe1ff840313c10c764c3840712d10c463df87a907f61eda183c5710aea15cc47543018906143c27d42f788d2053420c42f5831e05c2179c08100fe05d2178c17102ea036c0e142e38912121436a420985f60822170c2e109ca13ac4f242e1946a13a44f842d782460fda15dc48d0ad90ae64d782c710510abe65a8582855b16042b6425b8a32096c6818576855713c42a642998c261a5214bc50d05d10a5634a828b8cd219aa143c313061e2722142c3130aa9085610a866a850712ac252831d0b8501ae14b806a84d713a434d425b8906146427c423d89ae199c2a34233850e077a10ac26f0785) (ReplayFast.packedGroup 6 0x17be16082bf10c117a642582c511e917862eb890c8bb7174c48945d7857e25a22e9c2bf12dd11164ec844513d111d622a84748a5f11741f844d38a5e05da0b0c001020e134a010c16109d600822d9c1fb04cd107621e841c8a4f149c15445b1821616ac2b585cc8b43042c2d5856b07a5155e154856b00dd14ee08585cc8a5310ac2e942f789be0bda293c56b07ad14860f785aa85ef15cc28782f6839b027c3064001839a000415f87048a2f11fc26c849486df014c1b74515974e258c64c451383be3222139c27308411406289853c89fb10e41ec44f7991231fc27b8c5089f3379413042e192c2139c48d41cf85c228dc0e78a4881d3020407443358a0a1c020accc15177e056460840fb8ace03ea0c8c47b032211d2167c5730669032e06582cf0ff5134626d8573055d06864058cab0341132e0b285a10601053e0a78cc084a3328c29d8c6882df05bc0bb842f0a59077e12881de896b15ac1d783b1083216aa10ac313042a0c6a257c55f0ad213321ccc3191239005600a8398895318a4371414f829e12d2065c0cb059f0b3c40782d30fad128e1d585ee88fb20a4273883881f703ec01a445f988635dc62842cf859e0b343f241a5835e06943f8445987661174047857f0a360fc2227c9ad057e253210dc21b1bca097a069ca2b01a620e2223c68b07c6146c2f24443895e145a21fc8ff058e1fca210c55f0aca15ac2d341538ad2157c2b2856b03b2379413a84cc808301042d88478827f052c0a940f981f204fa003c439000d057e077815e822b142408a441b8b02184a18ac43706290d8e2148362882f160426843a7885616ca1d2c57f084108ee1d5823a866706e419942e3890e0b8a181c2f906060f5a06dc0db0aad093e127849a873b0c4c1fe85e085db0bb408d438f8a06111a0aec2d302b90dce24286fd099609e416d42f78c0e161216dc3a50a650a0e1d4864f082e03f41ce425184a2290c28c8a4884a3144428a8a4083bf291c526850f149500fe0e48251007e077a0bcc45f02f109de1d3853c84af0fcc077819a847f13fc25241f184ee081a0c0c29d0bcd05462be84590a5206020a0c1410fa20afc3e74141858a0502034c0690a01052e0a5813f032e0542015c0190056043a0e0c02b005e0d1c14183268367041c08180348353014c1c941a3871610b411b838282c70b6c0be415f9bde0bac091415b859a0b4c4bc407d80fa0e3a0a6c0ad016e070207ac0f50365022e2f4862c811316d40fd832880f707ec2594077809a028a003c00703e200ee16389c4800f07c400382c312bd001e0f88007086e00ec1ae842b00ed001e0f880070586247203bc2c31281001e003843700770b0c494400788560f2c01d8007089e2874215873d0e7e0b240368886807710c401d406d83e601b201dc2c7134d001e1e4859307f20b1c01d84d7000e13a423e84a31361001e01d84e309d601dc1b9863504ae090432e84f909fa11b416482c3022e01ec0d181a9000d01de045808900ee058c161815f08da0bdc32c8443087e19bc27c84fd000f148433a823f1aea176c0038dde8077056c1b9814d0aa6160c34c8163007505360b1815f08da053420d415b8c7218d412b86930c8e19742c1846d02b6154c20d41f1906e205441e8437102e10ac40e835d03e220ac227c4e9061a120434185c683e31b9437383cb03ee01b62c984a90bae0aa2023c04700da07c427484e3145d07c60368a3b092201b422741ad8a0607c40d6428f851e149a30bc4c705510c6e189849480230c6c008461389160cec265460d8a12099a2e5c2c7057e1fba2e1c90f096f0afc4b544a9862e0c7c1e784b2884f0a8408185d08653141c25441f989d2126a05ec1f9021a0aa202fc50703e6017a02cc329084e0b44169877e808f011c05e805913e9016e01c805a80470be401141c5838a0fda188c311067312dc19c840d080e1eba2e0c93307fe251a2dfc873057e217229bc5030526360228fc5cb12b20b34475451791ca26c41668950895f12bc45b82d311fd12be16882cf1141114e2e582d1059e228a1f2c3e507ba15b21dcc3b910822124169887487730ee442382cd10bd109e19484af0f310ca6194877c865f0cbc28f43eb857e213a1e0c5bf0b8105e62178178865314dc3ba431985a2145a156c8d5126a0b344c941bd858e0afc3f44173858a0b1c3e9407f87560ab2012c10b08720bca00ec025003a17cc2138714804b06f403f8081004a05bc0b986770cc100960b9801d004a19dc16086f8804b0b0c0b981bd0be601fc01280150102135c27584df0632043c31e867706521c0416086f6865307dc0b9431982161b6a125c505063105ce00e85f308a605cc272824b05861b82125c01d08a606f403f8081049505ce00e8453037a01fc04081730dba092e31e85f70582184a0b9c01d0586114a03cc3a901fe0f0200ec01d0c32180415f86ea803b00741628724803b170c00a81bd00fe009c00e802902e610ec040816f0216183407e85f30c2e01e416086170b8606f42f9861900fe02040b780fd0c1a042c00a8027003a00a40b9843b057e01e600a802906520214041870b0d7e1c3c3848711080a0c4c03c835d18aa077412583eb0dd5185e33b86170dd60b1438146178b8600540de807f004e007401481730cee10d4040816f0216183407e85f305821bc435e86f30dde)) (q (ReplayFast.packedGroup 6 0x176c21a829d0aea178415f85e90a060b942c6800f12e625ac1ac848107520adc0c0843d0b8a08f202dc03300020b7406a811100b618944888119087a11044878135885e0ecc2f2849701c3104407b83f505960cec2ef405b886a17a448b85030b2a15642b0858d001e02ac1ac8cd304b624546588de5042608641304033832e06f402d843901c615d4085811102b6059c15f82c100660fe42d084fd01c20bd40ee8309013e185443f403392ea0b4c14e802502161394343856f02021a44347843d0cca187c654828712d60eb402183a70b9a04d417d8309057a126c12781cb046a131c307803304650a1e2b1861112d9059e02d80e30222056c2ba800112320dc40b383f901aa0aca0b3c10b0872168427e81dd06cd056e085843913ce244c16985c907f20e5428889e48223000448e82bf12f1038e44b82bf1159016e0de819702b6016c07181110582059c18c8287118a275c169810113a90a1e2b882c10b1a0374166828710fe182c4e5428785a61a1c34885550582163408082870c1621f2166c1550b1a0cfc166431993ce231c169810113c9059e00089eb13ee276c4408167022a273a071c0011226243407184050f01038e44b8575123a246434380dd0d22242c332891701c6134442542b38202245a141c3b1112d090646284050eed016e0de815b00b604462f08111080a065a088c3a30f19016e2f4800101aa0b7402d8c87082210d40f78c2f0bb617840cb858905061a4407e86650aaa0aa424983bd05360a842f38151013e090202dc00101aa0b74088805a8507162434886410c9e170a088c4f50452087c1128411000203542f485db039a0c642f081970b121a4434786410c9218741668575022203f467284330aa904462ba84350b020aa4179856b053615a415082b302a2044404c855306760fdc65881c5087a276c14189de859b231446581671185056e1b884150bb50356166815b1159016e27a8229043e08ac11284ad18c231045cc8c2d0392035402d415b859a056c47a43198f3a1e9c1e987a0859b0e64166831911990f4e3d481670f3507660ec81b487630b0c3ec438f8bd20e3c0de43a3857e1e021b3c3090c290a0626d83d2800300040de425988ba09620acc28102b10a461468291019106f60de842911e90c0e23080c885eb10e42ea83d3076205420d8c52d19d2116c0be415189a605d2070c4390baa0f4c1ec83b1075e0c94070804f09a500060a88025000103861b78324800300042d681510872042c2f481ef01c20aa20cbc367123503861c8819708ba17fa02ac4b906c1008e0cc83f6800305442d682f5021610e42c584b507ae15fc0d8818d07ee0c0c011860908961324034804f00aa012c1b78177045a0e8c070852b0001063607b818c86e312dc48d42f582a210e408582f506d509760c1825d0459030e05b80c306e10bd60ca82f48b5b161c0a840e984f60dc40b1402b80560aa2000c00101d103ee00080fa896b000425a406b800201aa03dc00100f501b6000806c8aa7000430b4089800202220e0c001038103d600080f4806b000401a441f8002107a0d9c0010365149600085b48417000410544ed8002149226ec00109b9131e00084c6893b000424e44b3800212ca20cc001083100de0008036819300040644031800200c226dc001194d0f8628183e089a3061434a40718a1201c223ac2c7102111662228c8c82e705cc3fe82c910c1111e4bb8297858e204a0a8c29702a210a209ec1db027910a615f82c30ff909662bf844708b105460a885ef052d054612c8151085e10762c582e4871b076c1fb4371800203142d64367857e25da131c22f04fe098a18dc1850aa9054612c8151052e04542f742418aa215d418d88c282cf13943094151852e175c1b3829702a20afc4b38977063a0dc4145896c82a30a5c30c825906ce0a5c0b38455057e0b0c4b383710ffa0c4c4b986950cc609040a88971071a12c21b3c5d3052f0964489841d12360d9c14b890a86cf24341898429122213b414584db122a148c1b3428b86260e742a8855305161252214c455085211d435083f9122a134448b40dd850a037220ec8f504b218a408a841c8c53243448589130626246c25b88970aea0a6448b462589da246a0b8c5ff02e112de48984e512310cfe421860b0fb1096612c833f096d1836284809f04c90cfe2f78509067d12de12c829791ea0a5c284841d858a212a20ac2bf06e325d42728976867f162c15f82c3196e1ff214bc8f50b1632dc0de42598c4a107425b841d06e218342eb83a9052e1a8421e82bf12e60d7419f841509ae19341f082590a06192c430429786260afc4bb897312e2134426d831d052e0cae1ae832a8c1b174c20ec37112262434487891b06260ea448b835d083a245429186a10c1a10f4089863f0829107626d857f08390dc61b8862592160afc4b343718bc218941b88618883b0d74189841c86e318941b884b68c43115c0a843718642188431285d3057e18a2136c26d06e1107619f841d065518a6189897312ee0d74272832b067e143421e869e82a300042be869f02a205f413d85ac8c4b245c489890f1232246c1ae83130752139419582950a1a1832310c04709ea18841898c908c4327744f289e913ce278c1ae80a1080a1e8230cc2bf12e9184e14281568c1b0ba4276460792320b0443f45e98bd2) (q (ReplayFast.packedGroup 6 0x160c34385750dfe188446040e980ce0dcc17f81970e3a03a2127c425086607bc158805f00ce0afc2c486910d1e32a421f894b1142253438885750c42093a21fc05f0b02019c214806706e60bfc0cb870b01d30fbc174845701d11096219808d084a1014209c413058e0afc3ab4425811a017c0fe80670b121094348443383de017c2c0865f0756161c33d810d081e095c16e84a306760cf419282e70a1217dc17842c98eb20b243b4442d8fae0b2442044298d0a00ca0c2c2bf00ce25141b9828b0aaa061449144258d0a035220ac89505861f5a209c75905861dfa1fac805058623f21f8c02509390f861ed886f0582240a1edc2c5057e216219ac4ef06690f664bf82bf12450dce49782bf1319034606888f705861ffa1b3c21b065b240c161880881c3038417f80dd124a0afc4c042ff92620afc4c740e1832e037407082bf11320684494419785fe264c0cb88b085ff0afc49a81a111350bf62c186910cca0abc342846b04760afc4bd424f8886056c2f1824e85eb256c15f89ba856313c4158421b858e0afc3fa41698ad2157c03385830d2e16e43488289061a14f40b483750a1a0cb404384d50436180a070c985032e22ba068c2c7057e1faa04bc509012e0342047c42d0766117417a80e1011d0b5e2088cc0849b31ec5cd834518e508ce2c0856907b2131a102c267040a099210cc60d039a08161468204840315ac15282d6801300240a141b5818a08ca0d8c57d0b1608620b0c0bd05fd020638085050b26163c10085810362020407b816105fa0be41b983f682c30d1c0da8cd500ce166c19182a9009e15ac0a88161049a07140ed84b0849b0b7419c84111876321c62d8bc7049a0ee2168c06708de0d9c200840d0902171c3d6423b861e0c3448f409b8756197c11d8105083d01ae035886280af026c02b42ad855a129c16882bf11350e4e0d483db0725086601a82188503079c0fa82a705010e1e245838687b30cec26a43d38b1a18c41d9841e85e301a420f42db8ad60b5e18a829f02ce004426341978aea160c34b85b906a9056e221815a823b09840cb82f119c60472130c81b058e263a0fec1fd087d0836106854705b60b5a0cbc197104107f615f8260834314440d041ed821616c42e681fd03d90ef651a8a2f147a0ec628c81a0874711440a4439987de16a4174419f85ba06fc0cf41ad833205f209dc0990359011614985030a6e04ec0f78044872b13e4116438f88a6147a159c57f0192104c23183f0814f0bac27680a6847b08f4159438991720b1c3ef431d858223f20bcc4fb10e905260bc83b302920b5a172c2d50552041c07a825685ab15ac150819a847f08fc16282bf107d08fe44a82c1108104ce43282c111f101ae16088f680570a7c0154067803a135c035823f008e0b541728575063a141c0f585dd197615a4243830900ce174407e816702661014094431d80d608fc16a831d09be181a18ec87b05820c7216ac06b047e011c00e84d709d6138c47483890a0e07ac2ee8cbb0ad2121c18487c50ba2103440580fd02ce1a4416a8a1287130e5411fc389071e007426b823f00650e261c7806b071205ca1c7c06b0712007426b8141071e08fe27f81f709ba08fc2b48378871f13a403584e30712222c16089488713135c1b6c5030a6e07bc149813b04ce060c116431d863a137c48a42e59192137c465413393a6137c4eb406b80d6017c172406b826601ac08c838903ee0db20f6c1ed09b50db600e84d7093a0db2045c08b0ba90e26099817285cb0354099c2e500be04cc1ca42e58266078e27584e9089d04ce0f1838882630b9429b8131001d031e09980c7173d0e261c4838e8397197c0e5833b04ad07fe45b82bf114101ae035805f0bd207fc1cac4eb06e106c61b780a5054a10920a3c1b1028e11540b1437186e20afc162885a86e321c41608904866b07dc19a42d385a2178a0ffc38900d707fc00084eb09d201ac22784d707c101ae0ff800109d613a4035861b111901ae0ff801d09ae0e9429186a108c601aa0ffc1ff06e20d9c08c41ff8732135c0ff81ef06e227ac2758a3d0563140c1d141ff82320dc41cc858109d60ec447181ef10161a3c30e88e30ae2007426b894d053a0b4c1ca82b10a1a07fc25784cd055206cc3fb43b18732078e26b850303c50e8e149853704ce060c6f2822c84b7096c42a439981aa0e3e274885501aa13a412dc2c504b50dc6274811886cf103420087b0867f00d4266431d92aa138c48c406780ce1e9a022c04504590c66079810e85eb117428e42f18a92282420587b4859b141c2d942cb890e12240b3407b82ce01ea15ec487029d0ade66e80f2856721b41608900850f0b1c3b042618586201a12dc2c111fd093e15f8950847b0afc1628856846b0eac1fb4179876605e2119c52905e2010a045c3ad0856022a10cc4db0ad905060a082c705920b0c4244213809a099a0b7c2c510a5059e0868166802f005c04c816e82c305840bb41cb8476072a035c06b0a99072e19284a2832f0b1c4d14167820a00c20adc9ab0bc626c209ac3b5083d046606a819682230c24071c40f0945035601981bc819b10e42ae405b804a12d2019c033019a016a037c10b004a12d403740cd8bd20e3c2b2852080b7038c088805b01aa0afc18e896d019a10f4220813512d5035602d803300020b7406a80e30222) (ReplayFast.packedGroup 6 0x47c21381f7057a141c08981a104520b340e68d81010e0264117808906020c241ba8a028227109c0fb82bd035604cc11482cd0132022418485d9022612c449e413394320ec450940a180ce15d407385830d2e16e43488079006606ac0d280a106e208f426582f702f2091c2de88488143019c2ba8371026608f4241850f0142132c29f8359048e16ec4248867075206020d2c1ab03ee15d42c186970b721a443378641057a047c08d8229084e141c0d582cd1b02026411780890612176408984b113360c044cb411f835610440fb82bd045208ac166811f0272157c2f8816d0ba105a628381f7057a06ac2bf85eb082208a408fc4270a0e17dc0d581f7059a073404c8089068e0c8c17c82e48237263c2f6898a820326e41c7810081cf01e427984ff0236202c348864103ee32ec07383090ad20e5c154411b80f2045408f81ab0235047e03c84ff09e607dc0d580e70e3a0a2a08ac4f303e60af203cc079034a096a052c2bf058a08f41d8885e80d701ac15f82c5109901e6033807910161a5c2dc81a50066045405283bd034217b451940a5822a00cc0d280a50776019c27a811f02d203161f78457073203141b54169882206fc0408c26823f047c0adc3ef08ae0ccc346411f8066045427a80a50776019c2088ca0822b07bc01981a500f202941498115023e0b1c41283b11055047e0d7850304ce060c405869904e21a4433283bb00ce073419081690616047c239815a835f06bc1d889e282d327fc1d889fa822b07bc28182930a6e02941dd80a7005609d42a540a7883a0e942c581ef0a060a4c1338601027611cc04a816d0aa6104405383b50a9609ec1594079814a019c2ba81a50b061a443208169100e1e4c07f83c300f226544b7830b022a25f20b4c0331352019c2ba85830d1e32a40b489b10a32110c2bb4169806626a40f7858b02d226b4149841d0026073421789a112de25f41af899482d30284098835912fa16ec0b441a5814a15d403385830d22199406cc26b01a9029606c813301b2023406c803300ce02940d2823b057e24b211dc80b0d2219bc2ba82af03ba0afc11d41a593a60ec415840a583de15d44c484810b061a44332866f0d2a0c2405240d981b20504033857501b2160c348866503d60c2434a825a81b306940fe80d900ce15d42c1869904e21a4433281eb0c220c240ad41a580ce03642ba8583019f1a4433286950612038c0f580cf01a903a641d83b1105d036603385750b061a5c2dc803301d226a40d280d90bda26b20d2c5750b06069434c82711342020423641a58f261a64138869704aa10e408581eb0c2206344b78309034a2682074c0670b061a4433286950612038c0f5866f0b461a64138869707ea06f4209846b01a210dc28480e90fee14dc117859906b20e02052c0a512f611ac4b441cb8b020eac20781ca8607118c18142ff8662285a13fc8c911960bdc180827f05eb08bc6c042cf89e60db2165c8c90002231c1cd851911990af633b8507094a0a2e2b4828a856300044ed41dd878e120415781dd06120292145c37909b9098e16382bf0fa9093e16382c50f99092e18481eb80b614ea0e0c2c7058a1d4a0d5c1f7038104c6167826305ed002e29a824b0596002a06cc503052610c466682dd0262152a05ec67b01120ca42b480bc80f719dc283854303d612ac18f807a810302040d580d9134107b624282bc832f0ff41454027804e065a0e0c3f1004a07b20d7c00113d5069e1d7831480fb163c102406180c201f20cbc019038101b633b806c811319dc044416986ba2652052c60d08ca1262040c8070ec206bc40f40338066020405283f9028203341e08133058a0b041fe88fc814b00cc11f857500660204052806707c205a409984110bd20f4412d84ef194105a6012810b096a08fc2e6857506120abc12d81f707e102060198081014a18440abc471058a051e0a3840508021e320a3c78f081a25a2052c03302810206019806707c202040ee81f7078a096a040c0330282184409984350b02019c11f85750b061a44320815704b613bc242833506fa0c241e180fd0552029415081470101055e2488428826704cc08dc2c507d500ce0198169062200cc0f7805f032e046c4d0805f116e1e4c65c869904e21a5c2dc857513561c7c390824300ce035415889ad0a02336c2a0846d02fe343208dc19702d2046c02f806701aa055c03386650d0a0dcc23584d112f5065e019805f00ce0afc2c4869904e2065c03382bf0b121a443328169023600cc0c280670d2a017c06a84d1047505a608d803303de017c03380250a42042c21c85b10b920634184820101aa0fe42c486910d2e1a64332825504e2056c158816913421e4c0d2c46d0e560d5a0b4c0670d2a12541ec82f50aa205a20adc2bf02b61a540cbc9430b6e1e120adc2bf128a16dc3c3411b88260d9c02f81fd006607bc03381bd019e0fd420a8cb90aea1a4434b86990cde09c42d180e905621fda074c5b9081a090c2808cdb0a8211b40bf80d7034e1b6467d40cf8826103416382bf034a046c3f8403383de017c1588433084a10d407483f902b600cc15f806706e60bfc4588423019e264a0adc15b00671004019415b8f06103401940e9884a10cc0f782b100be093c07488b70e4626b42ba880b0d1e32a4310815a81d3019c0cb805f0b0210a407441978d22)))) (q (q (ReplayFast.packedGroup 6 0x31a074c10101d20d4c1a68b9c822331bc087cb97068a31da06ac32101a901960328135006104060748c91069e2e9a077c471110a100c3b840558ace15a42ad848703da0aa402a825681ab03a406a40c3833a030a06ac0d508b103a66468ba306a23282070c7c909ce1f0a029c053064d00b61c58538803700b400d810e81bb1e241608770818f031c28a403f839200fc0a140db84a2328206cc2c112c1033e41c82c312c102f641a82c312b9029e26c847f042902861d482948113073430682690b4d01ee13c818880f3098c20a4075876615fc2974071853e01c2019c033057e05ba038c55f04ea09cc0c4406f85da16ba036c1e90aa5019e036867703f602f42e88531063e131a019c31d10d1004e1d684a10085002e236853d08d215040bf81171a490016005800508de002c0098795000a0fe406682c70ec5004e0098005081a002c23a80328027002c0028405002610344ea403392e6002e019800b000a019c3bc84010eed019e00580330eea004c1638754806700cc002840d00160a0a019c005081a002c120801380ce0012005c00b0026055c00240138026002c00280330382019e1fc80cc8067002c009800507f203341644013801600141fc840d0816004c1bd806f02e5004e002840d0016218416088f4801700140098071001600cc1638074806700140a3800b80e2004c2ba800507f2019c03c84310066141c0fd800b00f6333405e82290b0a0b3434780db195211e402c843d0b3e1e6415f878a806701e403880130aea019c01985850d22199407183090d2a0a1a019c07900e215d4033803280f301c4009800501120b1c3af84070eb501c6002840d037a004e2ba800507f2019c06680a10b0a1a3c6548079014e004c28385450bd6033c20087a705a61eaa009c0a700f202842ba80670b0a1a3c65486910cca00141fc80cd0026035420082d100e2033e3dc82d30f6901e6050857500ce16143478ca9000a0fe4066840d080a029c03c85070bd615144eb82d313b5029e00283f9019a0ce2050c00507f203340a3403380661e4a044c791080e1e3203cc005081a0352019c11105310086208819a800b01e401088bb0b2e01e4010800500ce22ec2c4868f195200cc4738089076e23b445d816911de123c45240898ae623b403385890d2219944708517061207ac46980dd119e02bc1db400580f2008445d8005076e021e02f82ce800b01e401088bb11c20edc03c80211176165c14980790042019c01981ef0026239c0e688dd0ae6233c1ce80050496234a010c079010e0084050408780f2021c019802100ce022445c88bd02ca1a5c2dc85ec8143093c21640898b121a5c2dc82c7071217b43f14087806601e40108067059e10542c480870d22199416387db01b21f72043c0790042105401982cf00ce0b1c06787dc804301e411f8089010e00cc03c8067018a0c1c22686910d2e19bc2dc80a1014e141c13f82bf1146229c2878020814f019c062844d0d2e16e405086910cde0c1c30882bf1142077407040a1917a0d54460408980f2021c11f80138c2207bc00982930a06029c2c681cd05ba04aa043c079047e028404380790066019c0f7811f01120afc450889b113e228c453819702622262044c8bd117215cc2658089045e1832050c079047e021c03c803300ce07bc16782930a06029c0e68307089a1a440ff82fd0595022645a88b1116e0e74457408780f2019c0f583090356162434886990cca09c434a88b70ef616dc46d407980f203a410d80e900f20f6c0748079010e019c2ba85830d1e32a4019808902d20afc0774089806602240748079010e019c2ba85830d1e32a434880a1018a040408a80dd0636044a08aca35145a0cc451c4113940a28041988a068203285417f8a108143019c2ba85830d220afc05040ef92be256c1988952811303a403c803303560afc04440e980f20cb403c83e1010e01e44dd8575006626cc07489ab02d226fc0ae890281d300cc4d980670b061a443328517061207ac4c680dd015e25fa043c079010e0f82052c2b7021d021e043807906cd021e043829300ce15d403c8115006607bc0e682bf011224bc4a580dd124502860c2894a811307ac184894b000a254a043c07906ce00cc03c811513560a4c03385750b061a4433289b308fe07bc0e6897f050a1254125898c80f301e4043814080f3019c044807901420afc0528033010e0b1c0778033018a03a40d087fa81df0b1c28385750b061a5c2dc80ef0bba32ec2b483090ba203f408e8129022503be28385f70b061a5c2dc86910c8207dc208811b020208a419482cd0ad207b42e880ef009a149208dc261022717b440c40a1814a01e428380670aea02242c186910cde00cc04381130236141c0198067018a1fdc11482f50141044e28385830d2e16e434886410226046e2ee8cbb0ad20c242e880fd02520232089c1f70236104408083290452159c2b4855b03da0b342e88257009a03bc17141018a0e17dc18483c301fa1744114855f05aa0b34073c04f00d1029603c85070bee07dc05e807b063e0c5c25983cd079e08ac09c859481430c040804089810e01e401982cf0281021e03c806701ce02840198087011200cc052408980ce01e407380a10066021c2ba85830d3209c406282c5057e1d9c2db8852810f15d42c186910cde190414482bf02d2) (q (ReplayFast.packedGroup 6 0x15e416f4031800e089400a8037000a0aa4150829f097a0f9c19e833b00620c8419b804f0282142410240318232016416e8c8517c200d40a08031032e2e4c0938bfe8063142406081a3013a00c201cc157147500de00a8007081e0a9400d82dd02320164055805c802b087c1128229000e00542ab811905ba016401b8321017612f4002819717be31c45c98c75025e00d201bc2a9053e00dc0a080510a12099c13a809d0465005610f82250452001c152801503960b74002832f0156026c01bc08300a202e201ac7c70f9214443e54015895a006c16e811900b202ac05d84bb09820c640268005002a065c6148c3d18ba00fc5e0401585ba046402c80ab003602ec25d84c106320134079811900b20b7400d8041070a05ba009c7c3061e1eda003c047000e08ac1138223043a004c00a85ab03d60094048804b00d1005608c81830622104400a82a9095e00d41908005001500d601e854701bd0056208831102aa046416e8183009235240eb80b5001e0054190800b03c6052c61d8c2718d60b645e340158822182c002854f01b5004e003822b044e088c10e801305ba060c33d8015055215ac14f8417000a0cbc0a6803100960f5c2c9826702810056009867b05ba060c02482a503ae02b405a8035001e01fa009c1bf02320b74188841100b2306c643808103c601aa003c00700c20b7408c8013021607ac012843900b603340c68581000a0cbc0558595002a0ad41b4850b0a42054c01b817502ee19cc24f818b052100de0f7809904ba00c41788142802b10e405585950b02016c01281eb021612b4084811f05b632fc1bb837f006e08841088193007a05140e1854f030a00540e7802d025608c45ed801d97f6049c5c6401589ee05fa009c061000e16041d58039003a0a8415280150856062407f8012802b018400a8039000e050416e8005065e0074152814d02a60a841d5811901f20ae403983c9034201ba039c3ab07ae031c2c983df07ce0cf46c0819f052101ae27380d2803b0b74002832f01560eac08c807f091a122c00e85f50551007616e8005065e02ac0b3811d0896007201cc06b00c100560df811905ba01840038005065e00e4068806306d2005415a82f903b600c40b384190116013c2e482a901f2164c0398627040a046c06e403985ba0184002832f015610dc65f803901720a02039c2dd00e6032c64040d181d20462030c0070622104406a813905ba0464030860b000a04c419780d909ce052a030c311082204640de82dd037e01640bc8b991836006c0968be2800f08a4112800700c20c4420882dd000a0cbc640406180d616c406681cd00c101ae21b82dd028232fc0b980aa807302e410080390551018605c811e80730eac16e82a5020a043400280b9065e02ac20f4007800e0c4420883210232007e16e8c81055a110c1878c8c8017065c6464007843e0894114867b0016001c08585b1004a10e42d580cd0abe15a416e8005065e007c03481290132054200fc439031a135411a8be10a9e151c1c8801f038630645cb8c2b187e317c63e8c0118ee035c0bd80390392039403040078016089411482dd09ae04640b980ab0cf616041d5806b0552001c00a806f0b260f2413382d5009e0bc2037c309000a06d409f82b9017a1a5406881810cd60d74136400785ba149c08883d5097a32140028007017a14443fb406b8756160405582a50226058402ec1170221002e11284d70282042c2d580cd05360b741fc8191001600ce0ee85be801705542c486910d2e1a3c34c82890b7218741388371047e00cc035857500ba01bc2d2846d00162e5c0968be08323046406683f90b620c2426b83b9065e110c2c486910cca0a240fc806b04a60dd20aec24d02ba2e4c1a58c6c82bb0d441a18b948037006c02940f5832206ec23d40bb8176066c0ae4047801a001416e8046817731b45c9834918e1010e07b83e3008502e600280b9017603d20bfc17f08bd066e1a783411729016606582ad00b2066a0a5c4110622321a023c32f008d03fe28d814b003e0e3202cc0ff00b106d6104820f036a02a20eec2c1058a241a0e0c0bb01720014299801c837b0b7402c80e1190d03d629981bc810b00a419d80f4803b0074042808305ba1d3419784f6837b020c16e874d0df61c5c3a8874f065e17ea0d7c3fb12c906ae0f782188007078400181e482d3320c0b48c76834b270415f89608343139c3fb404789ea011c289419b88860cbc156819d09d20c3c1e1864304de091434c85830aa212520cbc1970336283a0cec32f08020ab20cdc30b061e27f20cbc30d061e27e209ec3df027906260d3842b027e0d94054414d829a12a209bca1b141a04dc41341858f8e1e243e487710bf61f2a0c0c5cb133905fe6288c6304922f0a0b4c34318dd03860b480e082f331c45cc8351190d05ce002832e82df0e0c669811082d313ac27487c082cb0afc3c440db8622036c06c40dd800a03720aecb99068a31e20abca3f0a2228da01dc03b1079008e2af856b033a008a07ac0f5041616040a1c20d0835036606c889282670c141f94131911e0b044a7412b911e139c449402d85c2253a007c5910b1a163c00782e700590476063811d00c504a61ef81db074d047e419841104020aa208ec3cd0b39046e204840d1045045e25d83e4822b0fa423c41138b02334412b410187ca) (ReplayFast.packedGroup 6 0x1c00e80250216016c00881a7096607bc01940018642000418884110015004e0cb8444800f000c2bf801308ba001c2dd81db0291001e00980270006001c0068021018a104200ac0150069004e002802703de000c009801d057a056c2f9801b05420a940168015003e00dc01481a502ca0afc4ab892712ba24fc49985c109b2028200fc2a1053e07bc001857f03d610e40a880950132060c034801f046a0a34181401b803a00140018013004e056c0f782bd055216ac018803701fa06940b2802900360afc2e0401f803e08b201bc9af0f2e22fc4db89831322241c4ce89a5062611fc2bd829d07520ffc11c40358afe11741d9800d02c605f41fb8195027900c61498030805b140c29b828f084100860098044803f081c0f8807a803700b400d40138006007c0138021044a08a40098031883a140c0b682668027004c27a402d857e255c49380a71265004e00f8021004e08a4001858b00260b32010c027003e08a411280030b1615fc010802d09e6140c10980a4805b13d400f8027004208a41128003059a167402680a3065202d402a839908210086001857f054a162c1d581d3004210740af83cb0266053a010c105021a0a9400183ab03a613d433b8524803f0894001801f004e14dc03882a8803f08941148003004e0aa400f80c5054215a42af856b09ea008433b82cd01ce0ca200fc06709e90076002800e803726bc4db8983014e264200ac1231b4a0baa009c16d0be1003622e857f00ea06b40b1400788560962001c0050066001c0438002800f000c002832f003e00cc1498537045e001c15f88a9129e25942bc80ed0a1a0aac0d740078006001401985371bca08bc14985fd03de007c19789af117e27144838579058603b4406850d0a3204ec4db823309e216041548103067d000e00281a500360b7400381f7000a0cbc00a81df001a30c40098491004e090c15e800309ae087c2fc8c451a62080c2bc8276802b001c002805f0065004e0028015000e0b74002832f006200340ef80270a0e004c01680eb0d4a19bc14b84e1191208a46c0822f06020072009c005002500c6003805f028100b600282c7106100a615f894e804f001401940138026241a00fc9bd003b0afc4ae401b800a00564b282bf1389003e00782bf00270b0c406400f8ff20b1c4834009857e0b1c3fc4007808e12b4004822b0306089c111821d000e001400782a905ba0464197815304be004c0e7802d025608c462740139886318c617803f1785003e02481d7015a153c0d983ec800f00241118227030608ac003800f003619ca007c0090456089c111821d000a001c19782dd088e060c15482a1095e151c2a784bf0376048c313803d08fa2f9460181251839001e00380090456089c111821d030601246a482a503ae02b405980b1016a1a042a7800f099e004c133859306b611da009c0f1038e0014197809b07da0e140c38051023200dc0204009800e0054004801303de0074154856b0aca157c04481cb0641007600981ef00120054152810b020e014c190802f0052122c04f807d00c9004e00380150c220024002832f05ba02ac00985810725004e003801500120074002832f05ba02ac190843505e6004c2b5855f0542007c26380690286105a00fc435009e054431184b0803b004c0048015054e042c083810300a6009c04240138012001c00a8229044a087c00982a90c22157c2b2856b05ba0c840ec82a10ad2157c2b5843505e6007403484d50a8e048c1d181c502e1007621a82f306de013c1cf80f702a206dc0dc8363019209f425e81c480270a9408581070206014c01482fb03aa04d2004c01503d600740f7801f05520b7408c856b0aca157c1508009000a0224197819700262f7c5c98031024e024c602401f802a0a94002800905ba04640e080348013005400e800503de090c0f584ad0452087c0e682dd02320cbc0cb8b93185230f405f81c90011007601c801f002a00140f582dd02320cbc0b480e900262f841f3858107ba00ec0e7801d005900e600a8007003e089410f82a90aca0014197811905ba10d41798111097a0efc02b8232803f0054152801f000a0b7408c80b9006b0cbc05581b30069007e00a81eb000e040c08382a5000a10d416e8119065e02ac08884c100720c1419e83d3022e05ac11b8383003d00e666381170229007e16e801f065e065c637401f85ba00e40ce801e807332040a382c501dd006e0a982a8802b001422380070036005402580390cbe07bc218810d079a018c17c8325012e03d2028c4f70179012e003801b000a197c15282dd065e02e4055809a807b038401e4039800e038c00dc0390642006c00a8007018205040f78509004e0aa41ca8205042e013c03480908073006c16e8005088e016400a8013007205740bc83e700262f84020803a803b02ac0ec812b04620072020c2b909ce033a01dcc0b024e2e6a009c0e1002631ca01cc40313220afc499401b8282090c00a8005054e0a9422382dd00b2006c2c0815d015612b4074803507ba1314261822d190a0a3401c85a7019e00ec273851108bd00f63b287c90f2e05643b8403781c213ac2748467026d00d608080e8802b005401b865f000d00c65ef8b93025a305a00ac225043e005401b8005055215a408c805905ba0fe426b803103a2043c28680590572023403c85550076))) (q (ReplayFast.packedGroup 3 0x7bc02f82a9053e00740d580008017002400180070b02009c0f782a90cf6007401281eb087206340a8809501320044034852b001500460f782a9000e08cc2a9821f08350026001858b07de115c2c382ef031e02c400482a7002200ac1d08027196601dc132859308ed004606183ee8013000c1f782ef033202dc0ca858b000e00240f381f5054603ec032400980060fbc17780b7031e001c174850d0b0e1124002858b0552008c19d84c70066017c6598017023207f400980cf09ce00244c1899d065626f2005c3030469001e0058007003a10ec01381ef035614242fb81cd003200bc036822909ba014c2e7400b800a) (q (ReplayFast.packedGroup 2 0xc002800908220032004c0030002001422e86370766001c2c0842b0baa14a41d38027008607bc1fb811f067a02a2002c3ef070a065417740018006162c0038581000a002400582a50022009c02f800f035202bc00040118006001c00283ab020a043408582bb0c0a06c2005c00700060024002800b004e) (ReplayFast.packedGroup 1 0x30b16001c2c08001076618dc22e800500120a941c3856d0576059c04782d7002a04841b040098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22001 : (runProg 6 (evenMask 217) (s22001,get4 s22001 0) p22001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h40 h64 h84 h90 h92 h93 h100 h104 h107 h117 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s22001 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4981 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R Z5743 u117 117),Z932,Z932⟩,⟨Z2256,(R (R Z7260 u40 40) u104 104),Z2256,Z2256⟩,Z3500⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5257 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,Z6076,Z1197,Z1197⟩,⟨(R u57 Z2512 57),(R (R Z7787 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3829⟩,⟨⟨Z462,(R (R Z5516 u93 93) u96 96),Z462,Z462⟩,⟨(R u65 Z1698 65),Z6400,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2812 126),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z5605 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1971 u104 104),(R (R Z6788 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u121 (R u107 Z3058 107) 121),(R (R (R Z4814 u76 76) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5039,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5829,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2344,(R (R Z7469 u40 40) u104 104),Z2344,Z2344⟩,Z3609⟩,⟨⟨Z294,(R (R Z5425 u91 91) u93 93),Z294,Z294⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6172,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2602,(R (R Z7844 u40 40) u104 104),Z2602,Z2602⟩,Z3880⟩,⟨⟨(R u107 Z532 107),(R Z5534 u93 93),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1759 u100 100),(R (R Z6476 u40 40) u104 104),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2850 u23 23),(R Z4447 u96 96)⟩,⟨⟨Z758,(R Z5632 u96 96),Z758,Z758⟩,⟨(R u71 Z2021 71),(R (R Z6869 u40 40) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3257,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5209 u91 91) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5864 u117 117) u124 124),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2404,Z7601,Z2404,Z2404⟩,Z3708⟩,⟨⟨(R u71 Z329 71),(R (R Z5442 u91 91) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6244,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2647,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨Z623,(R Z5565 u93 93),Z623,Z623⟩,⟨Z1820,(R (R Z6584 u40 40) u104 104),Z1820,Z1820⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),Z4650⟩,⟨⟨(R Z808 u96 96),(R (R Z5650 u96 96) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7001,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3352,(R Z4891 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5235 u96 96) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),Z6000,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2444 107),Z7701,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3763⟩,⟨⟨(R u71 Z368 71),(R (R Z5495 u91 91) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1603 u93 93) u96 96),Z6320,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2672,Z4112⟩,⟨⟨Z663,(R (R Z5584 u93 93) u124 124),Z663,Z663⟩,⟨Z1888,Z6672,Z1888,Z1888⟩,(R u121 Z2958 121),(R Z4745 u76 76)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R Z5691 u100 100) u124 124),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u107 Z2221 107),(R (R Z7140 u40 40) u104 104),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3424,(R (R Z4962 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4987 u96 96) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z943 u23 23),Z5771,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2260,(R (R Z7283 u40 40) u104 104),Z2260,Z2260⟩,Z3506⟩,⟨⟨Z262,(R Z5296 u124 124),Z262,Z262⟩,⟨(R Z1206 u23 23),Z6100,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u121 Z2542 121),Z7796,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3837⟩,⟨⟨Z484,(R (R Z5520 u93 93) u96 96),Z484,Z484⟩,⟨Z1712,Z6420,Z1712,Z1712⟩,(R u126 Z2818 126),(R Z4380 u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z5611 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1975,(R (R Z6813 u40 40) u104 104),Z1975,Z1975⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z4824 u76 76) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5045 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5836,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u126 Z2377 126),Z7531,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3644⟩,⟨⟨(R u7 Z310 7),(R (R (R Z5429 u91 91) u93 93) u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6188,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,(R Z2611 u122 122),(R Z3895 u76 76)⟩,⟨⟨Z551,(R Z5541 u93 93),Z551,Z551⟩,⟨Z1763,Z6492,Z1763,Z1763⟩,Z2868,(R (R Z4464 u96 96) u124 124)⟩,⟨⟨Z773,(R Z5638 u96 96),Z773,Z773⟩,⟨(R u57 Z2089 57),(R (R Z6877 u40 40) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3261 u128 128),(R (R (R Z4847 u76 76) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5222 u93 93) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z5869 u117 117) u124 124),Z1079,Z1079⟩,⟨(R Z2423 u43 43),(R (R Z7613 u40 40) u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3735⟩,⟨⟨(R u71 Z333 71),(R (R Z5449 u91 91) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6264,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2658,(R Z4026 u76 76)⟩,⟨⟨Z632,(R Z5572 u93 93),Z632,Z632⟩,⟨Z1827,(R (R Z6612 u40 40) u104 104),Z1827,Z1827⟩,(R Z2926 u128 128),Z4670⟩,⟨⟨(R u1 Z814 1),(R (R Z5659 u100 100) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2173,(R (R Z7048 u40 40) u104 104),Z2173,Z2173⟩,Z3373,(R (R Z4901 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5240 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),Z6016,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z7723 u40 40) u104 104),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R u1 Z398 1),(R Z5500 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1609 30),Z6340,(R u30 Z1609 30),(R u30 Z1609 30)⟩,Z2680,(R Z4196 u91 91)⟩,⟨⟨Z683,(R (R Z5588 u96 96) u100 100),Z683,Z683⟩,⟨(R Z1921 u117 117),(R (R Z6688 u40 40) u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2962 121),(R (R Z4771 u76 76) u96 96)⟩,⟨⟨(R u90 Z895 90),(R (R Z5696 u100 100) u124 124),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u107 Z2226 107),(R (R Z7153 u40 40) u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3430,(R (R Z4967 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4998 u100 100) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5779 u117 117),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z7351,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,Z3524⟩,⟨⟨Z270,(R Z5309 u117 117),Z270,Z270⟩,⟨(R u84 Z1220 84),Z6120,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2560,(R (R Z7810 u40 40) u104 104),Z2560,Z2560⟩,Z3859⟩,⟨⟨Z493,(R (R Z5525 u93 93) u100 100),Z493,Z493⟩,⟨Z1728,Z6436,Z1728,Z1728⟩,Z2827,(R Z4400 u93 93)⟩,⟨⟨(R u71 Z740 71),(R (R Z5615 u96 96) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1992 7),(R (R Z6834 u40 40) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3198 126),(R (R Z4831 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5049 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R Z5855 u124 124),Z1032,Z1032⟩,⟨(R u126 Z2386 126),Z7538,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3656⟩,⟨⟨(R u71 Z320 71),(R (R Z5433 u91 91) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z6208,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2620,Z3951⟩,⟨⟨Z564,(R Z5548 u93 93),Z564,Z564⟩,⟨Z1771,(R (R Z6516 u40 40) u104 104),Z1771,Z1771⟩,(R Z2874 u117 117),Z4514⟩,⟨⟨Z779,(R Z5642 u96 96),Z779,Z779⟩,⟨(R u121 Z2119 121),Z6897,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3322,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5227 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,Z5964,Z1088,Z1088⟩,⟨(R u107 Z2428 107),Z7658,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3754⟩,⟨⟨(R u7 Z337 7),(R Z5463 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1560,Z6280,Z1560,Z1560⟩,Z2663,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R Z650 u93 93),(R Z5576 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1834,Z6632,Z1834,Z1834⟩,(R u57 Z2939 57),(R Z4732 u124 124)⟩,⟨⟨(R u1 Z827 1),(R Z5665 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z2183 u122 122),Z7073,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3382,(R Z4924 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5244 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1167 71),Z6036,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2487,Z7772,Z2487,Z2487⟩,Z3805⟩,⟨⟨(R u65 Z418 65),(R Z5507 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),Z6356,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u84 Z2699 84),Z4224⟩,⟨⟨(R Z701 u94 94),(R (R Z5593 u96 96) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6715,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u57 Z3019 57),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R u84 Z902 84),(R (R Z5702 u100 100) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u107 Z2238 107),(R (R Z7165 u40 40) u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3445,(R Z4972 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5016,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1002 84),Z5787,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7456 u40 40) u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3548⟩,⟨⟨Z290,(R (R Z5420 u91 91) u93 93),Z290,Z290⟩,⟨(R Z1232 u96 96),Z6144,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7825 u40 40) u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3863⟩,⟨⟨(R Z515 u43 43),(R (R Z5529 u93 93) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1755,Z6460,Z1755,Z1755⟩,Z2836,(R Z4420 u93 93)⟩,⟨⟨(R u71 Z748 71),(R (R Z5628 u96 96) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1997 7),Z6852,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3231,(R (R Z4837 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5054 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u23 23),(R Z5859 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u126 Z2393 126),(R (R Z7557 u40 40) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3674⟩,⟨⟨(R u71 Z325 71),(R (R Z5438 u91 91) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1455 30),Z6228,(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2633,(R Z3974 u76 76)⟩,⟨⟨Z609,(R Z5561 u93 93),Z609,Z609⟩,⟨(R Z1791 u43 43),Z6532,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2878,Z4570⟩,⟨⟨Z799,(R Z5646 u96 96),Z799,Z799⟩,⟨(R u121 Z2128 121),Z6937,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3335,(R Z4867 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5231 u93 93) u117 117),Z88,Z88⟩,⟨Z1108,Z5980,Z1108,Z1108⟩,⟨Z2435,Z7671,Z2435,Z2435⟩,Z3759⟩,⟨⟨(R u71 Z361 71),(R Z5487 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1578 u23 23),Z6300,(R Z1578 u23 23),(R Z1578 u23 23)⟩,Z2667,(R Z4069 u96 96)⟩,⟨⟨Z654,(R Z5580 u93 93),Z654,Z654⟩,⟨Z1871,(R (R Z6656 u40 40) u104 104),Z1871,Z1871⟩,(R u121 Z2954 121),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R Z5670 u100 100) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2188 u122 122),(R (R Z7102 u40 40) u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3388,(R (R Z4954 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5251 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),Z6052,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7778,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3824⟩,⟨⟨(R u65 Z430 65),(R (R Z5511 u93 93) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1689 65),Z6376,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2740 u54 54) u61 61),Z4244⟩,⟨⟨Z705,(R (R Z5597 u96 96) u100 100),Z705,Z705⟩,⟨Z1957,Z6749,Z1957,Z1957⟩,(R u57 Z3031 57),(R (R Z4803 u76 76) u91 91)⟩,⟨⟨(R u90 Z907 90),(R Z5715 u124 124),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2242,(R (R Z7222 u40 40) u104 104),Z2242,Z2242⟩,Z3488,(R (R Z4977 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4983 u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z938 u20 20) u23 23),Z5746,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z2257,Z7263,Z2257,Z2257⟩,Z3501⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5270,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1198,Z6080,Z1198,Z1198⟩,⟨(R u57 Z2518 57),(R (R Z7789 u40 40) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3830⟩,⟨⟨(R u90 Z472 90),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1700 65),Z6404,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2813 126),(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R u7 Z720 7),(R (R Z5606 u96 96) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1972 u104 104),Z6797,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5040 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5831,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2345,(R (R Z7479 u40 40) u104 104),Z2345,Z2345⟩,Z3610⟩,⟨⟨Z295,(R (R Z5426 u91 91) u93 93),Z295,Z295⟩,⟨(R u92 (R u90 Z1316 90) 92),Z6176,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R Z2607 u122 122),(R (R Z7845 u40 40) u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3881⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5538 u93 93) u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1760 u100 100),Z6480,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2856,(R Z4448 u96 96)⟩,⟨⟨Z762,(R Z5635 u96 96),Z762,Z762⟩,⟨(R u71 Z2022 71),(R (R Z6874 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3258 u128 128),(R (R Z4844 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5210 u91 91) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R Z5866 u124 124),Z1076,Z1076⟩,⟨Z2405,Z7603,Z2405,Z2405⟩,Z3712⟩,⟨⟨(R u71 Z330 71),(R (R Z5443 u91 91) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6248,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2651,(R Z4006 u76 76)⟩,⟨⟨Z625,(R Z5566 u93 93),Z625,Z625⟩,⟨Z1821,Z6592,Z1821,Z1821⟩,Z2905,Z4654⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5651 u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7007,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3353,(R (R Z4892 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5236 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),Z6004,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2446 107),Z7703,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3775⟩,⟨⟨Z387,(R Z5496 u91 91),Z387,Z387⟩,⟨(R (R Z1604 u91 91) u96 96),Z6324,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2674,(R Z4116 u124 124)⟩,⟨⟨(R u30 Z666 30),(R Z5585 u93 93),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1899,(R (R Z6676 u40 40) u104 104),Z1899,Z1899⟩,(R u121 Z2959 121),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R Z887 u20 20),(R Z5693 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z2222 107),Z7141,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3425,(R Z4963 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4988 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z947 84),(R Z5772 u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2261,(R (R Z7285 u40 40) u104 104),Z2261,Z2261⟩,Z3517⟩,⟨⟨Z267,Z5298,Z267,Z267⟩,⟨(R (R Z1207 u20 20) u23 23),Z6104,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u121 Z2547 121),(R (R Z7798 u40 40) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3840⟩,⟨⟨(R u90 Z485 90),(R (R Z5521 u93 93) u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1723,Z6424,Z1723,Z1723⟩,(R Z2821 u117 117),(R Z4384 u93 93)⟩,⟨⟨(R u71 Z733 71),(R Z5612 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1976 u104 104),Z6814,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4825 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5046,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5850 u124 124),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u126 Z2380 126),(R (R Z7534 u40 40) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3645⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5430 u91 91) u93 93),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1355,Z6192,Z1355,Z1355⟩,(R Z2612 u122 122),Z3899⟩,⟨⟨Z555,(R Z5544 u93 93),Z555,Z555⟩,⟨(R Z1764 u100 100),Z6500,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2869,(R Z4467 u96 96)⟩,⟨⟨Z774,(R (R Z5639 u96 96) u117 117),Z774,Z774⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6879,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3317,(R (R Z4848 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5223 u93 93) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1081 30),(R (R Z5871 u117 117) u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2425,(R (R Z7623 u40 40) u104 104),Z2425,Z2425⟩,Z3737⟩,⟨⟨Z334,(R (R Z5451 u91 91) u100 100),Z334,Z334⟩,⟨Z1553,Z6268,Z1553,Z1553⟩,Z2660,(R Z4030 u76 76)⟩,⟨⟨(R Z646 u93 93),(R (R Z5573 u93 93) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1828,Z6616,Z1828,Z1828⟩,(R (R Z2928 u104 104) u128 128),(R Z4702 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z5660 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2175,Z7059,Z2175,Z2175⟩,Z3375,(R (R Z4903 u76 76) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5241 u96 96),Z141,Z141⟩,⟨(R u71 Z1161 71),Z6020,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7728,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3782⟩,⟨⟨(R u1 Z401 1),(R Z5502 u91 91),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1614,Z6344,Z1614,Z1614⟩,Z2683,(R Z4200 u93 93)⟩,⟨⟨Z689,(R (R Z5590 u96 96) u100 100),Z689,Z689⟩,⟨(R Z1922 u117 117),Z6700,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z2963 121),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z897,(R Z5697 u100 100),Z897,Z897⟩,⟨(R u107 Z2233 107),(R (R Z7158 u40 40) u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3434,(R Z4968 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5000 u100 100) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z999 84),Z5780,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2310,(R (R Z7372 u40 40) u104 104),Z2310,Z2310⟩,Z3545⟩,⟨⟨Z271,(R Z5310 u124 124),Z271,Z271⟩,⟨(R u84 Z1221 84),Z6124,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2570,(R (R Z7818 u40 40) u104 104),Z2570,Z2570⟩,Z3860⟩,⟨⟨Z496,(R (R Z5526 u93 93) u100 100),Z496,Z496⟩,⟨Z1729,Z6440,Z1729,Z1729⟩,Z2828,(R Z4404 u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z5616 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1993 7),Z6848,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3207 126),(R (R Z4832 u76 76) u96 96)⟩⟩,⟨⟨⟨Z35,Z5050,Z35,Z35⟩,⟨(R Z1044 u23 23),Z5856,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u126 Z2388 126),(R (R Z7541 u40 40) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3658⟩,⟨⟨(R u71 Z321 71),(R (R Z5435 u91 91) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),Z6212,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2623,Z3955⟩,⟨⟨(R Z572 u28 28),(R (R Z5549 u93 93) u124 124),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1787 u43 43),Z6520,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R Z2875 u117 117),Z4530⟩,⟨⟨Z780,(R (R Z5643 u96 96) u117 117),Z780,Z780⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6912 u40 40) u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3323,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5228 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1093 30),Z5968,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2429,Z7659,Z2429,Z2429⟩,Z3756⟩,⟨⟨(R u7 Z339 7),(R (R Z5469 u91 91) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1566,Z6284,Z1566,Z1566⟩,Z2664,(R Z4046 u76 76)⟩,⟨⟨(R Z651 u93 93),(R (R Z5577 u93 93) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1838,(R (R Z6636 u40 40) u104 104),Z1838,Z1838⟩,(R u57 Z2940 57),(R Z4734 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5667 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2185 u122 122),(R (R Z7077 u40 40) u104 104),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3384,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5245 u96 96) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1169 71),Z6040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2493,Z7774,Z2493,Z2493⟩,Z3806⟩,⟨⟨(R u65 Z421 65),(R (R Z5508 u91 91) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1672 1),Z6360,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u84 Z2705 84),Z4228⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5594 u96 96) u100 100) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6716,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u57 Z3020 57),(R (R (R Z4799 u76 76) u91 91) u93 93)⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u107 Z2239 107),(R (R Z7166 u40 40) u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3469,(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5018,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1003 84),Z5825,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7457,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨Z291,(R (R Z5421 u91 91) u93 93),Z291,Z291⟩,⟨Z1235,Z6148,Z1235,Z1235⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7826 u40 40) u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5530 u93 93) u100 100) u124 124),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1756,Z6464,Z1756,Z1756⟩,Z2837,(R (R Z4422 u96 96) u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z5629 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2016 71),Z6854,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4838 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5055,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R Z5860 u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u126 Z2394 126),Z7562,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3675⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5439 u91 91) u96 96) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,Z6232,Z1461,Z1461⟩,Z2642,(R Z3982 u76 76)⟩,⟨⟨Z618,(R (R Z5562 u93 93) u117 117),Z618,Z618⟩,⟨(R u107 Z1805 107),Z6572,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2885,(R Z4582 u124 124)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5647 u96 96) u117 117),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z2136,Z6942,Z2136,Z2136⟩,Z3337,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5232 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1109,Z5984,Z1109,Z1109⟩,⟨Z2437,Z7683,Z2437,Z2437⟩,Z3760⟩,⟨⟨(R u71 Z362 71),(R Z5488 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),Z6304,(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,Z2668,(R Z4076 u100 100)⟩,⟨⟨(R u30 Z655 30),(R (R Z5581 u93 93) u117 117),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1876,Z6660,Z1876,Z1876⟩,(R u121 Z2955 121),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5671 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z2216 107),Z7109,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3390,(R Z4956 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5253 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z6056,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7780,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3825⟩,⟨⟨Z436,(R (R Z5513 u93 93) u96 96),Z436,Z436⟩,⟨(R u65 Z1692 65),Z6380,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2741 u54 54) u61 61),(R Z4248 u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z5598 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1960,(R (R Z6759 u40 40) u104 104),Z1960,Z1960⟩,(R u57 Z3033 57),(R (R Z4807 u76 76) u91 91)⟩,⟨⟨(R u90 Z908 90),Z5738,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2253,Z7229,Z2253,Z2253⟩,Z3489,(R Z4978 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4984 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5747 u117 117),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z2258,(R (R Z7267 u40 40) u104 104),Z2258,Z2258⟩,Z3503⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5275 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z6084 u40 40) u104 104),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u121 Z2535 121),(R (R Z7790 u40 40) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3833⟩,⟨⟨(R u90 Z476 90),(R (R Z5518 u93 93) u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1701 65),Z6408,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2815 126),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u7 Z722 7),(R Z5607 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1973 u104 104),(R (R Z6801 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4820 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5042,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5832 u117 117),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2346,(R (R Z7481 u40 40) u104 104),Z2346,Z2346⟩,Z3613⟩,⟨⟨Z296,(R (R (R Z5427 u91 91) u93 93) u117 117),Z296,Z296⟩,⟨(R u92 (R u90 Z1317 90) 92),Z6180,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,(R Z2608 u122 122),Z3882⟩,⟨⟨Z547,(R Z5539 u93 93),Z547,Z547⟩,⟨(R Z1761 u100 100),Z6484,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2859,(R (R Z4456 u96 96) u117 117)⟩,⟨⟨Z770,(R (R Z5636 u96 96) u124 124),Z770,Z770⟩,⟨(R u71 Z2023 71),(R (R Z6875 u40 40) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3259 u128 128),(R (R (R Z4845 u76 76) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5218 u91 91) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z5867,Z1077,Z1077⟩,⟨Z2409,Z7604,Z2409,Z2409⟩,Z3713⟩,⟨⟨(R u71 Z331 71),(R (R Z5444 u91 91) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6252,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2655,(R Z4010 u76 76)⟩,⟨⟨Z626,(R (R Z5568 u93 93) u117 117),Z626,Z626⟩,⟨Z1822,Z6596,Z1822,Z1822⟩,Z2911,Z4662⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5652 u96 96) u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2164,(R (R Z7017 u40 40) u104 104),Z2164,Z2164⟩,Z3357,(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5237 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),Z6008,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2451,(R (R Z7707 u40 40) u104 104),Z2451,Z2451⟩,Z3776⟩,⟨⟨(R u1 Z389 1),(R Z5498 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1605 u91 91) u93 93),Z6328,(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,Z2677,Z4118⟩,⟨⟨Z679,(R (R Z5586 u93 93) u124 124),Z679,Z679⟩,⟨Z1908,(R (R Z6680 u40 40) u104 104),Z1908,Z1908⟩,(R u121 Z2960 121),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R (R Z890 u20 20) u26 26),(R (R Z5694 u100 100) u117 117),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨(R u107 Z2223 107),Z7143,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3427,(R Z4965 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4989 u96 96) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z950 84),Z5776,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2262,Z7298,Z2262,Z2262⟩,Z3519⟩,⟨⟨Z268,Z5300,Z268,Z268⟩,⟨(R u84 Z1209 84),Z6112,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2548 121),(R (R Z7808 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨(R u90 Z486 90),(R (R Z5522 u93 93) u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1724,Z6428,Z1724,Z1724⟩,Z2825,(R Z4390 u93 93)⟩,⟨⟨(R u71 Z736 71),(R (R Z5613 u96 96) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1977,Z6820,Z1977,Z1977⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4826 u76 76) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5047 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),(R Z5853 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u126 Z2382 126),Z7535,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5431 u91 91) u96 96) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,Z6200,Z1358,Z1358⟩,Z2613,(R Z3915 u91 91)⟩,⟨⟨Z557,(R Z5545 u93 93),Z557,Z557⟩,⟨Z1765,Z6508,Z1765,Z1765⟩,(R Z2872 u117 117),(R Z4470 u100 100)⟩,⟨⟨Z776,(R Z5640 u96 96),Z776,Z776⟩,⟨(R u121 Z2115 121),Z6892,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5224 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R Z5872 u124 124),Z1082,Z1082⟩,⟨(R Z2426 u43 43),(R (R Z7625 u40 40) u104 104),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3738⟩,⟨⟨(R u7 Z335 7),(R (R Z5453 u91 91) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1554,Z6272,Z1554,Z1554⟩,Z2661,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨Z647,(R Z5574 u93 93),Z647,Z647⟩,⟨Z1832,Z6620,Z1832,Z1832⟩,(R (R Z2929 u104 104) u128 128),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u1 Z823 1),(R (R Z5661 u100 100) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2177,(R (R Z7063 u40 40) u104 104),Z2177,Z2177⟩,Z3376,(R Z4922 u91 91)⟩⟩,⟨⟨⟨Z156,(R Z5242 u96 96),Z156,Z156⟩,⟨(R u71 Z1163 71),Z6028,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7769,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3801⟩,⟨⟨(R u1 Z402 1),(R (R Z5503 u91 91) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u30 Z1620 30),Z6348,(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2693,(R Z4204 u96 96)⟩,⟨⟨Z696,(R (R Z5591 u96 96) u100 100),Z696,Z696⟩,⟨(R Z1923 u117 117),Z6704,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R u121 Z2964 121) u122 122),(R Z4774 u76 76)⟩,⟨⟨(R u90 Z899 90),(R Z5699 u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u107 Z2236 107),(R (R Z7163 u40 40) u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3437,(R Z4969 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5001 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1000 84),(R Z5783 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7442,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3546⟩,⟨⟨Z287,(R (R (R Z5418 u91 91) u93 93) u96 96),Z287,Z287⟩,⟨Z1224,Z6128,Z1224,Z1224⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7823 u40 40) u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3861⟩,⟨⟨Z499,(R (R Z5527 u93 93) u100 100),Z499,Z499⟩,⟨Z1743,Z6448,Z1743,Z1743⟩,Z2830,(R Z4412 u93 93)⟩,⟨⟨(R u71 Z745 71),(R Z5626 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1995 7),Z6849,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R (R Z4834 u76 76) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5052 u117 117) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u23 23),(R Z5857 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u126 Z2390 126),(R (R Z7547 u40 40) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3671⟩,⟨⟨(R u71 Z322 71),(R (R Z5436 u91 91) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1365 u28 28),(R (R Z6216 u40 40) u104 104),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2629,(R Z3959 u117 117)⟩,⟨⟨Z599,(R Z5550 u93 93),Z599,Z599⟩,⟨Z1788,Z6524,Z1788,Z1788⟩,Z2876,Z4562⟩,⟨⟨Z782,(R Z5644 u96 96),Z782,Z782⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6923,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3325,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5229 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,Z5972,Z1103,Z1103⟩,⟨Z2430,Z7661,Z2430,Z2430⟩,Z3757⟩,⟨⟨(R u7 Z340 7),(R Z5472 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1574 u23 23),Z6292,(R Z1574 u23 23),(R Z1574 u23 23)⟩,Z2665,Z4056⟩,⟨⟨Z652,(R Z5578 u93 93),Z652,Z652⟩,⟨(R Z1839 u40 40),Z6644,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u57 Z2945 57),(R (R Z4736 u76 76) u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R Z5668 u100 100) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2186 u122 122),Z7078,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3385,(R (R Z4952 u91 91) u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5246 u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1171 71),Z6044,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7775,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3820⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1674 1),Z6368,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2713 u100 100) u124 124),Z4232⟩,⟨⟨(R Z703 u94 94),(R (R Z5595 u96 96) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z6726 u40 40) u104 104),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u57 Z3022 57),(R (R (R Z4800 u76 76) u91 91) u96 96)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R (R Z5705 u100 100) u124 124),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u107 Z2240 107),(R (R Z7197 u40 40) u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3471,(R (R Z4975 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5035,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5827,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2336,Z7459,Z2336,Z2336⟩,Z3572⟩,⟨⟨Z292,(R (R Z5423 u91 91) u93 93),Z292,Z292⟩,⟨(R u57 Z1248 57),(R (R Z6152 u40 40) u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2587,(R (R Z7834 u40 40) u104 104),Z2587,Z2587⟩,Z3868⟩,⟨⟨(R Z518 u43 43),(R (R Z5531 u93 93) u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1757,Z6468,Z1757,Z1757⟩,Z2839,(R Z4432 u96 96)⟩,⟨⟨(R u71 Z751 71),(R (R Z5630 u96 96) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2018 71),(R (R Z6858 u40 40) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4839 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5056 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5861,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2401,Z7597,Z2401,Z2401⟩,Z3677⟩,⟨⟨(R u71 Z327 71),(R (R Z5440 u91 91) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1473 u61 61),Z6236,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2645,(R Z3984 u76 76)⟩,⟨⟨Z620,(R Z5563 u93 93),Z620,Z620⟩,⟨(R u107 Z1808 107),Z6576,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4646⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5648 u96 96) u117 117) u124 124),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2145,(R (R Z6987 u40 40) u104 104),Z2145,Z2145⟩,Z3341,(R Z4886 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5233 u93 93) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z5988,Z1118,Z1118⟩,⟨(R u107 Z2439 107),Z7697,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3761⟩,⟨⟨(R u71 Z363 71),(R (R Z5490 u91 91) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),Z6308,(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,Z2669,Z4100⟩,⟨⟨Z657,(R (R (R Z5582 u93 93) u117 117) u124 124),Z657,Z657⟩,⟨Z1879,Z6664,Z1879,Z1879⟩,(R u121 Z2956 121),(R Z4741 u76 76)⟩,⟨⟨Z864,(R Z5681 u100 100),Z864,Z864⟩,⟨(R u107 Z2217 107),(R (R Z7123 u40 40) u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3413,(R Z4960 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5254 u100 100) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,Z6060,Z1177,Z1177⟩,⟨Z2507,(R (R Z7782 u40 40) u104 104),Z2507,Z2507⟩,Z3826⟩,⟨⟨Z440,(R (R Z5514 u93 93) u96 96),Z440,Z440⟩,⟨(R u65 Z1694 65),(R (R Z6384 u40 40) u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4319 u91 91) u96 96)⟩,⟨⟨(R u7 Z713 7),(R Z5602 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1968,Z6764,Z1968,Z1968⟩,(R u121 Z3055 121),(R (R Z4812 u76 76) u91 91)⟩,⟨⟨(R u90 Z910 90),(R Z5741 u124 124),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2254,(R (R Z7243 u40 40) u104 104),Z2254,Z2254⟩,Z3491,(R (R Z4979 u96 96) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4985 u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5749 u117 117),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z2259,(R (R Z7273 u40 40) u104 104),Z2259,Z2259⟩,Z3505⟩,⟨⟨Z247,Z5291,Z247,Z247⟩,⟨(R (R Z1205 u20 20) u23 23),Z6092,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u121 Z2541 121),Z7792,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3835⟩,⟨⟨(R u90 Z483 90),(R (R (R Z5519 u93 93) u96 96) u124 124),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1704 65),Z6416,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2816 126),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z5610 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1974 u104 104),Z6810,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5044,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5834 u117 117),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2347,Z7484,Z2347,Z2347⟩,Z3642⟩,⟨⟨(R u7 Z306 7),(R (R Z5428 u91 91) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z6184,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,(R Z2610 u122 122),Z3884⟩,⟨⟨Z548,(R (R Z5540 u93 93) u124 124),Z548,Z548⟩,⟨(R Z1762 u100 100),Z6488,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2860,(R Z4460 u96 96)⟩,⟨⟨Z771,(R Z5637 u96 96),Z771,Z771⟩,⟨Z2083,(R (R Z6876 u40 40) u104 104),Z2083,Z2083⟩,(R Z3260 u128 128),(R (R Z4846 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5221 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1078 30),(R Z5868 u124 124),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2415,(R (R Z7607 u40 40) u104 104),Z2415,Z2415⟩,Z3733⟩,⟨⟨(R u71 Z332 71),(R (R Z5448 u91 91) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6260,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2656,(R Z4022 u76 76)⟩,⟨⟨Z629,(R (R Z5570 u93 93) u124 124),Z629,Z629⟩,⟨Z1826,Z6600,Z1826,Z1826⟩,(R (R Z2925 u104 104) u128 128),(R Z4666 u124 124)⟩,⟨⟨Z811,(R Z5655 u100 100),Z811,Z811⟩,⟨Z2166,Z7032,Z2166,Z2166⟩,Z3372,(R (R (R Z4899 u76 76) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5239 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z6012 u40 40) u104 104),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2454,(R (R Z7713 u40 40) u104 104),Z2454,Z2454⟩,Z3778⟩,⟨⟨(R u1 Z392 1),(R (R Z5499 u91 91) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1608 30),(R (R Z6332 u40 40) u104 104),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2678,Z4120⟩,⟨⟨Z680,(R (R Z5587 u96 96) u100 100),Z680,Z680⟩,⟨(R Z1920 u117 117),(R (R Z6684 u40 40) u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2961 121),(R (R Z4770 u76 76) u93 93)⟩,⟨⟨(R u90 (R u84 Z892 84) 90),(R Z5695 u100 100),(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨(R u107 Z2224 107),(R (R Z7147 u40 40) u104 104),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3428,(R (R Z4966 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4990 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u91 91),(R Z5777 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u107 Z2269 107),Z7303,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3521⟩,⟨⟨Z269,(R Z5301 u124 124),Z269,Z269⟩,⟨(R u84 Z1215 84),Z6116,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2556 u117 117),(R (R Z7809 u40 40) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3858⟩,⟨⟨(R Z488 u76 76),(R (R Z5524 u93 93) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1726,(R (R Z6432 u40 40) u104 104),Z1726,Z1726⟩,Z2826,(R Z4392 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5614 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1990 7),(R (R Z6824 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3197 126),(R (R Z4828 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5048,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5854,Z1023,Z1023⟩,⟨(R u126 Z2384 126),Z7537,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3651⟩,⟨⟨(R u71 Z319 71),(R (R Z5432 u91 91) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1361,Z6204,Z1361,Z1361⟩,Z2619,Z3947⟩,⟨⟨Z561,(R (R Z5547 u93 93) u117 117),Z561,Z561⟩,⟨Z1768,Z6512,Z1768,Z1768⟩,(R Z2873 u117 117),(R Z4490 u100 100)⟩,⟨⟨Z777,(R (R Z5641 u96 96) u124 124),Z777,Z777⟩,⟨(R u121 Z2117 121),(R (R Z6896 u40 40) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3319,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5225 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1087 30),Z5960,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2427 u43 43),(R (R Z7655 u40 40) u104 104),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3753⟩,⟨⟨(R u7 Z336 7),(R (R Z5460 u91 91) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1557,(R (R Z6276 u40 40) u104 104),Z1557,Z1557⟩,Z2662,(R Z4038 u76 76)⟩,⟨⟨(R Z649 u93 93),(R (R Z5575 u93 93) u124 124),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1833,Z6628,Z1833,Z1833⟩,(R (R Z2930 u104 104) u128 128),(R Z4724 u124 124)⟩,⟨⟨(R u1 Z825 1),(R Z5662 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2180,Z7064,Z2180,Z2180⟩,Z3378,(R Z4923 u93 93)⟩⟩,⟨⟨⟨Z159,(R (R Z5243 u96 96) u117 117),Z159,Z159⟩,⟨(R u71 Z1165 71),Z6032,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2481,(R (R Z7771 u40 40) u104 104),Z2481,Z2481⟩,Z3803⟩,⟨⟨(R u65 Z415 65),(R (R Z5505 u91 91) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,Z6352,Z1659,Z1659⟩,(R u84 Z2696 84),Z4216⟩,⟨⟨(R Z699 u94 94),(R (R Z5592 u96 96) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1924,Z6708,Z1924,Z1924⟩,Z3018,(R Z4777 u76 76)⟩,⟨⟨(R u90 (R u84 Z901 84) 90),(R (R Z5700 u100 100) u124 124),(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨(R u107 Z2237 107),(R (R Z7164 u40 40) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3443,(R Z4971 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5011,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5785 u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7453,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z289,(R (R (R Z5419 u91 91) u93 93) u100 100),Z289,Z289⟩,⟨(R u84 Z1227 84),Z6136,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7824 u40 40) u104 104),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3862⟩,⟨⟨Z514,(R (R (R Z5528 u93 93) u100 100) u117 117),Z514,Z514⟩,⟨Z1746,Z6452,Z1746,Z1746⟩,Z2833,(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z5627 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1996 7),(R (R Z6851 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3211,(R (R (R Z4836 u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5053 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1047 u23 23),(R (R Z5858 u117 117) u124 124),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u126 Z2391 126),Z7550,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3672⟩,⟨⟨(R u71 Z324 71),(R (R Z5437 u91 91) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 Z1450 30),Z6224,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2632,(R Z3967 u124 124)⟩,⟨⟨Z606,(R Z5559 u93 93),Z606,Z606⟩,⟨(R Z1789 u43 43),Z6528,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R Z2877 u117 117),Z4566⟩,⟨⟨Z788,(R (R Z5645 u96 96) u124 124),Z788,Z788⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6928,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3326,(R (R Z4866 u76 76) u124 124)⟩⟩,⟨⟨⟨Z87,(R Z5230 u93 93),Z87,Z87⟩,⟨Z1105,Z5976,Z1105,Z1105⟩,⟨(R u107 Z2433 107),(R (R Z7668 u40 40) u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3758⟩,⟨⟨(R u7 Z342 7),(R (R Z5484 u91 91) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1577 u23 23),Z6296,(R Z1577 u23 23),(R Z1577 u23 23)⟩,Z2666,(R Z4068 u93 93)⟩,⟨⟨Z653,(R (R Z5579 u93 93) u124 124),Z653,Z653⟩,⟨(R Z1844 u40 40),Z6652,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5669 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2187 u122 122),(R (R Z7090 u40 40) u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3386,(R (R Z4953 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5248 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z6048,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z7777 u40 40) u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3823⟩,⟨⟨(R u65 Z424 65),(R (R Z5510 u93 93) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1675 1),Z6372,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2735,Z4236⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5596 u96 96) u100 100) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1956,(R (R Z6743 u40 40) u104 104),Z1956,Z1956⟩,(R u57 Z3029 57),(R (R (R Z4801 u76 76) u91 91) u100 100)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z5706 u100 100),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u107 Z2241 107),(R (R Z7210 u40 40) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3472,(R Z4976 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5036,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5828 u117 117),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2342,(R (R Z7463 u40 40) u104 104),Z2342,Z2342⟩,Z3591⟩,⟨⟨Z293,(R (R Z5424 u91 91) u93 93),Z293,Z293⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6168,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2598,(R (R Z7843 u40 40) u104 104),Z2598,Z2598⟩,Z3875⟩,⟨⟨(R Z519 u43 43),(R Z5532 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1758,Z6472,Z1758,Z1758⟩,(R Z2848 u23 23),(R Z4445 u96 96)⟩,⟨⟨Z754,(R Z5631 u96 96),Z754,Z754⟩,⟨(R u71 Z2019 71),(R (R Z6864 u40 40) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4842 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5208 u91 91) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5862 u124 124),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2403,(R (R Z7600 u40 40) u104 104),Z2403,Z2403⟩,Z3707⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5441 u91 91) u96 96) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6240,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2646,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z621,(R (R Z5564 u93 93) u124 124),Z621,Z621⟩,⟨(R Z1814 u100 100),Z6580,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2900 u54 54) u64 64),Z4648⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5649 u96 96) u117 117),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6990,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3351,(R (R Z4887 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5234 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),Z5996,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2440 107),(R (R Z7700 u40 40) u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3762⟩,⟨⟨(R u71 Z365 71),(R Z5493 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),Z6316,(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,Z2671,Z4102⟩,⟨⟨(R u30 Z660 30),(R (R Z5583 u93 93) u117 117),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1885,Z6668,Z1885,Z1885⟩,(R u121 Z2957 121),(R Z4744 u76 76)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5686 u100 100),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u107 Z2220 107),Z7137,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3422,(R Z4961 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5255 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,Z6068,Z1182,Z1182⟩,⟨(R u57 Z2509 57),Z7785,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3827⟩,⟨⟨Z453,(R (R Z5515 u93 93) u96 96),Z453,Z453⟩,⟨(R u65 Z1695 65),Z6392,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2809 126),(R (R Z4320 u91 91) u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R Z5604 u96 96) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1969,(R (R Z6774 u40 40) u104 104),Z1969,Z1969⟩,(R u121 (R u107 Z3056 107) 121),(R (R (R Z4813 u76 76) u93 93) u96 96)⟩,⟨⟨Z917,Z5742,Z917,Z917⟩,⟨Z2255,Z7257,Z2255,Z2255⟩,Z3498,(R Z4980 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22001 ok22001)
