import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s15771 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053968764695822438) (lf 155653) (lf 155653)) (lf 3154468903) (lf 15638257893) (lf 112161730035788)) (node (node (lf 1433745) (lf 999917873659625480) (lf 1433745) (lf 1433745)) (lf 516145) (lf 1720444884563509310) (lf 12081004670)) (node (node (lf 87421711769747) (lf 792721499911225376) (lf 87421711769747) (lf 87421711769747)) (lf 7449862223) (lf 3318163) (lf 112162266546252)) (node (node (lf 11611185285) (lf 118760007041086) (lf 11611185285) (lf 11611185285)) (lf 1558295504352788506) (lf 125356405981195) (lf 8634103147273783115830))) (node (node (node (lf 1409359877) (lf 675614715459846152) (lf 1409359877) (lf 1409359877)) (lf 11879702701) (lf 69826572574827) (lf 126455918067814)) (node (node (lf 3288604689) (lf 118757993480212) (lf 3288604689) (lf 3288604689)) (lf 5704884293) (lf 3293453) (lf 963886880033259604)) (node (node (lf 10738704524) (lf 972886381901168672) (lf 10738704524) (lf 10738704524)) (lf 14027432081) (lf 3441009) (lf 1026940573888315482)) (node (node (lf 15503515811) (lf 1071984267414585406) (lf 15503515811) (lf 15503515811)) (lf 14967054497) (lf 117656804786262) (lf 1053958873520357460))) (node (node (node (lf 1368199) (lf 7674593206973476683784) (lf 1368199) (lf 1368199)) (lf 101167217918116) (lf 974947) (lf 128655343976554)) (node (node (lf 12013756563) (lf 130857453862932) (lf 12013756563) (lf 12013756563)) (lf 5436399685) (lf 3490073) (lf 125355869323364)) (node (node (lf 12819095703) (lf 118758396428326) (lf 12819095703) (lf 12819095703)) (lf 1744981) (lf 3416479) (lf 128654941077610)) (node (lf 12416589961) (lf 15772459235) (lf 98967590469656) (lf 8412679180088710447180))) (node (node (node (lf 1207006482650996746) (lf 7305766411889671651336) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 101717040857240) (lf 8121147447) (lf 125354795532388)) (node (node (lf 7896026205551489900678) (lf 1044939577221431318) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8634058124478159274122) (lf 3522871) (lf 100067638706230)) (node (node (lf 11476983971) (lf 972891880533131312) (lf 11476983971) (lf 11476983971)) (lf 119311441649815) (lf 12080873479) (lf 8633995060882726027318)) (node (lf 129205167038635) (lf 15571132580) (lf 102264782962712) (lf 8486529211176512684116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128651317149802) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040468655) (lf 1630363545429098570) (lf 125355869569124)) (node (node (lf 1695883) (lf 1044926382410612748) (lf 1695883) (lf 1695883)) (lf 175926021586976) (lf 3260675) (lf 1053942379906416694)) (node (node (lf 120407060603027) (lf 118759605141536) (lf 120407060603027) (lf 120407060603027)) (lf 13893198023) (lf 3391845) (lf 1026937275353432148)) (node (node (lf 15369281669) (lf 7674737351848366751806) (lf 15369281669) (lf 15369281669)) (lf 122060489179290) (lf 128654940913675) (lf 1035927978309894198))) (node (node (node (lf 4630814725) (lf 1044917586049024008) (lf 4630814725) (lf 4630814725)) (lf 3691405347) (lf 69826438324327) (lf 12080873598)) (node (node (lf 10805715085) (lf 104458168549396) (lf 10805715085) (lf 10805715085)) (lf 55531042086981) (lf 3260687) (lf 116559776186452)) (node (node (lf 2080595991) (lf 855774093717782564) (lf 2080595991) (lf 2080595991)) (lf 6107603027) (lf 3391859) (lf 119858848006234)) (node (node (lf 8486322024707295297670) (lf 999913472794427460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1777873) (lf 1026940568519524363) (lf 1053967669613379684))) (node (node (node (lf 1138699) (lf 7010555456314998652936) (lf 1138699) (lf 1138699)) (lf 1499191) (lf 679987) (lf 1053954473460580428)) (node (node (lf 10182981044251920580612) (lf 7305631311597431685142) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 180325276221448) (lf 3178789) (lf 128654404206698)) (node (node (lf 1297054836638023696) (lf 127557845696550) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 14497259730) (lf 3441023) (lf 918836590779400246)) (node (lf 828759099600830600) (lf 15504007363) (lf 94568201519128) (lf 1026932873280389196))) (node (node (node (lf 95118293082253) (lf 8781505937789120135176) (lf 95118293082253) (lf 95118293082253)) (lf 104466155389082) (lf 7986798679) (lf 10470015096)) (node (node (lf 13745439023113) (lf 7674737329858134196246) (lf 13745439023113) (lf 13745439023113)) (lf 1495237412451287052) (lf 3342663) (lf 119859251150938)) (node (node (lf 1351717) (lf 1071961177267748926) (lf 1351717) (lf 1351717)) (lf 9076770979996205891734) (lf 126455380754443) (lf 8486457137089800208438)) (node (lf 6862972516324592599178) (lf 13208400242012121219110) (lf 954846691403137048) (lf 1053958868554301524)))) (node (node (node (node (lf 1335431) (lf 855758700151996424) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 131407411765419) (lf 11544002686)) (node (node (lf 1433759) (lf 101165136265236) (lf 1433759) (lf 1433759)) (lf 15235342531) (lf 3547567) (lf 125356809224292)) (node (node (lf 6862900449933387776138) (lf 8781505950983259668512) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 16040714439) (lf 3359079) (lf 116560313122900)) (node (node (lf 125906229436549) (lf 972888582937722942) (lf 125906229436549) (lf 125906229436549)) (lf 69825364451359) (lf 12080734328) (lf 100063612108854))) (node (node (node (lf 90169349832837) (lf 720650711733633032) (lf 90169349832837) (lf 90169349832837)) (lf 12148170915) (lf 131407344877774) (lf 1026920781068402742)) (node (node (lf 11879456905) (lf 114354578554900) (lf 11879456905) (lf 11879456905)) (lf 98531217821735768159698950) (lf 3227925) (lf 1053959972092461142)) (node (node (lf 6375596055) (lf 8191147093527231856678) (lf 6375596055) (lf 6375596055)) (lf 14698586323) (lf 3408249) (lf 125356406145124)) (node (node (lf 12416589991) (lf 130856380121156) (lf 12416589991) (lf 12416589991)) (lf 122060287901856) (lf 125352782102539) (lf 126456320475238))) (node (node (node (lf 614411) (lf 855785093397463048) (lf 614411) (lf 614411)) (lf 105015777091735) (lf 2023603) (lf 1035944472997576788)) (node (node (lf 84022336846697872777953286) (lf 972868789043773462) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 129206509478091) (lf 3162407) (lf 918834391621926966)) (node (node (lf 725166411895472272) (lf 127557845729322) (lf 725166411895472272) (lf 725166411895472272)) (lf 1761367) (lf 117656804573195) (lf 1035930181091246134)) (node (lf 1044936280432230536) (lf 1876069) (lf 1035926880543096856) (lf 1053954471447314508))) (node (node (node (lf 112711552835717) (lf 127552476184584) (lf 112711552835717) (lf 112711552835717)) (lf 8523341855) (lf 16577650871) (lf 116560313548884)) (node (node (lf 1261021641035644936) (lf 127557845565462) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 114362968260748) (lf 3391829) (lf 12483723376)) (node (node (lf 160535408844804) (lf 122058139484228) (lf 160535408844804) (lf 160535408844804)) (lf 119311441764505) (lf 12483723275) (lf 8412679167994082541622)) (node (lf 95119232770189) (lf 135805324288199) (lf 1026904285978066968) (lf 1035945570495938646)))) (node (node (node (node (lf 1597587) (lf 118756382769160) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 129207784521898) (lf 116560313417812)) (node (node (lf 2214731789) (lf 127553415331860) (lf 2214731789) (lf 2214731789)) (lf 5704818755) (lf 3227913) (lf 12483657848)) (node (node (lf 88521223397517) (lf 999887084515262496) (lf 88521223397517) (lf 88521223397517)) (lf 7583965263) (lf 3457387) (lf 1053959972629332054)) (node (node (lf 10847144907794593103878) (lf 1044949475510583358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14967070927) (lf 12483166219) (lf 1053954475473846348))) (node (node (node (lf 319495) (lf 1044923083607244808) (lf 319495) (lf 319495)) (lf 12282388627) (lf 62129856716849) (lf 100066028142646)) (node (node (lf 1812111379) (lf 118761215098900) (lf 1812111379) (lf 1812111379)) (lf 963883583311200390) (lf 3227927) (lf 1035953270164340836)) (node (node (lf 12819112095) (lf 7674701309857208188966) (lf 12819112095) (lf 12819112095)) (lf 14430134467) (lf 3506553) (lf 126455917772902)) (node (node (lf 15637733513) (lf 127557845958726) (lf 15637733513) (lf 15637733513)) (lf 6778806339) (lf 102265051611160) (lf 8634031101774372962380))) (node (node (node (lf 1663115) (lf 118759604944904) (lf 1663115) (lf 1663115)) (lf 12416639157) (lf 135255098540210) (lf 117658214072406)) (node (node (lf 118209782145171) (lf 118759605059606) (lf 118209782145171) (lf 118209782145171)) (lf 8043708269824413548682) (lf 3195179) (lf 1026920782679015478)) (node (node (lf 2886000675) (lf 936845484885573680) (lf 2886000675) (lf 2886000675)) (lf 12618104419007622332438) (lf 981868290710913048) (lf 102266796228662)) (node (lf 10994736874783047434250) (lf 195719848296484) (lf 837769596450029592) (lf 8486466160781729382484))) (node (node (node (lf 7527046286980976582794) (lf 1044943974328483848) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 105015844192430) (lf 3080313) (lf 126455918198886)) (node (node (lf 972865490711134344) (lf 7305649331493499338784) (lf 972865490711134344) (lf 972865490711134344)) (lf 5436465223) (lf 3359067) (lf 963882482523619404)) (node (node (lf 99517413499043) (lf 118761215950928) (lf 99517413499043) (lf 99517413499043)) (lf 1794139) (lf 117659824472071) (lf 963870384271835190)) (node (lf 95119165653132) (lf 9076870068535266394310) (lf 83571340410904) (lf 1035953267077333092))))) (node (node (node (node (node (lf 286725) (lf 126451891175526) (lf 286725) (lf 286725)) (lf 7449468971) (lf 15638249700) (lf 116559776546900)) (node (node (lf 1695889) (lf 127557845450760) (lf 1695889) (lf 1695889)) (lf 516129) (lf 1720444884026638398) (lf 102266796605494)) (node (node (lf 102815008792731) (lf 7305703374689027883040) (lf 102815008792731) (lf 102815008792731)) (lf 14027448523) (lf 3342687) (lf 112162266611788)) (node (node (lf 15369347237) (lf 999903577189679166) (lf 15369347237) (lf 15369347237)) (lf 12765570287405265141786) (lf 125356406300772) (lf 1026920778115612726))) (node (node (node (lf 2483101701) (lf 7305586267904576503816) (lf 2483101701) (lf 2483101701)) (lf 11879686289) (lf 69826572574823) (lf 128654941323370)) (node (node (lf 5436088337) (lf 127554086502420) (lf 5436088337) (lf 5436088337)) (lf 6778626117) (lf 3162383) (lf 1026937274816561236)) (node (node (lf 1302559) (lf 1044943975939096608) (lf 1302559) (lf 1302559)) (lf 114912791199888) (lf 3457393) (lf 1035947773143072858)) (node (node (lf 12282355879) (lf 118760543928388) (lf 12282355879) (lf 12282355879)) (lf 1827025) (lf 117655261069323) (lf 116560715710548))) (node (node (node (lf 1630343) (lf 972868788104249352) (lf 1630343) (lf 1630343)) (lf 12349513906) (lf 974931) (lf 12483526768)) (node (node (lf 14161240211) (lf 7010456384819777716246) (lf 14161240211) (lf 14161240211)) (lf 4765294601) (lf 3244315) (lf 126455380836454)) (node (node (lf 14966579351) (lf 999890383050145830) (lf 14966579351) (lf 14966579351)) (lf 46734814781461) (lf 3359103) (lf 12080578672)) (node (lf 15637881009) (lf 15369789635) (lf 954857689203769368) (lf 963882477960216652))) (node (node (node (lf 1207006482449645572) (lf 7674701293364533772296) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 105015911211163) (lf 8523800679) (lf 125354795581540)) (node (node (lf 7896026205551422750854) (lf 891795194289618966) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1679437) (lf 3350935) (lf 100067638755382)) (node (node (lf 12013887651) (lf 104465953226814) (lf 12013887651) (lf 12013887651)) (lf 9076798002144061571270) (lf 12483526795) (lf 918834387998048310)) (node (lf 102816082649251) (lf 1892455) (lf 8412670144302153367576) (lf 1026937271326900308)))) (node (node (node (node (lf 1204357) (lf 8456700016) (lf 1204357) (lf 1204357)) (lf 11745452199) (lf 1630363545429098538) (lf 126455381196902)) (node (node (lf 1302663) (lf 118759604977676) (lf 1302663) (lf 1302663)) (lf 4765294659) (lf 3318163) (lf 100067101769782)) (node (node (lf 120409073885339) (lf 855771894694527008) (lf 120409073885339) (lf 120409073885339)) (lf 14966972619) (lf 3424613) (lf 1035944474608189524)) (node (node (lf 99517413499013) (lf 972886383914434622) (lf 99517413499013) (lf 99517413499013)) (lf 120410617757850) (lf 12080513035) (lf 1053942375879884854))) (node (node (node (lf 9463472261) (lf 693629113969360904) (lf 9463472261) (lf 9463472261)) (lf 3691405331) (lf 61030076833839) (lf 102266796474422)) (node (node (lf 11879456909) (lf 936853181466918932) (lf 11879456909) (lf 11879456909)) (lf 5839118407) (lf 3293455) (lf 116559776251988)) (node (node (lf 4228112411) (lf 1044939578160955428) (lf 4228112411) (lf 4228112411)) (lf 6107619411) (lf 3424627) (lf 119858848055386)) (node (node (lf 12416508069) (lf 127557308121156) (lf 12416508069) (lf 12416508069)) (lf 14564335777) (lf 119854284357643) (lf 125356808732772))) (node (node (node (lf 106507) (lf 792708305771692040) (lf 106507) (lf 106507)) (lf 34638307581975) (lf 1666396739890462770) (lf 112160655933516)) (node (node (lf 1243039678052057092) (lf 972865490508840982) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1663051) (lf 3195173) (lf 11543707760)) (node (node (lf 10805829789) (lf 1044957170481479718) (lf 10805829789) (lf 10805829789)) (lf 14497259730) (lf 3473791) (lf 954865387798429750)) (node (lf 1044936280432230564) (lf 15504007331) (lf 819754098428919832) (lf 1026932873683042380))) (node (node (node (lf 112710479126669) (lf 891787497708224520) (lf 112710479126669) (lf 112710479126669)) (lf 102816283967642) (lf 7986667575) (lf 100067639132214)) (node (node (lf 18143619768329) (lf 972886381230080022) (lf 18143619768329) (lf 18143619768329)) (lf 1495239061920055308) (lf 3457353) (lf 125356809289828)) (node (node (lf 160531180961796) (lf 108863999754308) (lf 160531180961796) (lf 160531180961796)) (lf 9076798002144061472918) (lf 128654404042763) (lf 8634031089679745056822)) (node (lf 8633859947400709554314) (lf 13208400238163494748198) (lf 954846691940007960) (lf 1053958869493825620)))) (node (node (node (node (lf 1335435) (lf 74771354255368) (lf 1335435) (lf 1335435)) (lf 16040452263) (lf 130857656139978) (lf 100067639001142)) (node (node (lf 1695903) (lf 82467935666196) (lf 1695903) (lf 1695903)) (lf 14161633475) (lf 3383707) (lf 126456320852070)) (node (node (lf 8043492070650799079562) (lf 891800691847757856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 16040845519) (lf 3457383) (lf 116560313172052)) (node (node (lf 8412526040113556504708) (lf 1044946176975650878) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69825364418591) (lf 12080627723) (lf 100064014762038))) (node (node (node (lf 1105927) (lf 7305631303900850290696) (lf 1105927) (lf 1105927)) (lf 12148170899) (lf 131407344877742) (lf 1035927980323160118)) (node (node (lf 14027071633) (lf 936857579513495572) (lf 14027071633) (lf 14027071633)) (lf 127007486173379) (lf 3277077) (lf 117659287879766)) (node (node (lf 6375858207) (lf 936849888703545382) (lf 6375858207) (lf 6375858207)) (lf 14295916739) (lf 3424633) (lf 125356406194276)) (node (node (lf 15637815463) (lf 127558247759940) (lf 15637815463) (lf 15637815463)) (lf 1859683) (lf 128652189565034) (lf 128655343616106))) (node (node (node (lf 1155211) (lf 101164197117960) (lf 1155211) (lf 1155211)) (lf 9076653869361651925158) (lf 1859795) (lf 116558702444628)) (node (node (lf 84023517438318590189256710) (lf 972874286601994262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 129206375243971) (lf 3211559) (lf 954863188640956470)) (node (node (lf 2617548835) (lf 855780690787549232) (lf 2617548835) (lf 2617548835)) (lf 52232641372183) (lf 918817895927611416) (lf 1053944579600760886)) (node (lf 1044936280432214152) (lf 195719848542276) (lf 98966247964696) (lf 112158240014412))) (node (node (node (lf 112711552966797) (lf 7674737322161552801800) (lf 112711552966797) (lf 112711552966797)) (lf 105015911309487) (lf 25233924214) (lf 117659825176662)) (node (node (lf 119307817394313) (lf 1071984264730230806) (lf 119307817394313) (lf 119307817394313)) (lf 114362968260748) (lf 3473749) (lf 12483723384)) (node (node (lf 11611185315) (lf 936857586492899398) (lf 11611185315) (lf 11611185315)) (lf 14564384921) (lf 112162266251275) (lf 8486466144289054965814)) (node (lf 792728653582860428) (lf 128108608413863) (lf 1035911485232824344) (lf 1026940570264436826)))) (node (node (node (node (lf 1597603) (lf 999873890375335944) (lf 1597603) (lf 1597603)) (lf 7583703087) (lf 1071985919098699946) (lf 117659825045590)) (node (node (lf 3288473613) (lf 101165807435796) (lf 3288473613) (lf 3288473613)) (lf 6778560579) (lf 3293449) (lf 12483657854)) (node (node (lf 10738704538) (lf 127554086797344) (lf 10738704538) (lf 10738704538)) (lf 7583965261) (lf 3285391) (lf 117659824685142)) (node (node (lf 10847144912192639614982) (lf 8781587032269226901566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 122610245099679) (lf 112157702848523) (lf 112162669199436))) (node (node (node (lf 581639) (lf 828753600028393480) (lf 581639) (lf 581639)) (lf 12550824099) (lf 202317723713616) (lf 112162669559884)) (node (node (lf 3422724115) (lf 999913472794427412) (lf 3422724115) (lf 3422724115)) (lf 1035941177349128326) (lf 3277079) (lf 1053967668673855588)) (node (node (lf 10671579287) (lf 972881984257245222) (lf 10671579287) (lf 10671579287)) (lf 14430134419) (lf 3539321) (lf 126455917822054)) (node (node (lf 12416491657) (lf 127557846040656) (lf 12416491657) (lf 12416491657)) (lf 6778806307) (lf 1026906487148806168) (lf 954875278705459276))) (node (node (node (lf 1155085) (lf 999900281473581064) (lf 1155085) (lf 1155085)) (lf 101717107974297) (lf 8523817079) (lf 1035953269090599012)) (node (node (lf 6715326495144419672198) (lf 855766397136388118) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8634004080183119200394) (lf 3244331) (lf 1035927981933772854)) (node (node (lf 3422871587) (lf 118759067516976) (lf 3422871587) (lf 3422871587)) (lf 119311441748167) (lf 1035911486239457304) (lf 7822338321638029361206)) (node (lf 102816082665643) (lf 15571132642) (lf 819738703118647320) (lf 8634040113371674230868))) (node (node (node (lf 7527046286980775231620) (lf 972888579313844232) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 105015844192414) (lf 69826438225983) (lf 128654941454442)) (node (node (lf 972878685320454294) (lf 747685503637438496) (lf 972878685320454294) (lf 972878685320454294)) (lf 5302214727) (lf 3391835) (lf 981896881033134156)) (node (node (lf 125905692565667) (lf 15571026104) (lf 125905692565667) (lf 125905692565667)) (lf 52232909840411) (lf 117659824472075) (lf 8412697182392592056374)) (node (lf 96768634421388) (lf 9076870068535266394278) (lf 12081004700) (lf 1053967664647323748))))) (node (node (node (node (node (lf 286731) (lf 126452293894246) (lf 286731) (lf 286731)) (lf 4228243495) (lf 1925227) (lf 117659288174678)) (node (node (lf 1302667) (lf 1071984263790706696) (lf 1302667) (lf 1302667)) (lf 4228259873) (lf 3162371) (lf 963870387358842934)) (node (node (lf 120407194837147) (lf 101165807730720) (lf 120407194837147) (lf 120407194837147)) (lf 14027448519) (lf 3514795) (lf 112162266660940)) (node (node (lf 12148056197) (lf 127556100063294) (lf 12148056197) (lf 12148056197)) (lf 122060489244874) (lf 126455917625355) (lf 1026920779055136822))) (node (node (node (lf 2483134469) (lf 7674521149379438624776) (lf 2483134469) (lf 2483134469)) (lf 97318457409680) (lf 69826572574799) (lf 12080873584)) (node (node (lf 5436219409) (lf 104465953177620) (lf 5436219409) (lf 5436219409)) (lf 6778691653) (lf 3211535) (lf 1035944474071318612)) (node (node (lf 2214846487) (lf 127557845647392) (lf 2214846487) (lf 2214846487)) (lf 1728595) (lf 3482023) (lf 1053962171652587610)) (node (node (lf 15503581351) (lf 127556636950596) (lf 15503581351) (lf 15503581351)) (lf 14966988961) (lf 117656804851798) (lf 116560715825236))) (node (node (node (lf 9739988966106397196292) (lf 765686708007419912) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12148162724) (lf 811091) (lf 12483526776)) (node (node (lf 945853788618670227) (lf 8191048005539336503318) (lf 945853788618670227) (lf 945853788618670227)) (lf 5436399625) (lf 3178785) (lf 128654404092010)) (node (node (lf 14966841503) (lf 972886382303821862) (lf 14966841503) (lf 14966841503)) (lf 186922681647172) (lf 3383707) (lf 12080627824)) (node (lf 15637815433) (lf 15369789603) (lf 1026915283241828376) (lf 8486529206778466173004))) (node (node (node (lf 86321394720901) (lf 972881982243979272) (lf 86321394720901) (lf 86321394720901)) (lf 104466155454634) (lf 8523800663) (lf 1053968767111741542)) (node (node (lf 1253401) (lf 936831191234412566) (lf 1253401) (lf 1253401)) (lf 44535388921925) (lf 3522881) (lf 112162669756492)) (node (node (lf 15235113123) (lf 118760007991358) (lf 15235113123) (lf 15235113123)) (lf 8191327264458147414166) (lf 10469900299) (lf 7896161326730020814902)) (node (lf 129204361715875) (lf 61029808136231) (lf 8486457120597125791768) (lf 1026937271729553492)))) (node (node (node (node (lf 1335429) (lf 972854494452875272) (lf 1335429) (lf 1335429)) (lf 12819226795) (lf 1630363545428901930) (lf 128654404452458)) (node (node (lf 1433735) (lf 1044939576550342668) (lf 1433735) (lf 1433735)) (lf 13624729795) (lf 3482023) (lf 116560716202068)) (node (node (lf 120409073901723) (lf 7674701306558673305632) (lf 120409073901723) (lf 120409073901723)) (lf 16040714443) (lf 3457381) (lf 1053958873117704276)) (node (node (lf 125906229502117) (lf 1044943977952362558) (lf 125906229502117) (lf 125906229502117)) (lf 1826911) (lf 12080734320) (lf 1053942376416755766))) (node (node (node (lf 11074084997) (lf 7674539163777948139528) (lf 11074084997) (lf 11074084997)) (lf 12282405043) (lf 131407411994831) (lf 954863187030343734)) (node (node (lf 14026940557) (lf 127556100014100) (lf 14026940557) (lf 14026940557)) (lf 6912860231) (lf 3178773) (lf 116559776301140)) (node (node (lf 6375596059) (lf 972891879727824932) (lf 6375596059) (lf 6375596059)) (lf 6107586579) (lf 3252619) (lf 1053967669210726500)) (node (node (lf 11208532105) (lf 122060286967876) (lf 11208532105) (lf 11208532105)) (lf 1777825) (lf 1053967664244621323) (lf 125356808847460))) (node (node (node (lf 221195) (lf 7674638242969750470664) (lf 221195) (lf 221195)) (lf 11437512784544503578662) (lf 2023651) (lf 112160656048204)) (node (node (lf 1237015) (lf 1044923084546768918) (lf 1237015) (lf 1237015)) (lf 58829979623499) (lf 3227941) (lf 11543756920)) (node (node (lf 10805813401) (lf 972881984525680682) (lf 10805813401) (lf 10805813401)) (lf 1745106) (lf 83571943604235) (lf 963872587053187126)) (node (lf 1044931881714614408) (lf 15772442819) (lf 102266662223896) (lf 8634112166567665778764))) (node (node (node (lf 95118293049477) (lf 118756383162376) (lf 95118293049477) (lf 95118293049477)) (lf 1564735) (lf 16577781975) (lf 12483723436)) (node (node (lf 18143619751945) (lf 8191246163922941165590) (lf 18143619751945) (lf 18143619751945)) (lf 114912724082829) (lf 3391821) (lf 126456320917606)) (node (node (lf 1315106069256880132) (lf 114361557975108) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 9076798001593970114710) (lf 11543863416) (lf 954863184077553718)) (node (lf 8633913990596238000266) (lf 128108608643271) (lf 981868289704280088) (lf 8634103164865969160278)))) (node (node (node (node (lf 1597579) (lf 891787497707831304) (lf 1597579) (lf 1597579)) (lf 16040583343) (lf 130857656139946) (lf 12483723420)) (node (node (lf 1695919) (lf 891795194289242132) (lf 1695919) (lf 1695919)) (lf 15235375299) (lf 3178761) (lf 128655344107626)) (node (node (lf 8043618172539944263818) (lf 936836688792551456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 8781650092566125297862) (lf 3391851) (lf 1026938374865059926)) (node (node (lf 1368103) (lf 972891881472655422) (lf 1368103) (lf 1368103)) (lf 12913148743045081579550) (lf 125356808634379) (lf 100064014827574))) (node (node (node (lf 73735) (lf 7674566185375712411656) (lf 73735) (lf 73735)) (lf 12550856883) (lf 131407344681134) (lf 1053942378832674870)) (node (node (lf 14027202705) (lf 118760543928340) (lf 14027202705) (lf 14027202705)) (lf 127008023044291) (lf 3162391) (lf 119858311135322)) (node (node (lf 10805829787) (lf 118759605190694) (lf 10805829787) (lf 10805829787)) (lf 14295916691) (lf 3449251) (lf 1053968768722354278)) (node (node (lf 12416508041) (lf 972891882009526342) (lf 12416508041) (lf 12416508041)) (lf 6913040483) (lf 8456634379) (lf 12483281016))) (node (node (node (lf 1269899) (lf 891813890416492552) (lf 1269899) (lf 1269899)) (lf 9076626847213796245654) (lf 1859763) (lf 1026938373254447190)) (node (node (lf 84023517546408279781031942) (lf 855785094336987158) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 129207314784459) (lf 3227943) (lf 963870387895713846)) (node (node (lf 2885984291) (lf 7674701315354766327856) (lf 2885984291) (lf 2885984291)) (lf 65426780905495) (lf 954846692946640920) (lf 102266796113974)) (node (lf 1400875) (lf 195719848542244) (lf 98966248030232) (lf 112158642667596))) (node (node (node (lf 6346382602072256233604) (lf 972886380290555912) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105015911309471) (lf 25233924214) (lf 119858848432218)) (node (node (lf 119309428072601) (lf 7674701303260138422298) (lf 119309428072601) (lf 119309428072601)) (lf 13758972044) (lf 3490133) (lf 12483723390)) (node (node (lf 12148056227) (lf 118760544862278) (lf 12148056227) (lf 12148056227)) (lf 14564368537) (lf 116560312827911) (lf 8634040096878999814198)) (node (lf 96768634470564) (lf 135805726941383) (lf 1053925883742339096) (lf 8634112179761805312100)))) (node (node (node (node (lf 7158066364012550996100) (lf 127552475791368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7583703057) (lf 1957999) (lf 119858848301146)) (node (node (lf 2214731785) (lf 87965493886996) (lf 2214731785) (lf 2214731785)) (lf 55530505150531) (lf 3195149) (lf 954875282731991116)) (node (node (lf 87971467575436) (lf 7453376406470775062560) (lf 87971467575436) (lf 87971467575436)) (lf 7583965201) (lf 3375473) (lf 117659824750678)) (node (node (lf 10847144912193109417990) (lf 127557845893182) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 14967054545) (lf 116555749425163) (lf 112162669314124))) (node (node (node (lf 1122439) (lf 747672309497905160) (lf 1122439) (lf 1122439)) (lf 12550824083) (lf 202317723713584) (lf 116560716070996)) (node (node (lf 10403111059) (lf 122060286967828) (lf 10403111059) (lf 10403111059)) (lf 1035945575395639430) (lf 3293463) (lf 125355869208676)) (node (node (lf 12819095707) (lf 1044939578295173158) (lf 12819095707) (lf 12819095707)) (lf 14698569923) (lf 3187075) (lf 128654940962922)) (node (node (lf 15637880997) (lf 1071975472529522768) (lf 15637880997) (lf 15637880997)) (lf 7181492323) (lf 1035913686403563544) (lf 954875279242330188))) (node (node (node (lf 1206973497100812292) (lf 1071957875511640072) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 12416639129) (lf 8121147495) (lf 1053967667600113764)) (node (node (lf 7895918115861830975622) (lf 7674701301061115166742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8634058124478226456714) (lf 3244337) (lf 1053942380443287606)) (node (node (lf 6644097059) (lf 999895880608284720) (lf 6644097059) (lf 6644097059)) (lf 122610110881991) (lf 83571944390680) (lf 8412634131997808754742)) (node (lf 129204361732267) (lf 127558718603428) (lf 1053944577587494936) (lf 963886876006727764))) (node (node (node (lf 81605370723245044590002182) (lf 972891877848776712) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 105015844126878) (lf 1720444884563640414) (lf 12081004656)) (node (node (lf 1269787) (lf 7305658338692754096160) (lf 1269787) (lf 1269787)) (lf 6375989323) (lf 3473755) (lf 1026932877306921036)) (node (node (lf 125906229436579) (lf 891817184522174526) (lf 125906229436579) (lf 125906229436579)) (lf 1558297154224275530) (lf 119858847760395) (lf 981884782781349942)) (node (lf 1433647) (lf 9076843046387410583718) (lf 100067102130230) (lf 1053967665586847844))))) (node (node (node (node (node (lf 286739) (lf 128650914431082) (lf 286739) (lf 286739)) (lf 11879702699) (lf 61030076604459) (lf 119858311430234)) (node (node (lf 1433739) (lf 7305631306099873546252) (lf 1433739) (lf 1433739)) (lf 401441) (lf 3227907) (lf 1026920782142144566)) (node (node (lf 102814874558611) (lf 891813892027105312) (lf 102814874558611) (lf 102814874558611)) (lf 16040730831) (lf 3375461) (lf 981901279079645268)) (node (node (lf 15369412773) (lf 1071961172301348926) (lf 15369412773) (lf 15369412773)) (lf 122060489244826) (lf 128654940913671) (lf 8634112154473037873206))) (node (node (node (lf 4630683653) (lf 972859992011096072) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 69826572574767) (lf 12080873592)) (node (node (lf 9731940489) (lf 14497021972) (lf 9731940489) (lf 9731940489)) (lf 6778560517) (lf 3244303) (lf 1053958872580833364)) (node (node (lf 6375612447) (lf 118759605174308) (lf 6375612447) (lf 6375612447)) (lf 5839167571) (lf 3359091) (lf 119858847940698)) (node (node (lf 15503646887) (lf 118761215098948) (lf 15503646887) (lf 15503646887)) (lf 1826977) (lf 117656804900950) (lf 1053959973031985238))) (node (node (node (lf 684626317392527492) (lf 7674611221371986198536) (lf 684626317392527492) (lf 684626317392527492)) (lf 12349513892) (lf 811059) (lf 12483526782)) (node (node (lf 1243006692703223812) (lf 828750302432985110) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 5436383241) (lf 3244321) (lf 128654404157546)) (node (node (lf 1318945) (lf 972891879862042662) (lf 1318945) (lf 1318945)) (lf 186922681647124) (lf 3408255) (lf 12080627832)) (node (lf 15637880969) (lf 15772475619) (lf 1053936881006100504) (lf 1026932872743518284))) (node (node (node (lf 95117487743109) (lf 1044939576281907208) (lf 95117487743109) (lf 95117487743109)) (lf 104466155454618) (lf 8523800631) (lf 10470015088)) (node (node (lf 18143619768341) (lf 118757322686486) (lf 18143619768341) (lf 18143619768341)) (lf 1495239061920104516) (lf 3547567) (lf 116560716267604)) (node (node (lf 8338730055520019054755) (lf 127556101013566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9076798002144061571222) (lf 12081004555) (lf 8412670160794827784246)) (node (lf 129205167022243) (lf 13208400242012121219142) (lf 8634031073187070640152) (lf 8634112170965712289876)))) (node (node (node (node (lf 1597573) (lf 101164196724744) (lf 1597573) (lf 1597573)) (lf 16040452267) (lf 1630361895557480490) (lf 11544002672)) (node (node (lf 1695879) (lf 127557845483532) (lf 1695879) (lf 1695879)) (lf 14161600707) (lf 3514795) (lf 117660227829846)) (node (node (lf 120409073868947) (lf 1044939577892519968) (lf 120409073868947) (lf 120409073868947)) (lf 14966972615) (lf 3506533) (lf 116560313057364)) (node (node (lf 125905692565637) (lf 7674755366246876266558) (lf 125905692565637) (lf 125905692565637)) (lf 69825364451415) (lf 12080578571) (lf 1053942376819408950))) (node (node (node (lf 11074117765) (lf 828750301493461000) (lf 11074117765) (lf 11074117765)) (lf 12550840499) (lf 131407411994799) (lf 963870386285101110)) (node (node (lf 10805715081) (lf 108856349327380) (lf 10805715081) (lf 10805715081)) (lf 6912925767) (lf 3195157) (lf 1026938374328189014)) (node (node (lf 4228112407) (lf 127557845680164) (lf 4228112407) (lf 4228112407)) (lf 14430150867) (lf 3375481) (lf 125356406079588)) (node (node (lf 15637733541) (lf 15571025988) (lf 15637733541) (lf 15637733541)) (lf 1712289) (lf 125351842578443) (lf 1053968769125007462))) (node (node (node (lf 352267) (lf 972874285662470152) (lf 352267) (lf 352267)) (lf 11437512784544503578646) (lf 2023635) (lf 1026937273742819412)) (node (node (lf 47832447000599) (lf 972867689532129302) (lf 47832447000599) (lf 47832447000599)) (lf 120410416455883) (lf 3309861) (lf 102266796671030)) (node (node (lf 10805813393) (lf 1044939578563608618) (lf 10805813393) (lf 10805813393)) (lf 1769685) (lf 112159246352395) (lf 1026922981836488758)) (node (lf 1044936279761125512) (lf 15772442787) (lf 1026919681288339480) (lf 1053954470507790412))) (node (node (node (lf 112710479093893) (lf 999873890375729160) (lf 112710479093893) (lf 112710479093893)) (lf 8523341879) (lf 16577781943) (lf 112162267037772)) (node (node (lf 1261025489527685140) (lf 972891878788300822) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 13960323274) (lf 3375445) (lf 128655344173162)) (node (node (lf 1315106069256880132) (lf 14497022020) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 14564384981) (lf 100067638165515) (lf 954863185017077814)) (node (lf 8633913991695749628042) (lf 131407277777095) (lf 8634103130781108699160) (lf 8634112172065223917654)))) (node (node (node (node (lf 1335443) (lf 936823494652624904) (lf 1335443) (lf 1335443)) (lf 8781505959783715651750) (lf 130857655943338) (lf 112162266906700)) (node (node (lf 7600842271574581133446) (lf 118757322309652) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1017928978064261315) (lf 3211529) (lf 12483657840)) (node (node (lf 8043618172539877081226) (lf 118757993775136) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1712209) (lf 3441003) (lf 1035945574119817302)) (node (node (lf 10846928735012479320070) (lf 8191291221909447508030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14967070935) (lf 126456320278539) (lf 954875283671515212))) (node (node (node (lf 188423) (lf 972865489569316872) (lf 188423) (lf 188423)) (lf 12282388643) (lf 131407076245678) (lf 100066028027958)) (node (node (lf 1543675923) (lf 999907975236206612) (lf 1543675923) (lf 1543675923)) (lf 127008023109831) (lf 3211543) (lf 119858311184474)) (node (node (lf 10805829783) (lf 855775193229410342) (lf 10805829783) (lf 10805829783)) (lf 14698602707) (lf 3473785) (lf 126455917707366)) (node (node (lf 15637880999) (lf 1044949476047454278) (lf 15637880999) (lf 15637880999)) (lf 7181475939) (lf 94568470216728) (lf 8486457149184428113996))) (node (node (node (lf 1400971) (lf 936849886690279432) (lf 1400971) (lf 1400971)) (lf 9076653868811560468630) (lf 1728691) (lf 1035945572509204566)) (node (node (lf 100615582834835) (lf 101165136642070) (lf 100615582834835) (lf 100615582834835)) (lf 129207314768067) (lf 3309863) (lf 981884786405228598)) (node (node (lf 3422855203) (lf 1044939578966261808) (lf 3422855203) (lf 3422855203)) (lf 12618104422856248672278) (lf 963853892201398296) (lf 102266796179510)) (node (lf 1342097980609806346) (lf 1603336999258325028) (lf 98966248079384) (lf 8412679184486756958292))) (node (node (node (lf 7527046280383705464964) (lf 8191246156226359771144) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 860289795624386718) (lf 25233924214) (lf 125356406571108)) (node (node (lf 828750302635278472) (lf 8191210137324945391642) (lf 828750302635278472) (lf 828750302635278472)) (lf 13960323212) (lf 3359063) (lf 954875283268862028)) (node (node (lf 15369281699) (lf 127556637884486) (lf 15369281699) (lf 15369281699)) (lf 119311374647448) (lf 116560312827915) (lf 963870383332311094)) (node (lf 96768634470540) (lf 131407143297191) (lf 83570937692184) (lf 1035953266137808996)))) (node (node (node (node (lf 1089541) (lf 828744803935240200) (lf 1089541) (lf 1089541)) (lf 1369155862660497424) (lf 62129856929895) (lf 125356406440036)) (node (node (lf 3288473609) (lf 891800691847462932) (lf 3288473609) (lf 3288473609)) (lf 55531042021443) (lf 3244301) (lf 112161729740876)) (node (node (lf 10537353356) (lf 7674737335355692335136) (lf 10537353356) (lf 10537353356)) (lf 14027448525) (lf 3408241) (lf 117659824799830)) (node (node (lf 12282290339) (lf 1071975471321563198) (lf 12282290339) (lf 12282290339)) (lf 1827033) (lf 116556688949255) (lf 1026937275756085332))) (node (node (node (lf 1237127) (lf 7305658325498614562824) (lf 1237127) (lf 1237127)) (lf 101716973740197) (lf 202317723467824) (lf 125356809093220)) (node (node (lf 12013723795) (lf 15571025940) (lf 12013723795) (lf 12013723795)) (lf 1035945575865442438) (lf 3326231) (lf 125355869274212)) (node (node (lf 14966579355) (lf 936839987327434790) (lf 14966579355) (lf 14966579355)) (lf 14698569875) (lf 3219847) (lf 128654941028458)) (node (lf 15637717129) (lf 15504023779) (lf 85772108431384) (lf 954875279644983372))) (node (node (node (lf 9887797105876965343236) (lf 855758700554993672) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 12416622745) (lf 8121147479) (lf 125354795466852)) (node (node (lf 7896026202252887867526) (lf 8191210135125922136086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8634058123378647646346) (lf 3359031) (lf 100067638640694)) (node (node (lf 11476967587) (lf 972886382974910512) (lf 11476967587) (lf 11476967587)) (lf 135804250415303) (lf 83571944439832) (lf 8486421108292781178934)) (node (lf 129204227498147) (lf 15369781412) (lf 102264782913560) (lf 981901274516242516))) (node (node (node (lf 1302673) (lf 1044949471886704648) (lf 1302673) (lf 1302673)) (lf 105015575691422) (lf 1720444884563640382) (lf 12081004664)) (node (node (lf 1270031589404983306) (lf 7010555469509138186272) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 6375989319) (lf 3277151) (lf 1053954475071193164)) (node (node (lf 12148121765) (lf 936853181466968126) (lf 12148121765) (lf 12148121765)) (lf 1558297154224275482) (lf 119858848161882) (lf 8486529194683838267446)) (node (lf 3288719399) (lf 9076870067985174806694) (lf 12483657884) (lf 125352782200932))))))
set_option maxRecDepth 524288 in
private def p15771 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb342074a6d86620e2a535c05300ae07e2248c17f03f1093e230824f08ee124429d4a6980a601540a6811c8ac7158c0b2c05300aa047a0b1c16302ca1162253c45902ca09aa102c03902a61212099c2050266129a533c15302d52996231847e92f325bc163897894c70c4415f45438a8614ba530c32906fd297e1ec8a5d93a611d21b5c03f06d5296e19b859689a30dbc26843d7876e0f5a52cc43d1423123429b43f794220dfa1b5c04306d506a61fb81a894af015c106809693c310544f040c181822732294c0370a5129561e48a5388de1162071c13b017a038a51dc3091475294609e8263041a09da527c40b149b09b4525c1d504c929260398120948f0ed41ea4a45864e0d1a120c17f0481290e19b83869483108423f4a3f841a09fa51ec39905b528ee14682ba947302b403b4a3786620d2a51ac2d5140928ce117826a946313c428483d3088a0d12174c2a905d10e0e1c78382945f0cc41a64a2d831a0912515c22f048928a6085811e944f11c41b64a2583c209aa206c4210819288e1e0841294430b541c2459782160e1a2c2c53108ed15a62cb8585045e09142b4817f0b09287e1e283c300392876198838494370144027840c9433053c0a58096942f078420a4a1583c20992509c22f04c9283e0af81ea91ef0144027812e91bf11cc462c5330a2d230e2998476825f0edc207412b86520e02002c4a7000a0662094c12b0252237a095c12b118604c447b412b825e04ac09988c491bf04b409588de941b0f1c2094a0b8586256a088c13b017a0442068c12f04960342502c337072e0e1208ac111022a030c1c2454586220a5a2a0c3cf14150a46148828f08b114fe18282ba89a30cbc1a4400782a6001c26881968a7b08b412041438286036a29ac4b5140914b61e083da8a5709fc11a826a8a4f02c40234525886e10d428dc3c70831144618985108a330f0420c4513941e0522288c215086d12ce2598008805b00b4023450b899a05aa25ec499006912a610a827e891700e4245419d807206721b2c36506cd080609284a882b3049425e40458402056201ac035008903fe02680fe832f00e40cb40638096018a158c03b0561066e01c819a81a700dc06940d1806e034202fc04b00bd018602580608a0b14d429544ed8a6a142a273c54109d9121e2968486899b14b426644b18a5a12c2251c53d0945121629e848489cb139c27244f58a0a13d2286c5250a31140e292851289d7149427545018a4a1432225c545089513fe2a2851089c7138c28144cf8a02133a265c51b09fd122629f84ca8897149c225400989120022243c48700111216242800893d3015c4f441918086064216cc05905b101ee029807a80ef014c03b42db80b20b6a16fc05905bd06a602081a883df015c0f741e980ae07a20f5c05703d5275e02b89d683db015c0f642bb80860aea06dc03f01b5038601f80e081c700fc071407580a601d203cc05300f1037e01f80de81bb00fc06e49c780aa271a089c0550225044602a8110857b010c15e42bf80860afa15cc0430571277614689dc938301044e04a0b879a007226cc09f09b12806015803d1401026e059832280bb012c04d802500b912a605b80e701a1066601c8198808f00f4023407d895201f2504c26f0c5512ce28d84b294070974129419d833a01f216ec05905b914a603e8a0b01a50b8602c82e089af092c00144bd806a03ac06944a3894601f2245c48b0331126e2a085290895001e01a80230089000e01a849b0a02135c0cb80070006280a24dc035093612f4506419d94120672274c4e309d11296252807c83af013c0eb448f891e13d2508c54709f7150427d45338a6a14ca278c54109e1150e2a2854313f5135629684d4941f131c24cc52d0931136601c84d881ab00dc03e8a0b01a913660108044893b14fc24e41d99396141a0acc04f0072056450781d909a614fc26c4a0994121352361c4210d85129e253807c941f05640cc4a0d808a000406845238a4601f225cc52d0971282e25c8a098a5a129a291c4a90976034225ac53d0969134629184d0940f14f42684a05898a052208ac0550229280e0688045096a148e29e8494895f14fc25745158a8e12ae2a085148917135c03e848b0955045e02a80bd022d123624685229403029c02349ff862e0bba4e6c055022d138622d89cc84f7151c23f427984f6024413c449189221382247c48f0a71124e249854293fb117423949fb88b61202249c4930a5e11da4fcc22d048527de22d847693eb119c24044df8a8a137a1b8c32f06e20d2a4f9c25f13e308bc12149ef819e093a295c52b0895130624784c089df13bc27cc54509f113de2a284f693db099c134823b03d527ae035814f02390d5e067835693d3082c0f549e785aa0bba126c46704de09324f2c3270689278e133826b00ae057c10681ea93b30a344ec49e180b20c2414682e08977146c25d49df8112023c00e436588da0d940218309057527760218309057103ce226845306cd02be057803d01e6011a4edc209086d276602c830905b10dae1b5844f06c9064618282b882fb06440be801c93af05840f449d588ea0f544e9c5310a13150428449d1859a0e024e7c45b07fe10744e6c47508fe14bc4e5c5450a85272622f8476938f030c08949c588c211da4e1c333066a00724e0c161041606a24dfc32b06f9) (q (ReplayFast.packedGroup 6 0xb0c00180e5000e00840198159000a0274072839d040b049405b8535019222dc4d94159813a026402f82c301ca001c1ce8125000602dc02f8041128614d4064409980be000c003802101ea039404c8159058a0b0c020893e82b30b0c1628033000a23ac16280d5858626aa002c125013a02dc26c81ff092a126425a8a0702b20abc155800481330b0c02188bc806b11e4194848e800f000c010805f008200d416280e9013225744a381c312c2027c26c81ff092a281c0de892d000e054c12488ef0331026602f8003006a03a401e803f075e03e404c83a300be0b0c4d64099871a0d4c1b58556806b000c05b805f007e00f406a8035106e03e4092820505f20ab415582fb10fa156c2ab80d310f62aa425b8555093a21b415080270aa60264176880c840b035401e8003007e00d407c88370082210c01082050492092c4d48864840b1534092803d016e00cc24b85230142081224bc041007a210c0ff8205909e070c44140d5807a000c0738837006b0ebc02f803d10fa0be44ae80411086000c05b802103860e9c427836b110207fc052813106a616842a885a50b4e10e406a824b09c10086001803d004200d410280e910b1081601a803f11b100d601083ad1135008602f803d004200d442b80a38582214a047c4d106ea155a01ac03d0042010441d805f10a621641458035097e0e74047885a806b00f40108859075600f40108003007e207c05b882f024a034c1a8803d007e008440f805f01ee155c42c8353073a216a010c021013a017c1618035116a25ba01ac04300be0b1455a4021800600840518034819304c41a980d28147125425a805f058a0b0c001803f12de25b446b80b70756206c482835302b1017e051804300be0ebc1d680c8824f269416389b68193268c16389b480bf010c093890700be240c0e1892280bf000c0218127120e028c021803f119202dc557804111fa136424a8497095e127404f8021019212c448f891305420a64491805f110e06f447c820500a2153c176891c8963010c18b82c71179049e0518043007e049c258812511d20b1c47144c3824a02740108512897b049404e8512824f12c4092803f0086049c1d188ec8963028c00180ed013a008425884bd098d12c6051800301da02740a440a3807a010c01f88230006028c2588833024a02dc07380d3096e12bc01e8043007e208c41980e7016e21ac01380c68133026402f44b1808600f41d68874814700f402180a310e90ac625884c2814700f40218003007e208c05180e70561028e051803d00860d441bb839f10ee157c1c7884a8147000c01e804310aa217407a88731066028c01f8823024a02dc020883f0066052426384b90402034412489a910c121761d4803d008621d2426c4530699212e5178558906b010c01e8831906220d416088329083010c01e887910e20b0443f44e9858221021f2c84b05822132158c3ad1065023e01e804310aa00fc40f835305fe023c04684e905620f8c1f2843710b9209601f803d104205761608824800722bc00183a9007a0572459ca11087522c61d48840915f000c1d488af058e22c402188b28a2703ac2898034915f22c402188ae92430efc1ed49178a6e11e2458c2c5058622c41d4800291d7070c4ac48b9872a138c25f48b5875624120cbc153032d205621183e68a53108c1378a6489af115c228836c891f123c1a24003916a00fc4b880030586239c40a8003117225c416184d705860e341b58a0b0a5203ac1d7891689af01044a04003808601044a28043007e23ac45c804312be25c4021800301d60ebc490400383fe25c404f88150262000c26b82490086262c4d4c08d011609fa294c2ff006604c41a985510003027c0ff84a30a5212540008034917322fc0e188a6916b010c4b888b5058a22e24b8c03d103125764ae803d1105257616289ba8a87150c4fb491582162a8245ec913058a245245dc9a90756246245bc1c312b9206e4b6839d12e12056021881b116e205445948b78086206c45b839d1169206e40d82c5157a22f41d488ba957b0e8c1cf88b8903700f440d803d10320e740aec815102d056e0ae815b08952aee239844b0a5d2ae61df83dc955311b45544ab7858626ba55ac97315670b0c4b64ab188f2123c4f24aaf808600fc46480e9113d2ab622d847c955701cc17b4aa382a62a8a4dec96b10a920560218815058a0b1c4574815808600f4409c8150582204a44dc03f007a226a4b5c2c5058e25aa477c08b008600fc47789b504960f944ca84a913792aa6021803f065e0da244dc8911136203c01f803d118f039c40f489b807e224401e882e9123226c07580ed1121226e44d80e9118d2a9e085811a913303ac0768898954b156c1578556954707fc2454aa1846a099a54fc31105752a761e3841a908f10b41e383f8905b013c026884704c620b227ec50d09f92a6e06e8256953314c428483d2952f0a9454ac3b707a5096e12d89f895270a8c1e94a91854a28c2547c2d505e92a3616882f2951708cc1224a89883e0ef42044a8780e607da28dc05900ae146a542c219087913b627685209507014c02b818d03f12a060bf824694ff016402982f294fb0c6c21d4a7b80b201541c44a79939611fa53bc05900a60bd253ac4f5068929ce20e847e94e30edc1ea49ef859a10221a3c329068d11ae23589ee94df) (ReplayFast.packedGroup 6 0x126a241c9070a2a120a489c1690489241e1db840a8d8710a4361400d9056003405444a7894e20aa041c10b01060e22482c2a501e9143e15283290a1d1abe09584fd89fa10222e2c10b14d915762e280cf0d5d0d1616682a901ea0d1427980fd0a1a157413549038ece178c06787d692030aa428742e786360b9a47ec10b11f522d622f88b491f7278c12248f9859627fa477c259048523b6210884291d70b2c095485b85960bba046c22f0026007442d808d04fe284a473c42109dd237e1668a8891af09ac51f826691931084233847c86170c2c16d44db85422792259c841142227f2243c22b045212cc06341d782aa121c26d81d691870a8407a40a98236047c0548076917b0ca44e848bb877e294a45bc001047520f6042883c916b0ef420f847690f708ec13241e38022059c0f1809690b721ec42d401380aa004c41548b388b6118422e878891630f140bb83de915f2a2436d489b845e061c1224887877a107c205488188c2117c36a41a587fa0fe40d284348a270c6c45944938a2614c425586790cf61a041de8429149e19e433d84930d0121ee04681ea90ef19f4439c3550d0104e609c811a8a2727dc289486f89f619ec33789d10ce921ae133826900ae08ea42ec05500ae09a242dc23b003a2156083882a847708ec11e801c90a70ef42148a4f14c9213e23781a7077e10041fd484b81fa2742290c8c30a4121161c78aac908729644fb4841884610ea41fc3fd07f60c4415c483d812205144f6483b871e11f21c0c0fd07011536195854c906b116c230878e9067036c1b6482d80de0bda415c26b04ce08340f5482588aa099240fc46d08b1206e11a827304c920561db8509152512c625889fa8ab310a42ac851514c9203613f82648b4f297454a45a18ab214542d045a5854a143e54b8a750a1d1686214846308f9157e1548a308aaf069c2ab452b822614ac134455d83aa04ba23bc2af0aba11da27fc4ff0a5d157629b850307cd156e1da845d13a90546048815080f700bc03d4559877a10a42044083810628a22abc46f019115560b481f485930aa451882c88aa70c0c16d44bf897e1d022a8c28d06120b6a295c1130a550a4e11a827504c9030e14980c313be0b822a7c46d07fd15361c7837c8a6b270c1a54523812609fa289c9fd0e7514160a68a4889eb0c5c55544ef88ce09bc23f44eb88da0d8a274c3bd08ba2aea271c4f50a1d136622e88df15110d4e24b83530a91131e1b98362898b108c27044bf84de1b7225dc40107b512e61868434881b103422d88de896f145c2998478896b14c423c44b184da03f413344af81fa09b4282822704cd128e25584998a3e10ea24bc463084611f219dc33b08b10d16194812b09de0d1224ac33b01b2289a249c42909c1123e4fe8481854a28c4298443392f22162218c2af07cd0f96210803c873b27dc239845f0e3d0e0e15289e486d710041ee4355884213821a9c53313ed0d0e2118a6485ff04d404b42fb83060f7a164c53113ed082e1528a5e82c3058410581ee855b1cdc21487448557083c21a428b88c62052099c0390265022e22f808a80870c5c0214285956e26e213bc02314cd094e19583828353084c0d4420584de27d2100c1450951056610589d68107020c0ac8076832700bc0c94159801a003c0f5809505b5052622283808263042c1c4412782160e1c22b826a8107020404181eb00360b6a092c31301a3083c04b404182160102064c23504a5028622a83fc813b10fc5088478811f08bc1334079815a01e2045c32706b1017e234845f08ca2012021c2c5024d01061988386807f0f2c00e403d88b6028201ac3ef153d00ce0b089e880430f341698412801310c404a8432800f07840fa40058912134a001c45d076a2a6423a4001807e017c0008003000a0b0c4734005807e00f441340038752017c000803f104a0b0c16288e48003017c021800700120b0c1628001000622f41d088bb026200d2001c02100be002416182c5000226ac020893f000603a4019800511d5000600383ab0116000c00480e90a9a017c161800700420104019839d0002049404e803512860014102403580060024074805f0586022c00380b705fe0d4c064808f097e1554271855d006a0e52000c0410066246447d891b02620bfc1a981c300022402004c003000e002407383a9075a20d2004c08b0aba022c003805f008601040048557154a0ddc1a98355069a11cc22784530a5e0ffc4e5841d08fa157a004c08b000602dc02f84d10aaa11e429884f100120b0417c80f506a200f42ac839710de04c445c80c88013001c04584790a6e13ac297800309a215542a680b700be010401e803305920a2c01383430abe116c45889cb02b6002425d80c901a2120207ac32906890286249847c81332964239408b800e0ea401e8099055a017c1f28007004203d441a828502b207fc050812501ca000c04582c110be052409280b7007a00cc26382ab0972013c0268201108a20ac1248a50811703d441a828502b207fc050812501ca02dc01e803310c6022c155814881170234045803d105a097413b42ab898e131425c84a30556034a156c099000e00841d481c310810566020803d09d220f204cc007004203d4072805f00060b0c04c815912360ab40e18900855b010447d80b709b2125425a80c9073a24620acc09900be))) (q (q (ReplayFast.packedGroup 6 0x1cac22d84610efa1adc4dcc17f0a7926ce0c58a2a90eb0e741638874935b08cc516437f883e10ea195c32b06fd26a6165886a8023004407b49a583c210624bcc2d5083107ae03a8081015a279c0f545e1815a01d22ecc18306d5154e2ec826f0bc10bb61768a39001e154a4b8c009086e0c3420c496185a2283243eca3b082521b61e083de8f6b099c0f747b182c607ba147c28f06990e761ce886d058a269a1cec2c1058621f21afc35f0f5a1ec400187b486bf0e741af800312bf09bc3a7435f84de1d421adc35f06b611621b1c3630d3525761ce87b48f0b27143c243eb876a0faa13fc32b04fd21c6135813d04c9207e0b4800689fb0b141608870865f0cbc40f449184b227e2029c05300ae124213fc2cd09fa0df2042c087010a015c02a879304fd256602c80571539251e228845507f114962928416914b03a4452427f84fe09a2050c45101411e4e11a8792928b016402b84189287015c02a8a328a330f0400c81e1047a285c28c826b061a043c16c491980ae016428c490182fe07d20dcc1b901ed23f61548a9491df0ffc20147578a120f62181c2ed015a0c0c1914585878e1052280c2190a010dd6518858482630b54098413f827e1d5a053c375069d00ae01580a68817108420544d389a612240b5453d84b214f20ecc1d90bf1239610781ee8a430c1415f444988920d62267c521087d128626784a083cb10bc0f2841491c7058c0f44115827a098c08a40b5816a0c8a365c07f01260c8a05ec0bd0d95011e07080df00fe002c023436b877e0daa465ca01039121de16a838a870f0504070430b87920ad41fe429588a60e1c1c58295061513b618d82a3087613b41e9450d85ae0e120ecc34303b2291a280c3b70a02143443b83d48947128c20442ab88220aaa125c93504962592463c3c7142d22861658412912f05a4523483981d2039c41c4891844e112a43bc90702d207540fa4873909a0f7a437ca1703c22092435c07305e920f61198242906f229c42c80e911b120be048809308690da620a815907fd0d9e02a805907150a161428882861f03641b4830f06cd20ae06c8254904311bc0d3883e814f029c03b43db87860f6a057c0af024114d600085349033067c0b34135826a2732407c01d020e21aa17dc339052d017e02f82fa8fe30e5c52147d3912220bc463880e867711b419d479380aa015c1354757828a099a1b1c26f0d05042608483628d9b081c10484148d9704ec06e46c9827602f406d42df85be0f0c1ef46c7812a07a2253c4a711422064075889681a702dc06944a7894e209c07688ca894f039c0748836861f0c3c15d42db867e04242538385070e0b6c08489de820b04141c346c58d66090a356c46f0d5a116235ac3dd08aa0912359c23104660072356c23704720072355ca8b048a08c400e469f80e60bca24cc14d07610e761378756873301a40904363867e0e1a17dc45d0fe108461e082fa83c71264520414390860a04270410384de1382061ca0f142502364728821058a238a041c36902860d8a006c08312820032019c3b715250036041800d069d004e22d84610f250046071811a801b0e64041808d06de00441ce8531059e003407e834d064a21ba008c08306ea0dbc1cc808d002219ec1a6844f006609b443b4011811a19ec1cc8083011a0dbc44084730a6212ac2848011002629c40b4834d08a60ea41d682ef105a046c16580c3020604bc525848104fe084404a81e289070754241468b82160e2a1ccc08d0cfd0b3e198810b1056006c345401182160104133882b04d627ac16783990022295a345c041094f28f41c544838596103a240c08100fe09fa218c3b708110236041822f01190d5e1c7835681071204117867b0862120411a822f044e020c24183b70cea19ac19484a68907120c240450f819e2362253c461157510c6218848089332934483448189321204338867b0a1e19d224cc4810106042c133826d0cfa21cc33d4481810623f424c84810d8a120448e88ef0d15120625384810d91129e28783550d6d120624089f689331a9c35486ad06ab10841aa828110850d5e19583568107020c117867e8907115c0858597074e046a218c22f0ce10fde20f8430841b0e5c52d4083841a020a1ebc5090931083610686c6868b0f5c07a420d8d56129c48c4083841a1aac04186b50d3e0d1436340838d8e042c13581d51056006c133826d0d56020c1c6839905b60e2c19286cd0906108448087d2859f040c41e420d8d8e1b3410686b50d961084359846507ed0836085826704d60834167814b023511f61398275059d0fde1c783f708fa03f42a3894304d50fde232838f06560fdc23e42cf8026042c41589eb0022025c167839902610c86190831f012d129e0858337094d250622b834c90ab11b422c803f879200fa019c85504ca099c01981031535129e2538471128112c6085826686ff0e3c298852f09f6272c258837e9287075425589069283042c52d839b11ad023612289e30206090c42a8175030a0964046893f86660d32496c175030a007248dc91b08e5248e09c88d6923f0ce452a491d938a246e2988509152d245e28089169233143c35a44e389c611e2489c47309c7274c53844cb8a12244c53843d789c60f5a1caca790a3901f603e84cb0729215600b88548a2b01bc090449b81fa046a115c32d0456) (ReplayFast.packedGroup 6 0x91c0c286c4820b041419b810910652016336800d0ced200622b823301051f1e22a8a2c8efb117c23087728ef3061c4ef4741830e2ae239fc38d062e126239ec0f50e4d1cb635e872f016705fc51587aa80ab02cc02a46ed85421f1a323c3350a81171611a88528a8306240bb801c861f11c4187427590b2229c076890884a31bb44dc8692820b0cdc082422d845a095205ec27304ea025a047c0bd011d08b61168251048512c6323833986721cb2102c52f1396042c102838d0b2e115c49184b0874308bc4d98a25020e1502020c3a10081149e51a80028777108428043038606048207dc14d0236045c07d4309885a10bc04b41ed885a211c1848a0c839f0eec506416382c607b20bcc34d097e0cd4199818b02f200720e5c2210446025a09ac135023d050e16a85c48283050c555413d82820db209cc1cf0a4e072a008c1bf0021049609e8138800300040924055800201521c8c00107210d5e00083568477000411d40d1800203420bec00102f91cd600089ec807f000401f472d80022152392c00113d11ab600086ac8e33000450f46ff800221ea362c0010d891bbe000880e8d670004359432180020c82355c0010d55191e000892c8b13000450c40978002025a00ec0010039161e00089c28aaf01c40fc4241845e097c120454189ca285a29dc16914e1147e12883868a27075410c8a86870301cc435811f05960e021b4c3c706d1144603981f88a031234280843c8a1b157c25a40ad815a0c8a285c1e1104a269227ec4570d1502ae36680ab0449098e27e826310ed13f616a8979082e0f1c2884115944204c4229811487430e8451b411585aa25e408a8388867b000419e850d00391396000854089a701a40874135826a0482262c51308e50fde1de83f6831b06340fd44bf9282091219fc33f048912a60bf8a2a894b117420f8098893b01cc0fd43a187422a9a125c24b11b1122e11784b089130d3422b824288f70784512826908aa08d40a284a9142d035619889c68087010c43f80d5136d109e1c989a0867f115c1a542ff835e23ba021c04309fa21e2172c2e508750ac64d08993080e253a07fc2b101fd015602a82fe85b7117c16d433d867e0cf400e44258842267a003c6150bf607842128a17000e109c4b84007885e001a223c9a5061a285a212c3c7000f189431080070782187c21284230c51109631385fb0c2a117404c855b0432207a003c6150bf6269450b830d083a188431284250c3e111c21e851f0a12291c0b489db000d111e30a85fb0432001c0b4855b0c4d109e30a85fb118e18a420e8427046a184c27785490a66119c23a8626884f18542fd88c70c5210740f0826504da13843134425842217ea204c8a510a1043e0f081f6818b043c19f80c4824b015c09243fb8f6e0a943e243eb9412191a172c2e508110f5e4fe88c5110d0f2e201897a877727741ff423b84f208ec46b439d851a0bba1c9c4d307ad0e4622b8333066a24b4122437b88a211541fd437583be0f3c40c4365861a0b6217ec5d90e7501f6026837b05fa01f21abc1730302007218ec8a310722332088c337070a0cdc521811106c90c664af87ac8627114422b87b086171154228845702c6058447283fa85b7118422d8778855711741f54267802e099a153c46d0ef90a2612f8a8083cb0f2c0f2428188da0c2a09dc30d0555045e09d811684e3117c23b426780160b6a126c46506ad017e22d805e81a722e406940d18826106418880d084530e7440089a2843b26f44b9421b889a11544f5419d85520dd20a3c41d109d050e10c8317087d03be06780ee80c32a4425a40038e7e000c3a0403d862610d2001c6ef0e7a000c1c6803d08461cd44fb853109f6150c13684bf046a188c13380fd021601843928a610e19018623781a7046a280c12b826709a202f2001c06105021cfc39e80610cf61d0400186ff02861764396845b13ee138429884390a12139c28541438e7a131439a406180061bfc39f89e70e79000e3a0873f08b61cf42c385890006201439689f70966027429885370a5e086410d821d0a12123426f843b084a050c252848900c2051c126848b15460eec4ea4147888e08a44ea83d3054e05aa030c1430e6a1b740d3806082871cfc3a08271028e150c1c9871880c319ec17185870b1212940ce849d0286188c030807303f606f444441478e7e1d0413885430dde188c1c8820d0e49050e49983a91269000e402872d0e7a0c7418c873f0e8227dc29b853b0a0613940018143084e10e4377847b0512051c3118a490cf511ee39a87410b1209b413884bf04de11ec2ab819d034e252c0e1893082871cf439f81430e81000e22d84230006200e1608802900b1cfc3a0873d0cf6176439a84230285142e1518a9305d6297c1dd805d004a127e285849e90070ed41f3480190ea26d2269c4d3100610a440344d38842108c40043d7900a202c20f88088737054c01284d2820b0e6c082439588420f5c54a42b98832104c107843683e30e5421d41eb87661104539841482bf0f044bc886d151e057c01781f103d50a4614882b882a302040a849078842241a4f6ca1f031a0f7a4f5c291057905f619f833d02f927a6359845893cf0c6c04e49e5803607a40f6820f0041277e12f824693af07840fc49d385520f4a077c47901de130429c477d87920ad41fc46b788b6)) (q (ReplayFast.packedGroup 6 0x2ec20083d1043e060c4938261138a14c4278837707420b8c039888b004a018c250817087430984230825b09b60e8438b40bb843e11841c38805006e0ddc130897b0176100a1c3c91b0c3d087e230803706ee0eec05984ad0906033c0f98047037a071c0e181b701c21aa423b86a481c324040ea821f017f037c07080e3070e02fc00b80910f69087e46788d311a2209c0a981ff04ee027c26484cd140e13740cc83d7043d0eee4e285370a06118401b837704c2155428983bb0796188422484768a2700dc289867088ef0ef420f84770d41144e01b826106ee25ec4e285370a0611842898401030614f22aac3770bd207cc3ee453d8e1e06543854513806e09844e2853109561424230809d0a2514e6006868c8a270ddc2f181f30fad143e4e2853109561424230809d0e11140634184df001a061c34344df94561a0a262c913076e05a401d44c18cb2195c32a841f0a0112b63ee87d907ae12941ac86a0891711842df85bd0b760f5c25289130b6e075410c8554890717942f483d7094a170c1acc1d50432240213ac7a309161f7a023c8f101c2011c09b88bf110603b449241f383e6011c28741f38a1e038409b8274827328ac320403786b2120c0f980370efa11cc29b850302721b5406586de890b12ac28486d914e200cc0b4803b0da1120e1ac8139006e1b6a1fbc18310e50d6609c848306b20fdc01b877d08e614dc28182aa8273069c09c448387ee04e40d3867a88d31ebc0068a2b030e1fd2224c18303290fde1ac80370efa11cc09c81f3034e09841fb871b07a60e821fbc3bd0a6e140c06581a504e10e861d0871a87a70f5c28984a487430ef42398537091a140c20f837f032a0f9c262816903060b0452f87c086b300dc3be84730a5e04e40d389cb08521cda192c1f503f6270446541f38272069c0014139827207cc2fd42ab8ce6032c33e42878c6e18bc065863283e704e401b81f30efa11cc29b860b050e140c0658604850f11cc29789cb0a6212ac321822f10a6199a0f9c60d02730a1c1308139006e1df43118625030611cc29b85030c4206561de83d7083e12940ea83e9043207cc0ca88ca850f04e40c184be827300dc09c82870cb904e601b8403103209843be84730a6e140c29885090c4629c40b483250c421c6c15782ab12ee065415e800f02710c9623985310a122a5429b848d0a060a0c310429b8f061dfc3c080cb0ee10a1e3be84730a6e140c32a865f0196196a141c41f10060dfa133c9430741055e00c826681e32a0c39a40ef90ba1bfa065c46907ed02ee06483bb006e0ddc130897b0802118423c85310956142400184b1013b0edc5388033123605a401d86f6806f00dc2008920806f0f4c06483bb08f2220404e80370961027644084790a72130429784f709be02ec39786d90b9e1c5406780ef050603c41438449058a027205dc4790a6212ac28483b714e200cc0b480bb0076096a05dc00d0cd900ee288848310d500de29784f70a6212ac2848341076e2a5453888f7053600a41a683250896055c05d80cb095a121401b803b06b215e21e9c0c900050ee6006869485370a6c1dc83d2877703241dd85fa89c709bc39944cb8c4a1cec31443bb8192188c23c85370bb2189430f83bb0c5112c639986d90e761cba12dc7010da21cec38240c9819212c426586950ef2096c4ef86910d0605a42308912899727cc06444b185120322116c91b088616920d3c1650721032606481a70d2a08b40b4818709c61a42116c0c9034e02cc268868d0a7a1a0c23084730a622a441b58690834f03240598943045e069c515818513c6041c25841a7819218345158169030e138c30440c9816612a426889b90bb211e4298852f139603243d4874f0f5611843d640c993722a443d087a50f4502de1db80c8816702dc0598695092208b40d38690845b1d344898169097e0edc239852f0a621a3434780c9864e224426540b3819202dc0d38741001a08b405986870e761b023a0c0b70c1a183c06485fd04b31cec308422d8d76069e2008740819308bc23781a704b208b4064474d88be11843a640b7903e12a44dc817f0bb220644078a81093a070c05b47a58f4a1cec3a5480f85b611cc29789cb104a203c3d680b2901f203c2d3482585b611cc29884f10f321e8454884db0fd91eb618c8a410f59207e4dc82db0952176431f86411032246c31e480d87520bda400c2a30f71155e438880c893f263443382c313090c2e236845510021aca14cc1fb03f208840f7416b934e256c21c89b082c30b8c039888f004a127c03141558b12046a05bc155016d0016002819882ab05fc0b0828100a6091418585570d6502de4dc85d902fe0ddc49789af048a00a4119830b01be254445f88f1009e055405b803702d6132424282990536240a40cc17f097d05860bf8161036207d21c8c3910699203e15282a30f2d202e037803090131e94137874a90030ad41ff453b8a76277a3ffc185048d1f6e15a880088d708bc47880e311f51126067844908d51b163ed80cf0bcd085e12f86c4816702cc35e41db83b6085a3fbc82f007a20ca39dc421020510a600188e70e750e2e3fd87f70ffe0e262148102855b0e5c08241a5855a000a0c5c2a9156104fe22784530349019e0c5806703f50436086838b0712115c09f438b821a0e2a3bec45d0ef9031611e80c4900f) (ReplayFast.packedGroup 6 0x14bc4e580c701ff1c144738700818f118423a852f139614c428488fd018e239c39740b7816e1bda07ac6190c2e118423a85310a1223f430f40c788c211d4298850911fa1cca05cc52f139614dc246842111921cfc21d40b788c211d429884ab0aea1c2437383b70b4e2754014829d017202dc38340b9840a1c4a05bc2cd045604ba013c329068e03d445e82cd06fa009c05c812d01fe031a04cc1610132096430740998132008c3bc8099004605340b88a4902b627cc23084750a5e14c4347868d016e1a420b8c0990046053408d80e302420584015825f01ed04be47b8431025e080c0eb40378dde00dc00e416180460a2404cc4cb016605840b885d908c211d429789cb01320f4c214417182b6118423a853109e2096c0b8873b0e3e136c38941718e36136c387416d94ee0d34439893f0c8d05860ad8023013a187c0728160813b0274258416188c211d429884ab076e169c48988f70052118423a853109e214bc30c85610c360c9c14f8a45090e112a04ec15b08c211d429884ab0a120274402415b814e008a0a0c779004504e623985310a1214ea092c3bf065d022e0ce879a806f041c092823a8047008c01b8635004600dc04580c90f0e04e40c38a2b0ea504e622e878b08f214dc24685310a121e045238169034e1dac0ce87610d12033e0a0849c8117008c36e80378046022c01b85fc8117008c04580c902fe00dc319863713fa107c1eb853703aa123454281f48117008c3098037804600dc04580cf030e137a067c02301161a0c00686868117022c011803701920584254874f0e961d443aa850d07a61d22045c1a7006f008c3358261004611e429b8503006e060c2ec832504321b7c459819511da1e2201bc0230db211e429883b70909008e011808b0c1a008c045803702fe04e2045c023019e022c064815b030e28ac34a415b88c211cc29789cb077205c2045c08b019f00dc0b0803702fe0324067802308c211cc29789cb02b605c40ce816d093a08640c684f5099d063651587b282e31fec3fa85290ff905b63e787cd0a521f420adc7e902da1f9a067c1a7006d022e011867a806f000c011c023011600dc0c380cf01c328ac2ff40cf804600dc05fc1870f8e0f7a045c023006e05840c380c91456022a05dc31b05d500de01b80b38cfa1cec340403784c21184239852f139614dc2818023030617642308037013306942778744806f06542144023804600dc05940638bf6183c06480630c1500de0118037100a032404c40b3806e182204cc6b907121b02045c69307121a6a011c023006e022c064838b0e761fe433184d907a60b2c04c82cd140a1fca04cc7cb07121f12045c0370961018e20f837f05820f9a01bc91d006e018c351803700c614e43014063806e018c06484610116271429b8503091a193c2d386510506194a045c063006e03244e285310a5e12ac4e5808b0fc21e7c11788530fc9022e4e28537091a140c29884ab0a1211842d384c500661edc14187ba80c7018c40285fa80c700dc2878618806f1344011c0370046018c0458775139214c431a84f10132061c26f81870ed61ad426d8761093a070c540409980c6022c0118775006e1dac31a89c90a6202cc3c3877d0f02157c3b0850102fe127410c878b0132108c3c7408b804602ec35880bb00c602cc01180370d4e171c3be84730a5e13dc067808b055e11a433240bb80c602ec0c38023017e28ac3d340bf806e008c03180b30efa02ec0c380e106ee02fc51585dc817f0c9c239852f09ee033c04581f3008e070c0e381b7120202fc41388cf11a623440ff815b04ee132450382af033105b629487ea8177008c05d860d07721aea070ca2b0f4102ee03180b3004600dc07080bb0fde123c3f640bb806e008c03180b301c21df4239853109e202ec1c185ee817700dc0118063016603841bb817f0efa11cc29880cf017604e2070c3770bce1b142018046817705fc05d8511093a02fc46c81c311e102ee51587a90abe1e62031c0030047018c01180bb030e137c05d802301661df423985370a0614c425584f100c600dc0708171031a1ddc0b68772831b061c26d818d0ebe0a1c35a81c30939063619384e9044e28b20b6c4a506b2221a05dc02301661df423985370a06018c01b877d0536246c070402380c600dc1bb826112f602ec20080230d0a1b7c23c85370a06032c36d402386ee25ec200877d07a211e429b85030306008c3bb81950ee5008e1bb892712f60c940e281b310b224d4011815302da1324503819b032e0ef4215827081c31d943b488b50ed902ee23c85310a1200dc03186d3152e1b62031c063016602ec0c380e1138a14dc281818d14561a3a0c6ca2b0d2e032c34940e18176018c0c380e10f8e0f72070c03700c602cc05d816102e2061c1bb81c7038606dc0fa80e103aa063432c83d70cad06360678a2b0b7105c60c3824682c3061c35a824701e3070c4d6818d00da03c205dc0630166087c4e285370a06118401b83770806246c05d81610d22157423541618796100c4e2853702fe058424584c1019e011a05dc0bb0dda26ba0b0c92f093a05840d88153129102ee4d782a107f6032c3e04063938a14dc2818461006e0ddc130897b0176100403186250c4211242fd4063806e0ddc130897b017610044e285370a06018c155867880c700dc1bb826112f6)))) (q (q (ReplayFast.packedGroup 6 0x1f4c2a98867121e238426188ac810709e42a9899c802300b40b780110106096a008c247029a0042041c23308aa114413c802d02de037c04183f307de12241bb824b039e09e4011895d0f1a1e442128794810708cc01680df002a100422a845104f205bc5408247037e06bc17f808300460e441bb824b028902be0b7802312ba091c0b4823301be005413c89cd02360ebc1c881170336030c2f585f1068a17b2041c00f002a10b421782030b12048451c80a2805b27c4121846d02de115c08280fb053e05bc2368457010608cc15382b503e60a0410987f7005a003c00a820305a60ea434f402d801e07cc15a83a90086083c01680ae820b0d9c5028397100e0a342638104810705bc12d80830802115423682b504e1020e22b846d02de0fbc14f8083055a0e5c2634083810603ee1b980fa8107003c00a823308ae11b4041829b026e0e7c1b641378466115c364813701b60474048882f00e6238c0d8429f8ac6201a14dc45708da005405b830d05ba10bc2c483a9073e0db4364811d1402028a14bc0950a450a1e02c805704f216cc4ae82b0850722ac40882c7115102de22b80b6815f00ac057427185fe091a12dc165100d09660c3886c84830f344f281a4843b115c22a821c844b04444c2421d852e2514403420984120892107c20f0085085e30786090c02085c10e831b135508ee4348987058e266a116c45508ae10442a28436843f100c2134111843a087c3f140ff872e0442063c7ff01fe0f1c1238175018d08ae4c0821d043e1e7a063c419018e104a10fc2a1054a1f2210ec2a3054a1ef210bc6090c02143430141d98bee17cc0ec85f0841f06b4050420b804e1912103c991129a101c4cf41718a1a18ea09bc13702e108164ae839312d107ce22887da82df2a040f940b182de2192016c02d140202c40fd4203845e1acc4f281b083e727c42ff41138226235a0ebc8650586262a0e4c8ff122210e448640e5857e1b1c07241b188aa06943594145906e176a09ec45108ae051409e41a585a61062016c02d048d066e20488d4832b0a8c152869c831b074c1f981c882e320f406d416f932a0b1c4c0416191320c72073c0e7022f045c16182c71311039e4bf885f058a25f2046c0e7011905761e3815a828311b41e3835b07f9039e0a0883101ce05720adc33b067200720a0c0e90282056a0aec813102d056e44e82c3113d050607680eb11260b0c44a405d85de28ec0214025804a0174250816e827326bc4dd82c7110504b641c8828822f2184160886281cb277407240bf93ba298c511408d811a02fc0ae882281ff0164169821681f3277405140e594c6106a023c047110503264b88414811f147c04740c7841e07a2023c047117d030e2fa85e70bde20d4105404781d2011a05fc2c7058623a205cc34d051e113c22982bd035620fa051c21d01462acc42b40b788aa0a5a059c0b312dd028e4b580a2816721641618974813b13fc23a40998956216c218402f893a144410387b0804f009c0178635004700bc0138023013214143444099804e00bc01180990f021de404e4099804e00bc011809906e21dac3b082c90f1d0266013802f0ec21e3c0118775014e02643b5409d805e1b74013c0b3005e19ac01786130046053452480270bb200bc04e88b308ea14c425580b70dbe1b4436d88df0dad02de502820d059622bc378409d813a02ce0a08026813b00bc3098023029a02740178a490cd502760ad802f05b611d429884f10daa1b4426d86d2804f008c017815b0166009c04e80bf004600bc0ad80b3004e027405c862d1236116c31c409d813a1d3c1208686813b02dc0a681390236110c22d876f01fa1d8c47e87590a0e083427c89d10d6d009e013802f0046027405fc6310a0a1a1a05cc505001a1a0a013c0b302b600bc01180e5013a1d743b8845f08f218c43a78531029a142427884fb154e009a05bc2890bf902760598023013a04e2059c02f02b602cc36c86130cd602dc22d86e281671b6423c822d0a6220543ad409d81921df2013c09d0ece009c3bd409d94e206740b48a2b0e9500be04e8141016600bc306809d005e008c05c89f30f5102e623084750a6202740118509016600bc00680c913be225c3d740b380460a2404ec02f000502664fb853109e2136a031c16907a900be01180630ef200bc059406388c211d401780990a6e12342818609076e018c2d34099805e0264011809d13e60dcc0a68121018e02e2017c0c3017e00bc26540f586520e02061c099004600bc07a802301f2090401780c281f3008c120802f013203e4011402f805e141401140f986e2186207ac3710c7a118448d863e818711841c340b984be03ea05bc4750a6212ac262402f8132118401180e5016e02e4268802f0186180c23a86010a62181c27884fb004d030e04c80b9004602dc0178373140a0e5c19b855109d618443618102805f0dcc0a68121023600ac07c80c7022e28ac01780770102120406140c786e628141cb82ed093102e605b85fb0046026405b837308c21a0433e80b908e902de01180b70ef2118423a852f1396031c31288e70c51031e04c80b708c211d429789cb018e083407f846108ea14bc4e58531095603d427788e70bb2069207ac7450e560b3454482fc818f1bd447386f0816f008c144809900460dc407a802301320dc405b846108ea) (q (ReplayFast.packedGroup 6 0x6ec0da802f0072008c515824504f225741bd80a1062210d40fe893d1256039444640399402048412281650296053c184837a805f004412f8005002707040dd8a0103f60382002c03d0022097c0d3801302fe28ac122827908ae11440028039004600bc4ae82248073091422881ed00720ebc1cc8a49064500e60b2813900860ddc1d682b5024201b435540058022004c0bf8a2b04f200f41228165034e0f8c0e181b7093a00e40118004807305fc00881c3093a06dc22a8451034e097c0fd890100da01a4359803f06ee073c01c86cb061100fe359830b056a04ec05b403988aa11440f98067045100164ae811110be24a449b895304ee054c0ff8004802700f40098023007e011401c827912ba015201cc0230071011601f803d0026008c0d3801104be011413c895d00e901160b281a70022097c1178a2b02ea061401b83c9012d00fe01e81650026008c0d3801104be070c0de81b71456091413c895d08ae11440b1803f008e1acc1d483e300fe24ec4a683ef051a081c022404790160ea4115403f94560914011895d04f2059407383ef0bbe00fc405839d0d6500fe4ae8279010204441d680708073003435f4013807a069c008825f02ca004c0668039007e05d40c281ab047e057403b8047010500fe122801f08a20c144234039878e069c12f80970272010c22b8451046208fc1bb82b50e4a00c40328039039a08241bd4039878e05640d4841480270f1c01e81a70022097c0e181bd036e09142288013003e10b418283fe803f09140b2801f040628e404d8120803f00c403780ac802700fc515827902ca0f1c009854f01ce10bc21685530b120554364808c802728ac13c824502ca0f1c1f782b5056e0c2c00f803100de02041ae836100262574088823b050625fc42f88db011e03a42fb401388f214c4009831915222022009c351046209e411d803906f21fc408c8013011e072443184bd11b9004e009827501161af201cc2790476105416c81e9012207f406081290d2e023c49c886312aa23d44c789970072027c03e408f8872254c1638848810309e4040895d0161020605784b4807f0ddc11483ef13ba283201ec0c3010200fc01e84d1011e113c2298333032204fc18383f88187004401f803d09a2010c05c84be811f0ea41a54081807e00f406e8010807f020401f827907d600f402a40818022097c061803f07d609e401e8075893e034c09c807506c203aa03ac0e3130901561d4899c807f030c01e801104be250c1178a2b02ea05fc0c2803f00ea278c36485c901020ddc07b8285094e0acc0a880548103056c04083ab018d020607983a5094d01d601f8011145606ac0c2817f02ea08bc4a1825f018600f403b815d011e0ebc25385c8807f0044515817f035606140ba822f1286097c01e813906ee01dc0ad828113c600fc3648043018a0adc17080fb04ca283c040807481f7120403ac07505e2085a07bc37703220a12061c03d0022009c06180dd89a20372076c55301d70eb406340dd878e0d342278333107e06ac25f40c3804e004401e825f019a09e41f580d304f200441f5849f133a0d8412f83ad018616e2069c377133903361e3801104be250c1178a2b012e05d40c281ab02ba01dc142830513ba0a441fa8a0c812f04e4021835b06ed01de0a08376807b004401e81bd097d019e1f781ce807b00f41d4806680e322a442f80ed1215019e008825f037a06dc01e8077048a115451583eb06ee09e4033854f022e10741f586610c7a18ac518866908ce09ea033c01104be06f40db803d038601dc1228233046228ac1bb83ef06c20ad403383eb04f208ec14180f70bfe01c4088885f01d2236a038ca7f05ee01c400e406786ee0ad4119823112b200744ac82b706c20d74515827907d60d4411d8283006217fc2c281dd075a019c0388a0d012e04444ec81231306217c48588db06f20c0407580d280ef0ddc2368a2b07d6009c1e3824508ae089c03b89cf073e0db4066824f0c7101de1bb8245004e0fbc15a89590d6628ac03b863d02e218fa03bc80d00e217fa01ec011036e06f40e1825f067e28ac13c83eb007a01fc1f683ef07e201dc0138111130101de51583eb04f201fc50681cf13b20b5c07f403d94560fac13c8245046208cc07d802700ee17fc0fa81fb06262394038809102a20c2c06e803d094e038a07dc3eb04f229dc2ff81fb00e21acc01083ef00fd01de02b81f500ed03de2fa85f7084217e2072c15307360662071c5f1054a17aa06fc5b7018f0584096881c8187219c44c890e8033006408940af84f202c440483190abe0a94016816b0fa902a64048319054a0d7a03fc1d7130100ae004802704f200aa03bc0270ad900f61bb8980805b09bc3a4402b92ba087a00ac1d90bb609bc2fc401193e2004400a800902de008c13c8204802b090c0b7801108aa2514403800f048e005416b817f005608c4072821c805705bc22a8945100e003c2288457020a091c00ac17f046604d410180a900ee01fc4e6401193e2090c13c802d02de004400a8289029a048408d80e301ee00ac063802312ba259a00ac01102de0054403851b0112021c0118435050d00560168011002a0a3c1bb897a802b091c0c3801108ae00b40b789470142084c0d68015105e00f425c8385015d005612380a1035a251c10980150466037c13c842d0b12) (ReplayFast.packedGroup 6 0x2c62d38002815f02bc39386f100821892057c0af06f21d144fb80b10de208d4268832b0e3502c63a286df004e19f4378810303c21074009829710dd02be31280210cf902b6136826f0b9600dc2e640ab8b82000c05583b7077a173c2ec85d081571734013823513ee14c42558003015609b413281d50816174a055c9f70a5e272c22d80031482174a04ec45d013a0fa203bc3b700e60bdc18b8076813f042c0f0809e8153060c004402180422922050c333066a0d5a04fc47b024d026e16589a500ce01d204cc0050e71025e0378a15042a099a04ac465084220ea049c00500050246165841d1446000a047c41d09c102360f0852a8117063c0bd801c810707fc0cb4075944a11544d2400185aa01d4098810d08a60e8c000408183ba07e202ec47100b901f60df83de802311cc29b848d002101ee20083bf07b6208203bc9a9094501ae1518042804708d450a8a2504e6019c011822309a5019e1e6810709ca0d5c03689d680bb08e44154035846e00d2022c2a50ded00de11a8a14806b05cc1ba403180da00da007c421001d00861d78aaa802f001c00b8073004e29dc524814b075e2a342c481cb03ba2a1a00bc017075e00d403d8045004e001c040805d0a3600c428a8535116e07940f38556802f00d403d8045004e001c040805d078e146c002882d0a6a005c0f280210296053c2c4830912c100861308027000e0ec4035806704020082035c27906c6259201ac027000e02041e8805d078e0014130807b00ee050c1d483ad02422804055803500d501de03d836f01020014130807700fa0bda03bc007004e020402e807b04820dbc0028317032201dc20e808280ef01dc2398537091a10ec378408386d2113c1a6407d940203e41774035878e001417780a305a600d44f0818d03ce064a02ec00504c20f441e583ad07a2100c1d4812114020172035c3c7000a02ac03e81d280030bcc209841900d60002040c0a700f7001403d407f85a6007203ec3c70156064c0d081d080f711e42988a910ce100e6084803880f30b4418382ee80ef11843674021804210540f3801c80eb0b54345406780ce1bba003c005000d01c62fd841d0846231c3104007800e009a037c1e10aad019e0f380ee805f0b544d2850b08a600ba032c2a307b1017e002805f0012187a02fc05f000a185a02fc005000e188c48b803280ab0e3c13f4053878e1ab2023c3cd034901161998348807329ec19e402f84c60452012c9a5088e0b62011c1e1142e21c418480c880331084172400986d621cc0048039008a00bc4368023000a0064023837707be22c410d8299140200941d78228804b017c23a853109f60ddc01286f504520c5c2598250808f002401c804510da008c0a68a6907be0f840328455089a097406b81b904a900660ab8a6b00c90026022886d0072008c042805505be00bc004804706ee0f7c10d80530296053c1d783a7062a0062029c0530089006600c80bd0396068c0ed404780720214022814d008e0f7a02ac10b052a0f7a022c005008a19b2017c055004611c44368039000a19b41ef83e108a611541e283c305320594036801d01b20c3c1cf849505760254049802f04fa07d40d9825680cb0f7c1e2871900da0a6202ac039008a021401183df008e0f7c1e1845307c20ebc1d6830f0e3201b40fd81c3038a10ca029c3df00720214023c11b0242041c0368718808b008c11a886d000a124a021ca7d05ce1074450403f800a18a201ec0050c3100e6011800510da11e4298852f0956272c31186290c2a17143104037801604d2018c0050cd900be45881ee804b1c9c380870f004a000a015c73d0e1d009624d88bc804721b4013401f800a17ea00cc3b1062a162200ac45902ce161a002c4910009004e20a8417079a0b62008c37f11f21362007c43b062e0262002c013000a061c00880150032003c07886b48033004c105801584b20012009c89b0009003e0138698800b004412f80050806003c00c8023001200ac1c9822f145623040b481bb02fe278c00a8013110900660078011000a100c12f8019140207040dd81b503f6048408f8a2b048a052c13c80c1034e2a3c054892b130a255c49e888d02a606540124019801e059400880050806097c0d3801902fe28ac1228455003e0ea41d7828514920e6451d86cb01a1007e13c8043027200f41bb836101d9006600781a702ca0044002840304be007c0ba8185047e006401b82790152127c29f803c80330f3404b8019050a0ddc1d5830305f500661e68018803f100c51582790152127c01e8305003d003e00880050806003c013800900560e4c0178885037628aa017c0050022003c015822f04be009c1c98009080628ac460816902fe278c00a80138d9203a4479400f8022097c00980050806003c0bf8a2b048a09e422a83eb093e00f400cca3b060a0ae2007c019000a100c01780790bc20c7c0078185057628ac13c83eb093d00be201805d00f6038200cc011000a100c12f801902fe00c4122802f00a607ec0fc86ab08aa00e411083a9045a21f40214019880600fc2ff822f005e1b2c46b86c900320a141d580de803328ec290853f140a006201fc403008628ec17885ff145600fc26880b8807f100c10b403d90ce2614163899880730a1409c8305016900be40682f514760a12002c01104be0f8c00281c71402))) (q (q (ReplayFast.packedGroup 6 0x64122870c802f00f40448017005f08d4000879308f214c427d8509144a00cc04f80fd00ce05a401282cb02920f5200bc4790a62002c3ab82a50a1229c44008756801f0d3c1d48aaa801711e42988509000a002c06981690956000c00083b7007614dc246808b001e18a2005c035000a005c00587930c29002e0028035002e185404584790a6e123429885090002078411a881b052609ac0178047011a271c005805301920ecc1ea816903ea086421e80710c5100d606c8001002e00d423c8537091a14c4284800100e601640478169093a020410c843f062e2a342c48120811f01cc1ea83b301462aac06782f500921624190818100fe040408e4001800a0f4400984790a6213c433685fb011e1a04338867d003a19e400089050049000611a820d0001023e00285fb0cda0104012868113ee19b41e884d10ce60cac11a801280cf019c4d2407588f6078403a8a2504d2276422b8451046a08f409e84c701b6135a037c72d07ee01ae002870e80c301cc0f089d7021e008c0238181044222dc0374019895614241db8019152900b601680130306001433e80050d0211e401380130a5e272c002866b0a52016e33c84010a5901160c1802c808700b40098027123224fc323834c805b009c4368013800a01a400380130086005c02d89f70a6213c402282a5059224140168024808b004c36980690086016c0098017019a09bc02286f712c609e414b848100560c8c18d896c8087004c021806880b701a400b801300b601843b7405b88c21c140ce87128087001c0a6802700862924090805b00d6118423a853109e2023c0ce8905012d023e23084750a62139c02286f701761c3a035c0610da5010e3358461002e19bc0ce86708027029c0218069002627dc29784f7002e001c01384d10da202ac37c824d012d010e034801313ee14c42848537091a139c1518a930766009c02180ae802701a400b808f08f214c429b84e7091a009c37a868100261c14057845500d5023e00380410de900b6066896f06ee083413c802d12c501a60028677000a187c00286d900d2134416d8005004e023c00284e2811f11d429789cb0dd61c5404f8733004a0e3c4fa4069800a009c38480e10cee1bac04f8069004a14c406184f111861bf2034c9f70f09004e0f082650aae0a5c10a801280971084001403380d2275a018c26d011d009601280a5009602a40258025006211e429884ab0a1202940028003015a1c840b483b7006600ec37d40ad81a61c82018c0050e4e009401889f70a5e272c002804b01661b5c0818529083a02b437440b3809600142bf80a500461ba2056c8c70e45013620e842300990296002861c80ef0014399400d80ee0032051c1dd0d9a07da034c06900da00dc11a80bd144a111c08384e4813b108428b854903c502560c483de812300143754083800a1b9203ec07d0a59007621183b5049211e404e8353015a156c27085370106140c24684d50516210417c80a50039000604885fb000202d2048c07b0cee19c4339818b0cdd01e605183a90165014648a866c809f0e3c4228095012226fa00ec01d026501362c28098808b0a8c022404b800a19d2018c0050e5500960028728803b007425a8005004a00744fb8592804b00142b38025006214bc4e58005009e078400e84d10af6031c2c9845f01d209b413780370add01261688079082500c601880e309f60124025800501cd012e027802f0049012600285728063012c0718051009a13ec018812b05c60124027801d0012017c2d4809f0b290126171800509f6013c024858101ce03042b8404b89ce012c018404f809e007404984b711ed013e02780b70ad600140108622816f007402785ad0012060c2b5404f803a12dc00e802701d615a402780e51436051c2d8404f816e007401380eb0ad201240268051009e16bc2cd85b5001227dc2078531088a13ec4e885990b5608d445d817d0b1502de00e802701d615a402680510b5e16d44fb853109f6166411a80b70b5604ac129859d024a168a05bc01d016e1592075c051009e0ef4207404b80a2012c17440e7809a014407340e988fe0d0c20e85850ad1039e2bb812b0af9039600e8051009e1032071c0050acd00c60028576804b00142b8401d800a163a00dc453066a0cc4199801b004a00c400e40978dca19bc04f86fa811300143734087845e025a02cc05700b2021c044852481c3001c31340df800a1cc200dc01b079e037a06ec05701b9037e0ef80dc80ff016403f40dd882a0d9420c40d9800a031a06bc86d037a14b2069ca71000503460b28178819b001413040b7800202da063c08b0e85004622e8010818b0ef44f740c389f603d2056c423108502ae05585d70b8202b42e640ab8bae02ac2ea40ad8baa02b427089f7083a14bc46389cb0ba20d0c2e940b982161084483843103aa0b2c27e826a80ef108403b40a9804202a2045c6f1005719f4015808b0422000a045c0b90e4e00ac33e8745080a009c11a89f706561c6c29789cb0a6212ac2c688530c4a1cdc01083bf0676247c0458008817319f401580b9015103061e089a502f6063c28c82d7003902e605c802b0de200040af40b98de2189405bc021004e08d405ac47d122900ae397802b0e3602bc38789c90a6213c41c1402b8e5e02bc38782a508f214c428484f10abe2a5c01585270e01) (ReplayFast.packedGroup 5 0x19b2009c0030086001400980a910e605dc0c48587002e0064336823508b1006600980a90006010c23c852f139614c4255800508a211bc33c866d0d02214c33d4017909a000a009c02500170004001804308f2001437584d1046a1c5419580768007002c00280010c3e002c00286150016005c0c184790a5e272c29884ab008a1764009800510da08d400188530c41005e005801e802700fc005c00b0026001405486808017001400980a90ce2004c00b80190036002c1e08095097622c4296886d00920ae40d781bd00fe0174016401b800a02a401289f70a6219bc27888c28033005c012801301520014045800513ee14c4297867309f6272c0274017802600140458017071a0d4c1f28003000a004c054805a802f00140458017000627dc29789cb08b602a40028405148209b40288026802f0f0404a88b10071005600080908027000400286eb000a000403b800b0b0619dc01180688017001404583550005001e00286770003002c00384790a621424000805f02d20192000c001005205a453580130002005c00c844f08ae007422981f900da161c0cf80148033000400b801308ae075400d8245000e11e400b801306620094000800b003214c4255802b076e000a015ca6f000500a623c85310a120194003401b80ae028200cc3310666114c06e801a80270d3400b40078066002c0038013004e11e411a85310a66142400c8a71005605a412287048033004c01384790a62142411a8019005205a412280028053005c00080d101a50066005864880270f44009800100b2078411a8293144a008c00b80d50699001e003800b0031001e003800b0f35001e4fb85310a12002c00b8001000e1f3c538816900be034401440078016005c00084d1000e00dc136854309c2107450b845306961f0c1d6838f004a2a9c32540078002001c043808a802f005c00ec3d10025005e00b850d003a005c01780310067002c0414031800211e429789cb0a6213ec284800b046a00dc0f08a2504da03f427081eb083a105c165812b004a027c031805e805f00740008059002e11e429884fb00161e7411a8a2501fa193404f806711d6009200ec00b08f2005c00e8533000a1b9411a800300521c14015c45b013900a601586e4803b11e4298850913a611041548005016100660028704802f005c00587bb0f2e1efc00e87b708b611e42998001046a02743dc80370062231a00bc06b007a02240178017004a0014001800508f214c425580b90e25005e01e8089005e08d423c8531095613ec28480170032167c3f583b7152a0b345378029053a0754097826b065a212a00cc169046a11e429b848d0a62)) (q (ReplayFast.packedGroup 4 0xe009800b0002003c00180268017031c2ec8011002e0024108801b01260ef42118013003a005402a8025003e13cc2a58497071a008426d800a80432874165831b0945007e28180ca803b024c00d84230026007c012801d09a2002a00fc01b066e007c165868b000d007e2d0838d0b2e001a00ec3bd08c6031416683290a2e1abc2578558802f0084003400f818e001c00b800f0136007a007c0090a8e078400b801d09de008c007401f802e007c01284fb0012153400a84d1001604ac07e806100e9009e18d800914fa14744e582a3072a024c013826d09de004401b800e804f0c6c276844103e1007e04f801e8033001400c401f800a001a000c00101bd0076000804c8037000404c4019800219fa00bc0010b210056000871c80270004381401180021bca007c0010dc1002e0008710801300043a340078002189a001c0010e8e012c0634001800e000c1a080050002187c2fd81830bb20844004862100de004431140078006001400080070016003c33b400b800e05b400140078006134400580030086001c1e0807b017e035c03e8078800f00540058003008602140118013066a0ccc003854110e5004e1a680028017004c001800b000a000402086ea8027002c001800501522504167866c80170094009800b0006010c00280a90f26) (ReplayFast.packedGroup 0 0x32001406380110006002400580010022003c049800d000d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15771 : (runProg 6 (evenMask 217) (s15771,get4 s15771 0) p15771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h84 h96 h98 h100 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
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
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s15771 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5864 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1141 7),(R u84 Z2696 84),(R (R Z4926 u14 14) u22 22)⟩,⟨⟨(R u71 Z321 71),(R Z6878 u44 44),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u32 (R u30 Z1608 30) 32),(R (R Z3234 u61 61) u64 64),(R (R (R Z5207 u22 22) u26 26) u127 127)⟩,⟨⟨Z626,(R Z7436 u98 98),Z626,Z626⟩,(R u7 Z1997 7),Z3756,(R (R Z5370 u26 26) u120 120)⟩,⟨⟨(R u84 Z902 84),(R (R Z7772 u44 44) u98 98),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z2320 u46 46) u61 61),(R Z4291 u26 26),Z5495⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6756 u98 98),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1209 84),Z2827,(R (R Z4947 u14 14) u26 26)⟩,⟨⟨(R u7 Z342 7),(R (R Z7078 u44 44) u74 74),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u36 Z1723 36),Z3378,(R Z5268 u22 22)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z7470 u44 44),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,(R u112 Z2071 112),Z3828,(R Z5391 u26 26)⟩,⟨⟨(R u84 Z947 84),(R Z7796 u52 52),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u112 Z2487 112),(R Z4610 u120 120),(R Z5547 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6813,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1336 u94 94) u122 122),(R u57 Z2939 57),(R (R Z4975 u14 14) u29 29)⟩,⟨⟨(R u65 Z430 65),(R (R Z7172 u52 52) u74 74),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u36 Z1819 36),Z3437,(R (R Z5302 u22 22) u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R Z7608 u44 44) u98 98),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2136,Z3875,(R (R Z5414 u26 26) u127 127)⟩,⟨(R u84 Z1013 84),(R u121 Z2538 121),(R (R Z4768 u22 22) u26 26),Z5719⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),Z6849,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,(R (R Z1443 u96 96) u124 124),(R u57 Z3022 57),(R (R Z5045 u14 14) u124 124)⟩,⟨⟨Z544,(R Z7263 u52 52),Z544,Z544⟩,Z1923,Z3579,(R (R Z5325 u26 26) u124 124)⟩,⟨⟨(R u65 Z849 65),(R Z7723 u44 44),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2224,(R (R Z4057 u14 14) u26 26),Z5460⟩,⟨Z1058,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R Z4825 u29 29) u127 127),Z5774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5871 u124 124) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1165 71),(R (R Z2740 u54 54) u61 61),(R (R Z4931 u14 14) u22 22)⟩,⟨⟨(R u71 Z326 71),(R Z6969 u52 52),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3323,(R Z5218 u22 22)⟩,⟨⟨Z632,(R (R Z7449 u28 28) u44 44),Z632,Z632⟩,(R u71 Z2016 71),Z3776,(R Z5376 u26 26)⟩,⟨⟨(R u84 Z906 84),Z7777,(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R Z2345 u110 110) u125 125),(R Z4299 u26 26),(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6762 u52 52),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1250 57),Z2836,(R (R (R Z4951 u14 14) u26 26) u127 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z7137 u74 74) u98 98),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1729,Z3386,(R (R Z5274 u22 22) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z7531 u98 98),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u57 Z2089 57),Z3835,(R (R Z5395 u26 26) u124 124)⟩,⟨⟨Z969,(R Z7809 u98 98),Z969,Z969⟩,(R u128 (R u112 Z2497 112) 128),Z4627,(R Z5573 u29 29)⟩⟩,⟨⟨⟨Z194,Z6830,Z194,Z194⟩,Z1341,(R u57 Z2947 57),(R Z5008 u14 14)⟩,⟨⟨(R Z462 u14 14),Z7195,(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3488,(R (R Z5309 u22 22) u127 127)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z7628 u44 44) u52 52),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3883,(R Z5420 u29 29)⟩,⟨(R u84 Z1017 84),(R u121 Z2547 121),(R (R Z4782 u22 22) u124 124),(R Z5741 u124 124)⟩⟩,⟨⟨⟨Z287,Z6855,Z287,Z287⟩,(R (R Z1497 u94 94) u125 125),(R u57 Z3032 57),(R (R (R Z5056 u14 14) u124 124) u127 127)⟩,⟨⟨Z548,Z7273,Z548,Z548⟩,(R (R Z1949 u46 46) u54 54),Z3651,(R (R Z5332 u26 26) u29 29)⟩,⟨⟨Z864,(R Z7740 u28 28),Z864,Z864⟩,Z2239,(R Z4235 u22 22),Z5468⟩,⟨Z1070,(R Z2635 u52 52),(R Z4865 u120 120),(R Z5783 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6739 u74 74),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1172 71),Z2761,(R (R (R Z4936 u14 14) u22 22) u127 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z7043 u28 28) u74 74),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u65 Z1701 65),Z3339,(R (R Z5229 u22 22) u29 29)⟩,⟨⟨Z646,Z7460,Z646,Z646⟩,(R u71 Z2022 71),Z3784,(R (R Z5380 u26 26) u124 124)⟩,⟨⟨Z910,(R Z7783 u44 44),Z910,Z910⟩,Z2417,(R (R Z4308 u26 26) u124 124),(R (R Z5506 u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z6785 u98 98),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R u121 Z1270 121),(R (R Z2872 u120 120) u127 127),(R Z4960 u14 14)⟩,⟨⟨(R u71 Z366 71),(R (R Z7147 u74 74) u98 98),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1791,Z3415,(R Z5281 u22 22)⟩,⟨⟨(R u7 Z723 7),Z7585,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2115 121),Z3859,(R (R Z5406 u26 26) u124 124)⟩,⟨⟨(R u84 Z1001 84),(R (R Z7814 u44 44) u98 98),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u112 (R Z2502 u110 110) 112),(R Z4691 u127 127),(R (R Z5580 u29 29) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6839 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1373,(R u121 Z2957 121),(R Z5016 u14 14)⟩,⟨⟨Z514,(R Z7223 u44 44),Z514,Z514⟩,Z1900,Z3498,(R Z5316 u26 26)⟩,⟨⟨(R Z805 u96 96),(R (R Z7683 u44 44) u52 52),(R Z805 u96 96),(R Z805 u96 96)⟩,Z2189,Z3939,(R Z5426 u29 29)⟩,⟨(R u84 Z1021 84),Z2560,(R Z4794 u26 26),(R Z5749 u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z6861 u52 52) u98 98),Z292,Z292⟩,(R u32 Z1563 32),(R u121 Z3060 121),(R (R Z5198 u22 22) u26 26)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z7288 u44 44) u52 52),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1973 u98 98) u118 118),Z3708,(R (R (R Z5337 u26 26) u29 29) u120 120)⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R (R Z7745 u28 28) u98 98),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,Z2272,(R (R Z4259 u26 26) u29 29),Z5475⟩,⟨Z1108,Z2647,(R Z4892 u124 124),(R Z5810 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6744 u44 44) u74 74),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R (R Z2770 u118 118) u125 125),(R (R Z4942 u14 14) u26 26)⟩,⟨⟨(R u7 Z336 7),(R (R Z7051 u52 52) u74 74),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u36 Z1714 36),Z3353,(R (R (R Z5233 u22 22) u29 29) u124 124)⟩,⟨⟨Z680,(R Z7465 u98 98),Z680,Z680⟩,(R u36 Z2036 36),Z3806,(R Z5386 u26 26)⟩,⟨⟨(R Z940 u20 20),(R Z7789 u52 52),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u112 Z2429 112),(R (R Z4411 u29 29) u120 120),(R Z5538 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6791 u52 52),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1277 121),Z2888,(R (R Z4965 u14 14) u127 127)⟩,⟨⟨(R u1 Z392 1),(R (R Z7163 u44 44) u74 74),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1813 u100 100),Z3425,(R Z5298 u22 22)⟩,⟨⟨(R u71 Z739 71),Z7600,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u121 Z2123 121),Z3863,(R (R Z5410 u26 26) u124 124)⟩,⟨⟨(R u84 Z1006 84),(R (R Z7828 u44 44) u52 52),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u57 Z2515 57),(R (R Z4737 u14 14) u29 29),Z5713⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z6844 u28 28) u44 44),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u84 Z1422 84),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5026 u14 14) u120 120)⟩,⟨⟨Z535,(R (R Z7253 u28 28) u44 44),Z535,Z535⟩,Z1919,Z3519,(R Z5321 u26 26)⟩,⟨⟨(R u1 Z823 1),(R Z7707 u98 98),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2213 u44 44),Z4018,(R (R Z5430 u29 29) u127 127)⟩,⟨(R Z1046 u22 22),(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4799 u29 29),Z5756⟩⟩,⟨⟨⟨Z297,(R Z6867 u52 52),Z297,Z297⟩,(R (R Z1601 u96 96) u127 127),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z5203 u22 22) u26 26)⟩,⟨⟨(R Z594 u74 74),Z7404,(R Z594 u74 74),(R Z594 u74 74)⟩,(R u7 Z1984 7),Z3733,(R Z5364 u26 26)⟩,⟨⟨Z895,(R (R Z7759 u28 28) u44 44),Z895,Z895⟩,Z2295,(R Z4277 u26 26),(R Z5480 u127 127)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2660,(R (R Z4903 u124 124) u127 127),(R Z5856 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5866 u120 120) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1145 7),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z4927 u14 14) u22 22)⟩,⟨⟨(R u71 Z322 71),(R (R Z6879 u44 44) u52 52),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u32 (R u30 Z1609 30) 32),(R (R Z3235 u61 61) u64 64),(R (R Z5208 u22 22) u29 29)⟩,⟨⟨Z628,Z7437,Z628,Z628⟩,(R u71 Z2007 71),Z3757,(R (R Z5371 u26 26) u124 124)⟩,⟨⟨(R u84 Z903 84),(R Z7773 u98 98),(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z2321 u61 61),(R Z4292 u26 26),(R Z5496 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6757,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1220 84),Z2830,(R (R Z4948 u14 14) u26 26)⟩,⟨⟨(R u7 Z343 7),(R (R Z7080 u52 52) u74 74),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u36 Z1724 36),Z3382,(R Z5271 u22 22)⟩,⟨⟨Z705,(R Z7472 u52 52),Z705,Z705⟩,(R (R Z2079 u100 100) u120 120),Z3829,(R Z5392 u26 26)⟩,⟨⟨(R u84 Z948 84),(R (R Z7799 u44 44) u98 98),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u128 (R u112 Z2488 112) 128),(R Z4611 u120 120),(R (R Z5548 u29 29) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6814 u44 44),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u57 Z2940 57),(R (R (R Z4976 u14 14) u29 29) u120 120)⟩,⟨⟨(R u65 Z431 65),Z7179,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u36 Z1822 36),Z3445,(R (R Z5304 u22 22) u120 120)⟩,⟨⟨(R u71 Z749 71),(R Z7609 u98 98),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2145,Z3880,(R (R (R Z5415 u26 26) u120 120) u124 124)⟩,⟨(R u84 Z1014 84),(R u121 Z2541 121),(R Z4774 u22 22),(R Z5722 u120 120)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),Z6851,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,Z1487,(R u57 Z3029 57),(R (R Z5046 u14 14) u127 127)⟩,⟨⟨Z545,(R Z7265 u98 98),Z545,Z545⟩,Z1924,Z3613,(R (R Z5326 u26 26) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z7733 u28 28) u98 98),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2236,(R (R Z4068 u14 14) u29 29),(R Z5463 u127 127)⟩,⟨Z1060,Z2613,Z4862,(R Z5777 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1167 71),(R (R Z2741 u54 54) u61 61),(R (R Z4932 u14 14) u22 22)⟩,⟨⟨(R u71 Z327 71),(R (R Z6997 u28 28) u44 44),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u1 Z1663 1),Z3326,(R (R Z5219 u22 22) u120 120)⟩,⟨⟨Z635,(R Z7453 u98 98),Z635,Z635⟩,(R u71 Z2018 71),Z3778,(R Z5377 u26 26)⟩,⟨⟨Z907,(R Z7778 u44 44),Z907,Z907⟩,(R (R Z2346 u110 110) u125 125),(R (R Z4303 u26 26) u120 120),(R Z5503 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6771 u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1251 57),Z2838,(R (R Z4952 u14 14) u29 29)⟩,⟨⟨(R u71 Z363 71),(R Z7140 u74 74),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u36 Z1770 36),Z3388,(R (R Z5275 u22 22) u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z7537 u52 52),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u57 Z2095 57),Z3837,(R (R Z5396 u26 26) u127 127)⟩,⟨⟨(R u84 Z998 84),(R (R Z7810 u52 52) u98 98),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u112 Z2498 112),(R Z4639 u120 120),(R (R Z5574 u29 29) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6831 u98 98),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1358,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5009 u14 14) u120 120)⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z7198 u44 44),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,Z1871,Z3489,(R (R (R Z5310 u22 22) u120 120) u124 124)⟩,⟨⟨(R u112 Z788 112),(R Z7630 u52 52),(R u112 Z788 112),(R u112 Z788 112)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3884,(R Z5421 u29 29)⟩,⟨(R u84 Z1018 84),(R u121 Z2548 121),(R Z4784 u26 26),(R Z5742 u127 127)⟩⟩,⟨⟨⟨Z288,(R Z6856 u98 98),Z288,Z288⟩,(R (R Z1498 u94 94) u125 125),(R u57 Z3034 57),(R (R Z5193 u22 22) u26 26)⟩,⟨⟨Z551,(R Z7274 u44 44),Z551,Z551⟩,(R (R Z1950 u46 46) u54 54),Z3656,(R (R Z5334 u26 26) u29 29)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z7741 u28 28) u98 98),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,Z2240,(R Z4239 u22 22),Z5469⟩,⟨Z1072,(R Z2637 u52 52),(R Z4866 u124 124),(R Z5785 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6740 u74 74) u98 98),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u71 Z1174 71),(R (R Z2766 u118 118) u125 125),(R (R Z4937 u14 14) u26 26)⟩,⟨⟨(R u71 Z331 71),(R (R Z7045 u74 74) u98 98),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u65 Z1703 65),Z3341,(R (R Z5230 u22 22) u29 29)⟩,⟨⟨Z647,(R Z7461 u98 98),Z647,Z647⟩,(R u71 Z2023 71),Z3789,(R (R Z5381 u26 26) u127 127)⟩,⟨⟨Z915,(R Z7785 u52 52),Z915,Z915⟩,Z2420,(R (R Z4311 u26 26) u127 127),(R (R Z5507 u120 120) u127 127)⟩⟩,⟨⟨⟨Z88,Z6786,Z88,Z88⟩,(R u121 Z1271 121),(R (R Z2873 u120 120) u127 127),(R Z4961 u14 14)⟩,⟨⟨(R u71 Z369 71),(R Z7153 u74 74),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1803,Z3417,(R (R Z5283 u22 22) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z7592 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u121 Z2117 121),Z3860,(R (R Z5407 u26 26) u127 127)⟩,⟨⟨(R u84 Z1003 84),(R (R Z7815 u52 52) u98 98),(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z2507,(R Z4716 u124 124),(R (R Z5581 u29 29) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z6840 u28 28) u98 98),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1389,(R u121 Z2961 121),(R (R Z5018 u14 14) u120 120)⟩,⟨⟨Z515,(R Z7244 u44 44),Z515,Z515⟩,Z1903,Z3500,(R Z5317 u26 26)⟩,⟨⟨(R u1 Z814 1),(R Z7697 u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2207,Z4006,(R Z5427 u29 29)⟩,⟨(R u84 Z1022 84),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4796 u26 26) u120 120),(R (R Z5750 u120 120) u124 124)⟩⟩,⟨⟨⟨Z293,Z6864,Z293,Z293⟩,Z1590,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5199 u22 22) u26 26)⟩,⟨⟨Z590,(R Z7292 u52 52),Z590,Z590⟩,(R (R Z1974 u110 110) u118 118),Z3712,(R (R (R Z5338 u26 26) u29 29) u124 124)⟩,⟨⟨(R u84 Z891 84),(R Z7749 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u112 Z2275 112),(R Z4271 u26 26),Z5476⟩,⟨(R Z1123 u94 94),Z2649,(R Z4896 u124 124),(R Z5827 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6745 u74 74),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u32 Z1191 32),(R Z2771 u125 125),(R (R Z4943 u14 14) u26 26)⟩,⟨⟨(R u7 Z337 7),(R (R Z7072 u28 28) u74 74),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u36 Z1715 36),Z3357,(R (R (R Z5234 u22 22) u29 29) u127 127)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z7466 u52 52) u98 98),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,(R u36 Z2042 36),Z3823,(R (R Z5387 u26 26) u120 120)⟩,⟨⟨(R Z941 u20 20),Z7790,(R Z941 u20 20),(R Z941 u20 20)⟩,Z2440,(R Z4543 u120 120),(R (R Z5539 u29 29) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6808 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1279 121),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4968 u14 14) u29 29)⟩,⟨⟨(R u1 Z395 1),(R Z7164 u74 74),(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1814 u100 100),Z3427,(R Z5299 u22 22)⟩,⟨⟨(R u71 Z742 71),(R Z7601 u44 44),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u121 Z2125 121),Z3864,(R (R Z5411 u26 26) u127 127)⟩,⟨⟨(R u84 Z1010 84),(R (R Z7844 u44 44) u52 52),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u57 Z2516 57),(R Z4745 u14 14),(R Z5714 u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6845 u28 28),Z247,Z247⟩,Z1423,(R u57 Z3019 57),(R Z5042 u14 14)⟩,⟨⟨Z540,(R Z7257 u98 98),Z540,Z540⟩,Z1920,Z3521,(R Z5322 u26 26)⟩,⟨⟨(R u1 Z825 1),(R (R Z7708 u44 44) u98 98),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2217,Z4030,Z5454⟩,⟨Z1051,(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z4811 u124 124),Z5757⟩⟩,⟨⟨⟨Z298,(R Z6870 u44 44),Z298,Z298⟩,(R (R Z1602 u96 96) u127 127),Z3231,(R (R Z5204 u22 22) u26 26)⟩,⟨⟨(R Z595 u74 74),(R Z7415 u98 98),(R Z595 u74 74),(R Z595 u74 74)⟩,(R u7 Z1990 7),Z3735,(R Z5365 u26 26)⟩,⟨⟨Z897,(R (R (R Z7764 u28 28) u44 44) u52 52),Z897,Z897⟩,Z2310,(R Z4279 u26 26),Z5482⟩,⟨(R (R Z1128 u94 94) u118 118),Z2661,(R (R (R Z4921 u14 14) u22 22) u26 26),(R Z5857 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5868 u124 124) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u7 Z1146 7),Z2719,(R (R Z4928 u14 14) u22 22)⟩,⟨⟨(R u71 Z324 71),(R Z6883 u52 52),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u32 Z1614 32),Z3317,(R Z5213 u22 22)⟩,⟨⟨Z629,(R (R Z7445 u28 28) u98 98),Z629,Z629⟩,(R u71 Z2010 71),Z3763,(R (R Z5372 u26 26) u127 127)⟩,⟨⟨(R u84 Z904 84),(R (R Z7774 u52 52) u98 98),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z2342 u110 110) u125 125),(R Z4295 u26 26),(R Z5498 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6759,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1232 u96 96) u120 120),Z2833,(R (R (R Z4949 u14 14) u26 26) u120 120)⟩,⟨⟨(R u7 Z344 7),(R (R Z7128 u28 28) u74 74),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u36 Z1726 36),Z3384,(R Z5272 u22 22)⟩,⟨⟨(R u7 Z710 7),(R (R Z7484 u44 44) u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2083,Z3830,(R Z5393 u26 26)⟩,⟨⟨(R u84 Z950 84),(R (R Z7801 u52 52) u98 98),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u112 Z2489 112),(R Z4614 u124 124),(R (R Z5550 u29 29) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z6821 u98 98),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u57 Z2945 57),(R (R (R Z4977 u14 14) u29 29) u124 124)⟩,⟨⟨(R Z436 u74 74),Z7185,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u36 Z1825 36),Z3469,(R (R Z5307 u22 22) u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z7614 u44 44),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3881,(R (R (R Z5416 u26 26) u120 120) u127 127)⟩,⟨(R u84 Z1015 84),(R u121 Z2542 121),(R Z4778 u22 22),Z5738⟩⟩,⟨⟨⟨Z284,(R Z6852 u44 44),Z284,Z284⟩,(R (R Z1495 u94 94) u125 125),(R u57 Z3030 57),(R Z5047 u14 14)⟩,⟨⟨Z546,(R Z7267 u98 98),Z546,Z546⟩,Z1925,Z3619,(R (R Z5329 u26 26) u29 29)⟩,⟨⟨(R u65 Z856 65),(R (R Z7737 u28 28) u44 44),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2237,(R (R Z4111 u14 14) u120 120),Z5464⟩,⟨Z1062,Z2632,Z4863,(R Z5778 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6727 u44 44),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1169 71),(R (R Z2743 u54 54) u61 61),(R (R Z4933 u14 14) u22 22)⟩,⟨⟨(R u71 Z328 71),(R Z7007 u52 52),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u65 Z1698 65),Z3335,(R (R Z5225 u22 22) u29 29)⟩,⟨⟨Z641,Z7456,Z641,Z641⟩,(R u71 Z2019 71),Z3780,(R Z5378 u26 26)⟩,⟨⟨Z908,(R Z7780 u52 52),Z908,Z908⟩,Z2401,(R (R Z4304 u26 26) u120 120),(R Z5504 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6774,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1265 121),Z2863,(R Z4956 u14 14)⟩,⟨⟨(R u71 Z364 71),(R (R Z7143 u52 52) u74 74),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u36 Z1771 36),Z3412,(R (R Z5276 u22 22) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z7557 u44 44),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u57 Z2102 57),Z3854,(R Z5404 u26 26)⟩,⟨⟨(R u84 Z999 84),(R (R Z7812 u44 44) u98 98),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u128 (R u112 Z2499 112) 128),Z4679,(R (R Z5576 u29 29) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6834,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1363 u28 28),(R u121 Z2955 121),(R (R Z5011 u14 14) u127 127)⟩,⟨⟨Z493,(R Z7200 u52 52),Z493,Z493⟩,Z1879,Z3491,(R (R (R Z5312 u22 22) u124 124) u127 127)⟩,⟨⟨(R u112 Z797 112),(R Z7656 u44 44),(R u112 Z797 112),(R u112 Z797 112)⟩,(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),Z3895,(R Z5422 u29 29)⟩,⟨(R u84 Z1019 84),(R u121 Z2550 121),(R (R Z4785 u26 26) u29 29),Z5743⟩⟩,⟨⟨⟨Z290,(R (R Z6859 u44 44) u98 98),Z290,Z290⟩,Z1553,(R u121 Z3058 121),(R (R (R Z5194 u22 22) u26 26) u29 29)⟩,⟨⟨Z557,Z7275,Z557,Z557⟩,Z1954,Z3672,(R (R Z5335 u26 26) u29 29)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z7743 u28 28) u98 98),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,Z2241,(R (R Z4248 u22 22) u124 124),(R Z5470 u120 120)⟩,⟨Z1074,Z2642,(R Z4881 u124 124),Z5803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6741 u74 74),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u71 Z1175 71),(R (R Z2767 u118 118) u125 125),(R (R (R Z4938 u14 14) u26 26) u29 29)⟩,⟨⟨(R u71 Z332 71),(R Z7046 u74 74),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1704 65),Z3351,(R (R Z5231 u22 22) u29 29)⟩,⟨⟨Z649,(R Z7463 u98 98),Z649,Z649⟩,Z2024,Z3803,(R Z5384 u26 26)⟩,⟨⟨Z917,(R Z7787 u44 44),Z917,Z917⟩,(R Z2423 u48 48),(R Z4399 u29 29),(R (R Z5508 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6788,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1274 121),(R (R Z2875 u120 120) u127 127),(R Z4962 u14 14)⟩,⟨⟨(R u71 Z370 71),(R (R Z7154 u44 44) u74 74),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1805,Z3422,(R (R Z5290 u22 22) u124 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z7593 u28 28) u44 44),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u121 Z2119 121),Z3861,(R Z5408 u26 26)⟩,⟨⟨(R u84 Z1004 84),(R Z7823 u44 44),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u57 Z2509 57),(R (R Z4727 u120 120) u127 127),(R (R (R Z5586 u29 29) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6841 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1391,(R u121 Z2962 121),(R Z5023 u14 14)⟩,⟨⟨Z519,(R Z7248 u28 28),Z519,Z519⟩,Z1905,Z3501,(R Z5318 u26 26)⟩,⟨⟨(R u1 Z817 1),Z7700,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2209,Z4010,(R (R Z5428 u29 29) u120 120)⟩,⟨Z1023,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4797 u26 26) u124 124),(R (R Z5751 u120 120) u127 127)⟩⟩,⟨⟨⟨Z294,(R Z6865 u44 44),Z294,Z294⟩,Z1591,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5200 u22 22) u26 26)⟩,⟨⟨Z591,Z7365,Z591,Z591⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3713,(R (R (R Z5339 u26 26) u29 29) u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R Z7750 u28 28) u44 44),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u112 Z2281 112),(R Z4273 u26 26),Z5477⟩,⟨(R (R Z1124 u94 94) u118 118),Z2656,(R Z4899 u124 124),Z5853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6746 u52 52) u74 74),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u32 Z1202 32),Z2825,(R (R Z4944 u14 14) u26 26)⟩,⟨⟨(R u7 Z339 7),(R (R Z7074 u74 74) u98 98),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1718,Z3373,(R Z5258 u22 22)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z7468,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u36 Z2049 36),Z3826,(R (R Z5388 u26 26) u124 124)⟩,⟨⟨(R Z942 u20 20),(R (R Z7792 u44 44) u52 52),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u112 Z2485 112),(R Z4579 u120 120),(R (R Z5541 u29 29) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6810 u98 98),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1280 121),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4969 u14 14) u29 29)⟩,⟨⟨(R u65 Z424 65),(R (R Z7167 u44 44) u74 74),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1815 u100 100),Z3428,(R (R Z5300 u22 22) u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z7603 u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u121 Z2126 121),Z3866,(R (R Z5412 u26 26) u120 120)⟩,⟨⟨(R u84 Z1011 84),(R Z7845 u44 44),(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u57 Z2518 57),(R Z4746 u14 14),(R Z5715 u124 124)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z6847 u28 28),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,(R u84 Z1428 84),(R u57 Z3020 57),(R Z5043 u14 14)⟩,⟨⟨Z541,Z7260,Z541,Z541⟩,Z1921,Z3547,(R Z5323 u26 26)⟩,⟨⟨(R u1 Z827 1),(R Z7709 u98 98),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2220,(R Z4042 u124 124),Z5458⟩,⟨Z1053,(R (R Z2608 u118 118) u122 122),(R Z4822 u29 29),(R Z5758 u120 120)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z6874 u44 44),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1603 u96 96) u127 127),(R (R Z3232 u61 61) u64 64),(R (R (R Z5205 u22 22) u26 26) u120 120)⟩,⟨⟨Z599,Z7416,Z599,Z599⟩,(R u7 Z1992 7),Z3738,(R Z5367 u26 26)⟩,⟨⟨Z899,(R Z7769 u98 98),Z899,Z899⟩,(R (R Z2316 u46 46) u61 61),(R Z4283 u26 26),(R Z5487 u127 127)⟩,⟨Z1129,Z2663,(R (R Z4922 u14 14) u22 22),(R Z5859 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5869 u120 120) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1158 71),Z2735,(R (R Z4929 u14 14) u22 22)⟩,⟨⟨(R u71 Z325 71),Z6939,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u32 (R u30 Z1620 30) 32),Z3321,(R Z5216 u22 22)⟩,⟨⟨Z631,(R Z7446 u28 28),Z631,Z631⟩,(R u71 Z2013 71),Z3775,(R Z5374 u26 26)⟩,⟨⟨(R u84 Z905 84),(R Z7775 u98 98),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z2344 u110 110) u125 125),(R Z4297 u26 26),Z5499⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6760 u44 44),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,Z2834,(R (R (R Z4950 u14 14) u26 26) u124 124)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z7133 u28 28) u44 44) u74 74),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u36 Z1728 36),Z3385,(R Z5273 u22 22)⟩,⟨⟨(R u7 Z714 7),(R (R Z7527 u28 28) u44 44),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u57 Z2086 57),Z3833,(R (R Z5394 u26 26) u120 120)⟩,⟨⟨(R u84 Z952 84),(R (R Z7808 u44 44) u98 98),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u128 (R u112 Z2490 112) 128),(R Z4618 u127 127),(R Z5555 u29 29)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z6824,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),(R u57 Z2946 57),(R (R (R Z4978 u14 14) u29 29) u127 127)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z7192 u28 28),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,(R u36 Z1831 36),Z3471,(R (R Z5308 u22 22) u124 124)⟩,⟨⟨Z758,(R Z7623 u44 44),Z758,Z758⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3882,(R (R (R Z5417 u26 26) u124 124) u127 127)⟩,⟨(R u84 Z1016 84),(R u121 Z2544 121),(R Z4780 u22 22),(R Z5740 u120 120)⟩⟩,⟨⟨⟨Z285,(R Z6854 u52 52),Z285,Z285⟩,(R (R Z1496 u94 94) u125 125),(R u57 Z3031 57),(R (R (R Z5055 u14 14) u120 120) u127 127)⟩,⟨⟨Z547,(R (R Z7268 u44 44) u98 98),Z547,Z547⟩,(R (R Z1945 u46 46) u54 54),Z3620,(R (R Z5330 u26 26) u29 29)⟩,⟨⟨Z859,(R (R Z7739 u28 28) u52 52),Z859,Z859⟩,Z2238,(R (R Z4191 u22 22) u26 26),Z5467⟩,⟨Z1067,(R Z2634 u52 52),Z4864,Z5779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6738 u28 28) u74 74),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1171 71),(R (R Z2744 u54 54) u61 61),(R (R (R Z4934 u14 14) u22 22) u120 120)⟩,⟨⟨(R u71 Z329 71),(R (R Z7032 u44 44) u52 52),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u65 Z1700 65),Z3337,(R (R Z5226 u22 22) u29 29)⟩,⟨⟨Z644,(R Z7459 u52 52),Z644,Z644⟩,(R u71 Z2021 71),Z3782,(R (R Z5379 u26 26) u120 120)⟩,⟨⟨Z909,Z7782,Z909,Z909⟩,Z2413,(R (R Z4307 u26 26) u124 124),(R Z5505 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6783 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1268 121),Z2864,(R Z4957 u14 14)⟩,⟨⟨(R u71 Z365 71),(R (R Z7145 u74 74) u98 98),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u36 Z1773 36),Z3413,(R Z5279 u22 22)⟩,⟨⟨(R u7 Z722 7),(R (R Z7562 u44 44) u52 52),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2112 121),Z3858,(R (R Z5405 u26 26) u120 120)⟩,⟨⟨(R u84 Z1000 84),(R (R (R Z7813 u44 44) u52 52) u98 98),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u128 (R u112 Z2500 112) 128),(R Z4683 u120 120),(R Z5577 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6835 u44 44),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1364 u28 28),(R u121 Z2956 121),(R Z5015 u14 14)⟩,⟨⟨Z503,(R Z7211 u44 44),Z503,Z503⟩,Z1899,Z3495,(R (R Z5313 u26 26) u29 29)⟩,⟨⟨(R u112 Z799 112),(R Z7658 u52 52),(R u112 Z799 112),(R u112 Z799 112)⟩,(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),Z3931,(R Z5425 u29 29)⟩,⟨(R u84 Z1020 84),(R u121 Z2551 121),(R Z4793 u26 26),(R Z5747 u120 120)⟩⟩,⟨⟨⟨Z291,(R Z6860 u98 98),Z291,Z291⟩,(R u32 Z1560 32),(R u121 Z3059 121),(R (R Z5197 u22 22) u26 26)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z7283 u44 44),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3707,(R (R Z5336 u26 26) u29 29)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z7744 u28 28) u44 44) u98 98),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R u112 Z2269 112),(R Z4255 u26 26),(R Z5472 u127 127)⟩,⟨Z1075,Z2645,Z4890,Z5807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6743 u74 74),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1177,(R (R Z2769 u118 118) u125 125),(R (R Z4941 u14 14) u26 26)⟩,⟨⟨(R u71 Z333 71),(R (R Z7049 u44 44) u74 74),(R u71 Z333 71),(R u71 Z333 71)⟩,(R Z1706 u98 98),Z3352,(R (R (R Z5232 u22 22) u29 29) u120 120)⟩,⟨⟨Z651,(R (R Z7464 u44 44) u98 98),Z651,Z651⟩,Z2030,Z3805,(R Z5385 u26 26)⟩,⟨⟨(R Z938 u20 20),Z7788,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u112 Z2428 112),(R Z4403 u29 29),(R Z5532 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6789 u44 44),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1276 121),(R (R Z2876 u120 120) u127 127),(R (R Z4963 u14 14) u120 120)⟩,⟨⟨(R u1 Z389 1),(R Z7155 u74 74),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1808,Z3424,(R (R Z5291 u22 22) u127 127)⟩,⟨⟨(R u71 Z736 71),(R Z7597 u98 98),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u121 Z2121 121),Z3862,(R (R Z5409 u26 26) u120 120)⟩,⟨⟨(R u84 Z1005 84),(R Z7825 u52 52),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u57 Z2512 57),(R (R Z4734 u14 14) u22 22),Z5712⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6843 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1393,(R u121 Z2963 121),(R Z5024 u14 14)⟩,⟨⟨Z522,(R (R Z7249 u28 28) u98 98),Z522,Z522⟩,Z1914,Z3505,(R Z5319 u26 26)⟩,⟨⟨(R u1 Z819 1),(R Z7703 u52 52),(R u1 Z819 1),(R u1 Z819 1)⟩,(R Z2212 u44 44),Z4014,(R (R Z5429 u29 29) u124 124)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z2585 u54 54) u58 58),(R (R Z4798 u26 26) u127 127),Z5755⟩⟩,⟨⟨⟨Z296,Z6866,Z296,Z296⟩,(R Z1600 u96 96),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5202 u22 22) u26 26)⟩,⟨⟨(R Z593 u74 74),Z7367,(R Z593 u74 74),(R Z593 u74 74)⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3716,(R Z5363 u26 26)⟩,⟨⟨(R u84 Z894 84),(R (R Z7752 u28 28) u52 52),(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z2292 u100 100) u124 124),(R Z4275 u26 26),(R Z5478 u120 120)⟩,⟨(R (R Z1126 u94 94) u118 118),Z2658,(R (R Z4901 u120 120) u124 124),(R Z5854 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6754 u28 28),Z35,Z35⟩,(R (R Z1205 u20 20) u22 22),Z2826,(R (R Z4946 u14 14) u26 26)⟩,⟨⟨(R u7 Z340 7),(R Z7075 u74 74),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1720,Z3375,(R (R Z5266 u22 22) u124 124)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z7469,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,(R u112 Z2058 112),Z3827,(R (R Z5389 u26 26) u127 127)⟩,⟨⟨(R u84 Z945 84),(R Z7793 u44 44),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u128 (R u112 Z2486 112) 128),(R Z4585 u127 127),(R Z5545 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6811,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1316,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4973 u14 14) u29 29)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z7168 u44 44) u52 52) u74 74),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1816 u100 100),Z3430,(R (R Z5301 u22 22) u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z7607 u98 98),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u121 Z2128 121),Z3868,(R (R Z5413 u26 26) u124 124)⟩,⟨(R u84 Z1012 84),(R u121 Z2535 121),(R (R Z4748 u14 14) u120 120),(R Z5716 u127 127)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z6848 u98 98),(R Z269 u14 14),(R Z269 u14 14)⟩,(R u84 Z1434 84),(R u57 Z3021 57),(R (R Z5044 u14 14) u120 120)⟩,⟨⟨Z543,Z7262,Z543,Z543⟩,Z1922,Z3572,(R (R Z5324 u26 26) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z7714 u44 44),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2223,(R Z4046 u127 127),Z5459⟩,⟨Z1056,(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R Z4824 u29 29) u124 124),(R Z5765 u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6876 u52 52),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1604 u96 96) u127 127),(R (R Z3233 u61 61) u64 64),(R (R (R Z5206 u22 22) u26 26) u124 124)⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z7435,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,(R u7 Z1995 7),Z3754,(R Z5369 u26 26)⟩,⟨⟨(R u84 Z901 84),(R Z7771 u98 98),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z2318 u46 46) u61 61),(R Z4284 u26 26),Z5494⟩,⟨(R u7 Z1135 7),Z2665,(R (R (R Z4923 u14 14) u22 22) u29 29),(R (R Z5861 u120 120) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15771 ok15771)
